"""Tests for the tripwire and history prune in scripts/update-blueprint-progress-history.py (standard library unittest only)."""

from __future__ import annotations

import importlib.util
import json
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1]


def load_update():
    spec = importlib.util.spec_from_file_location(
        "update_blueprint_progress_history", SCRIPTS / "update-blueprint-progress-history.py"
    )
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


update = load_update()


def counts(values: tuple[int, ...]) -> dict:
    # (total, specified) or (total, specified, verified); verified defaults to specified.
    total, specified, *verified = values
    verified_count = verified[0] if verified else specified
    return {
        "total": total,
        "specified": specified,
        "specifiedLabels": [],
        "verified": verified_count,
        "verifiedLabels": [],
    }


def snapshot(commit: str, defs: tuple[int, ...], thms: tuple[int, ...], source: str = "rendered-blueprint-manifest") -> dict:
    return {
        "commit": commit,
        "date": f"2026-09-{len(commit):02d}T00:00:00+00:00",
        "source": source,
        "definitions": counts(defs),
        "theorems": counts(thms),
    }


def manifest_entry(label: str, kind: str, decls: list[dict], checks: list | None = None) -> dict:
    code = {"externalDecls": decls}
    if checks is not None:
        code["externalChecks"] = checks
    return {
        "targetKind": "block",
        "kind": kind,
        "label": label,
        "title": "",
        "href": "Secure-Messaging/index.html",
        "tags": ["gh-1"],
        "codeData": code,
    }


def write_site(tmp: Path, entries: list[dict]) -> Path:
    manifest = tmp / "-verso-data" / "blueprint-manifest.json"
    manifest.parent.mkdir(parents=True)
    manifest.write_text(json.dumps({"previews": entries}))
    return tmp


class PruneTest(unittest.TestCase):
    def test_merge_drops_poisoned_snapshots_and_keeps_the_rest(self):
        good = snapshot("aaaa", (63, 37), (60, 13))
        poisoned = snapshot("bbbbb", (63, 0), (60, 0))
        # Estimated seeds start with zero totals; a zero-specified seed with
        # positive totals is not from the broken parser either.
        seeded_empty = snapshot("cc", (0, 0), (0, 0), source="github-issue-closures")
        seeded_zero = snapshot("ddd", (63, 0), (60, 0), source="github-issue-closures")
        existing = {"snapshots": [good, poisoned, seeded_empty, seeded_zero]}
        current = snapshot("eeeeee", (63, 37), (60, 13))
        merged = update.merge_history(existing, current)
        self.assertEqual(
            [entry["commit"] for entry in merged["snapshots"]],
            ["cc", "ddd", "aaaa", "eeeeee"],
        )

    def test_zero_specified_in_one_kind_only_is_kept(self):
        one_kind = snapshot("aaaa", (63, 37), (60, 0))
        merged = update.merge_history({"snapshots": [one_kind]}, snapshot("bbbbb", (63, 37), (60, 13)))
        self.assertIn("aaaa", [entry["commit"] for entry in merged["snapshots"]])


    def test_merge_drops_known_zero_verified_snapshots_by_commit(self):
        bad = [snapshot(commit, (65, 50, 0), (62, 31, 0)) for commit in sorted(update.ZERO_VERIFIED_COMMITS)]
        self.assertEqual(
            update.ZERO_VERIFIED_COMMITS,
            {"51bb1a3b098ad8d65e1a6e3ac2d592b98b7412c6", "3fa66fb803219e57b281926b20e527df1d5b1aa0"},
        )
        # The same counts at another commit can be honest data and stay.
        honest = snapshot("aaaa", (65, 50, 0), (62, 31, 0))
        # A non-rendered entry on a known commit is not from the render pipeline.
        seeded = snapshot("51bb1a3b098ad8d65e1a6e3ac2d592b98b7412c6", (43, 8, 0), (47, 1, 0), source="github-issue-closures")
        merged = update.merge_history({"snapshots": [*bad, honest]}, snapshot("dddddd", (65, 50, 50), (62, 31, 31)))
        self.assertEqual([entry["commit"] for entry in merged["snapshots"]], ["aaaa", "dddddd"])
        merged = update.merge_history({"snapshots": [seeded]}, snapshot("dddddd", (65, 50, 50), (62, 31, 31)))
        self.assertIn(seeded["commit"], [entry["commit"] for entry in merged["snapshots"]])

    def test_repaired_snapshot_on_known_commit_survives_later_merges(self):
        # Recovery through --commit regenerates a known commit with correct
        # counts; later merges must keep it.
        repaired = snapshot("3fa66fb803219e57b281926b20e527df1d5b1aa0", (65, 50, 50), (62, 31, 31))
        bad = snapshot(repaired["commit"], (65, 50, 0), (62, 31, 0))
        history = update.merge_history({"snapshots": [bad]}, repaired)
        for commit in ("eeeeeee", "fffffff"):
            history = update.merge_history(history, snapshot(commit, (65, 50, 50), (62, 31, 31)))
        self.assertIn(repaired, history["snapshots"])


class TripwireTest(unittest.TestCase):
    def current_snapshot(self, entries: list[dict]) -> dict:
        with tempfile.TemporaryDirectory() as tmp:
            site = write_site(Path(tmp), entries)
            return update.current_snapshot(site, "0" * 40, "2026-09-18T00:00:00+00:00", "test")

    def test_corollary_contributes_to_theorem_progress(self):
        result = self.current_snapshot([
            manifest_entry("thm:a", "theorem", []),
            manifest_entry("cor:b", "corollary", [{"canonical": "b", "present": True, "provedStatus": "proved"}]),
        ])
        self.assertEqual(result["theorems"]["total"], 2)
        self.assertEqual(result["theorems"]["verifiedLabels"], ["cor:b"])

    def test_all_unspecified_render_refuses_to_snapshot(self):
        # The demonstrated failure: the parser recognizes no declarations at
        # all, so every tracked atom reads unspecified.
        entries = [
            manifest_entry("def:a", "definition", []),
            manifest_entry("thm:b", "theorem", []),
        ]
        with self.assertRaises(SystemExit):
            self.current_snapshot(entries)

    def test_empty_tracked_set_refuses_to_snapshot(self):
        # A drift that hides the tracked set entirely (tags or kinds moving)
        # must not publish an all-zero snapshot: the prune could not remove it
        # later because both totals read zero.
        with self.assertRaises(SystemExit):
            self.current_snapshot([])

    def test_unreadable_status_in_one_kind_refuses_to_snapshot(self):
        # A schema change that hides only the theorem statuses leaves the
        # definition counts intact; the counts alone would not show it.
        entries = [
            manifest_entry("def:a", "definition", [{"canonical": "a", "present": True, "provedStatus": "proved"}]),
            manifest_entry("thm:b", "theorem", [{"canonical": "b", "present": True, "provedStatus": None}]),
        ]
        with self.assertRaises(SystemExit):
            self.current_snapshot(entries)

    def v437_theorem_with_check(self, status: object) -> dict:
        # A theorem in the v4.37 shape: null recorded status, one check.
        return self.current_snapshot([
            manifest_entry("def:a", "definition", [{"canonical": "a", "present": True, "provedStatus": "proved"}]),
            manifest_entry(
                "thm:b", "theorem", [{"canonical": "b", "present": True, "provedStatus": None}], [["b", status]]
            ),
        ])

    def test_incomplete_check_records_specified_unverified(self):
        result = self.v437_theorem_with_check({"incomplete": {"knownSorry": [], "unverified": []}})
        self.assertEqual(result["theorems"]["specified"], 1)
        self.assertEqual(result["theorems"]["verified"], 0)
        self.assertEqual(result["definitions"]["verified"], 1)

    def test_honestly_unproved_render_snapshots_normally(self):
        incomplete = {"incomplete": {"knownSorry": [], "unverified": []}}
        result = self.current_snapshot([
            manifest_entry("def:a", "definition", [{"canonical": "a", "present": True, "provedStatus": incomplete}]),
            manifest_entry("thm:b", "theorem", [{"canonical": "b", "present": True, "provedStatus": "axiomLike"}]),
        ])
        self.assertEqual(result["definitions"]["specified"], 1)
        self.assertEqual(result["definitions"]["verified"], 0)
        self.assertEqual(result["theorems"]["verified"], 0)

    def test_unrecognized_check_refuses_to_snapshot(self):
        for status in ("verified", {"status": "proved"}, {"incomplete": []}):
            with self.subTest(status=status), self.assertRaises(SystemExit):
                self.v437_theorem_with_check(status)

    def test_partially_specified_render_snapshots_normally(self):
        entries = [
            manifest_entry("def:a", "definition", [{"canonical": "a", "present": True, "provedStatus": "proved"}]),
            manifest_entry("thm:b", "theorem", []),
        ]
        result = self.current_snapshot(entries)
        self.assertEqual(result["definitions"]["specified"], 1)
        self.assertEqual(result["theorems"]["specified"], 0)


if __name__ == "__main__":
    unittest.main()
