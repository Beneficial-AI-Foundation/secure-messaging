"""Tests for manifest parsing in scripts/aggregate-blueprint-status.py (standard library unittest only)."""

from __future__ import annotations

import importlib.util
import sys
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1]


def load_aggregate():
    spec = importlib.util.spec_from_file_location("aggregate_blueprint_status", SCRIPTS / "aggregate-blueprint-status.py")
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


aggregate = load_aggregate()


# Serialized `ProvedStatus.incomplete {}` as Lean 4.37.1 writes it.
INCOMPLETE = {"incomplete": {"knownSorry": [], "unverified": []}}


def decl(name: str, proved: bool = True, present: bool | None = True) -> dict:
    entry = {"canonical": name, "provedStatus": "proved" if proved else INCOMPLETE}
    if present is not None:
        entry["present"] = present
    return entry


class CodeDeclsTest(unittest.TestCase):
    def test_new_schema_reads_all_three_lists(self):
        # The live manifest keeps every literate list empty, so a silently
        # dropped list would not show up there; assert on distinct entries.
        entry = {
            "codeData": {
                "literateDeclarations": {
                    "definedDefs": [decl("litDef", present=None)],
                    "definedTheorems": [decl("litThm", present=None)],
                },
                "externalDecls": [decl("extDecl")],
            }
        }
        names = [d["canonical"] for d in aggregate.code_decls(entry)]
        self.assertEqual(names, ["litDef", "litThm", "extDecl"])

    def test_new_schema_tolerates_missing_lists(self):
        entry = {"codeData": {"externalDecls": [decl("extOnly")]}}
        self.assertEqual([d["canonical"] for d in aggregate.code_decls(entry)], ["extOnly"])
        self.assertEqual(aggregate.code_decls({"codeData": {}}), [])
        self.assertEqual(aggregate.code_decls({}), [])

    @staticmethod
    def v437_entry(recorded: object, checks: list, present: bool = True) -> dict:
        # One external declaration "thm" with a recorded status and its checks.
        return {
            "codeData": {
                "literateDeclarations": {"definedDefs": [], "definedTheorems": []},
                "externalChecks": checks,
                "externalDecls": [{"canonical": "thm", "present": present, "provedStatus": recorded}],
            }
        }

    def test_v437_status_follows_verso(self):
        # Cases follow `BlockCodeData.displayExternalDecls` in verso-blueprint:
        # a check overrides the recorded status in both directions, duplicate
        # checks merge as `ProvedStatus.mergeConservative` in either order, and
        # a check without a status adds nothing. Each case gives (recorded,
        # checks, decoded status); asserting the status, not only "proved or
        # not", pins the merge precedence.
        cases = {
            "null, proved check": (None, [["thm", "proved"]], "proved"),
            "null, incomplete check": (None, [["thm", INCOMPLETE]], "incomplete"),
            "null, no check": (None, [], aggregate.UNREADABLE),
            "null, check without status": (None, [["thm", None]], "incomplete"),
            "proved, no check": ("proved", [], "proved"),
            "proved, axiomLike check": ("proved", [["thm", "axiomLike"]], "axiomLike"),
            "incomplete, proved check": (INCOMPLETE, [["thm", "proved"]], "proved"),
            "proved then missing": (None, [["thm", "proved"], ["thm", "missing"]], "missing"),
            "missing then proved": (None, [["thm", "missing"], ["thm", "proved"]], "missing"),
            "axiomLike then incomplete": (None, [["thm", "axiomLike"], ["thm", INCOMPLETE]], "axiomLike"),
            "incomplete then axiomLike": (None, [["thm", INCOMPLETE], ["thm", "axiomLike"]], "axiomLike"),
            "missing then axiomLike": (None, [["thm", "missing"], ["thm", "axiomLike"]], "missing"),
            "axiomLike then missing": (None, [["thm", "axiomLike"], ["thm", "missing"]], "missing"),
            "proved then no status": (None, [["thm", "proved"], ["thm", None]], "proved"),
            "unknown string check": (None, [["thm", "verified"]], aggregate.UNREADABLE),
            "malformed object check": (None, [["thm", {"status": "proved"}]], aggregate.UNREADABLE),
            "proved then malformed": (None, [["thm", "proved"], ["thm", {"incomplete": []}]], aggregate.UNREADABLE),
        }
        for case, (recorded, checks, status) in cases.items():
            with self.subTest(case):
                (decl,) = aggregate.code_decls(self.v437_entry(recorded, checks))
                self.assertEqual(aggregate.decl_status(decl), status)
                self.assertEqual(aggregate.decl_proved(decl), status == "proved")
                self.assertEqual(aggregate.decl_unreadable_status(decl), status == aggregate.UNREADABLE)

    def test_incomplete_payload_decodes_as_lean_does(self):
        # Each payload was checked against Lean's derived `FromJson` for the
        # pinned `ProvedStatus`: both arrays and every non-optional element
        # field are required, `refs` may be null or absent, and unknown fields
        # are ignored.
        gap = {"location": "unknown", "declaration": "[anonymous]", "reason": "declarationUnavailable"}
        cases = {
            "empty arrays": (INCOMPLETE, "incomplete"),
            "full elements": (
                {"incomplete": {"knownSorry": [{"location": "proof", "origin": "direct", "refs": 2}], "unverified": [gap]}},
                "incomplete",
            ),
            "null refs": (
                {"incomplete": {"knownSorry": [{"location": "proof", "origin": "direct", "refs": None}], "unverified": []}},
                "incomplete",
            ),
            "unknown field": ({"incomplete": {"knownSorry": [], "unverified": [], "extra": 1}}, "incomplete"),
            "missing arrays": ({"incomplete": {}}, aggregate.UNREADABLE),
            "non-object element": ({"incomplete": {"knownSorry": [42], "unverified": []}}, aggregate.UNREADABLE),
            "missing origin": (
                {"incomplete": {"knownSorry": [{"location": "proof"}], "unverified": []}},
                aggregate.UNREADABLE,
            ),
            "empty gap": ({"incomplete": {"knownSorry": [], "unverified": [{}]}}, aggregate.UNREADABLE),
            "negative refs": (
                {"incomplete": {"knownSorry": [{"location": "proof", "origin": "direct", "refs": -1}], "unverified": []}},
                aggregate.UNREADABLE,
            ),
        }
        for case, (raw, status) in cases.items():
            with self.subTest(case):
                self.assertEqual(aggregate.decode_status(raw), status)

    def test_v437_absent_declaration_is_returned_unchanged(self):
        # `displayExternalDecls` returns an absent declaration as it is, so no
        # check may override its recorded status; it is never proved.
        entry = self.v437_entry("proved", [["thm", "axiomLike"]], present=False)
        original = dict(entry["codeData"]["externalDecls"][0])
        (decl,) = aggregate.code_decls(entry)
        self.assertEqual(decl, original)
        self.assertFalse(aggregate.decl_proved(decl))
        self.assertFalse(aggregate.decl_unreadable_status(decl))

    def test_malformed_literate_declarations_fails_loudly(self):
        # Falling back to "no declarations" would leave the proved external
        # declaration alone to classify the atom as verified.
        entry = {
            "label": "thm:mixed",
            "codeData": {
                "literateDeclarations": ["unexpected-shape"],
                "externalDecls": [decl("extThm")],
            },
        }
        with self.assertRaises(SystemExit):
            aggregate.code_decls(entry)

    def test_legacy_external_schema_still_parses(self):
        entry = {"codeData": {"external": {"decls": [decl("oldExt")]}}}
        self.assertEqual([d["canonical"] for d in aggregate.code_decls(entry)], ["oldExt"])

    def test_legacy_inline_schema_still_parses(self):
        entry = {
            "codeData": {
                "inline": {
                    "definedDefs": [decl("oldDef", present=None)],
                    "definedTheorems": [decl("oldThm", present=None)],
                }
            }
        }
        self.assertEqual([d["canonical"] for d in aggregate.code_decls(entry)], ["oldDef", "oldThm"])


class ClassifyTest(unittest.TestCase):
    def test_mixed_sources_with_one_unproved_declaration(self):
        entry = {
            "kind": "theorem",
            "label": "thm:mixed",
            "codeData": {
                "literateDeclarations": {"definedDefs": [], "definedTheorems": [decl("litThm", present=None)]},
                "externalDecls": [decl("extThm", proved=False)],
            },
        }
        atom = aggregate.classify(entry, "Secure-Messaging")
        self.assertTrue(atom.specified)
        self.assertFalse(atom.verified)

    def test_absent_external_declaration_is_not_proved(self):
        entry = {
            "kind": "definition",
            "label": "def:absent",
            "codeData": {"externalDecls": [decl("missing", present=False)]},
        }
        atom = aggregate.classify(entry, "Secure-Messaging")
        self.assertTrue(atom.specified)
        self.assertFalse(atom.verified)

    def test_v437_atom_with_all_checks_proved_is_verified(self):
        entry = {
            "kind": "theorem",
            "label": "thm:v437",
            "codeData": {
                "literateDeclarations": {"definedDefs": [], "definedTheorems": []},
                "externalChecks": [["thmA", "proved"]],
                "externalDecls": [
                    {"canonical": "thmA", "present": True, "provedStatus": None},
                    {"canonical": "thmB", "present": True, "provedStatus": "proved"},
                ],
            },
        }
        atom = aggregate.classify(entry, "Secure-Messaging")
        self.assertTrue(atom.specified)
        self.assertTrue(atom.verified)

    def test_inline_declaration_without_present_field_counts_as_proved(self):
        entry = {
            "kind": "definition",
            "label": "def:inline",
            "codeData": {"literateDeclarations": {"definedDefs": [decl("litDef", present=None)], "definedTheorems": []}},
        }
        atom = aggregate.classify(entry, "Secure-Messaging")
        self.assertTrue(atom.specified)
        self.assertTrue(atom.verified)


if __name__ == "__main__":
    unittest.main()
