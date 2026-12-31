#!/usr/bin/env python3
"""Summarize Blueprint atom coverage from a rendered Verso site.

The render emits a Blueprint preview manifest. This script reads it and counts
definition/theorem atoms. Tracked atoms are the blueprint nodes carrying a
`gh-<n>` tag, the GitHub issue that tracks their formalization. Definitions are
specified only when they have a complete Lean block, while theorems separately
track whether a Lean statement exists and whether it appears fully verified.
"""

import argparse
from datetime import datetime, timedelta, timezone
import html as html_module
import json
import posixpath
import re
import subprocess
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path


DEFAULT_SITE_DIR = Path("_out/site/html-multi")
DEFAULT_PROJECT_END = "2027-01-28"
REPO_COMMIT_URL = "https://github.com/Beneficial-AI-Foundation/secure-messaging/commit/"
REPO_PULL_URL = "https://github.com/Beneficial-AI-Foundation/secure-messaging/pull/"
HISTORY_KINDS = ("definitions", "theorems")
# Pseudo-kind that reads a snapshot as one combined definition/theorem series.
CHART_ALL_KINDS = "atoms"
SQUASHED_PULL_RE = re.compile(r"\s*\(#(\d+)\)\s*$")
MERGE_PULL_RE = re.compile(r"^Merge pull request #(\d+) from \S+\s*")
MANIFEST_PATH = "-verso-data/blueprint-manifest.json"
TRACKED_KINDS = ("definition", "theorem")
FULL_SHA_RE = re.compile(r"^[0-9a-f]{40}$")
# Issue tag on a blueprint node: `(tags := "gh-<n>")` in the chapter source.
GH_TAG_RE = re.compile(r"^gh-([1-9][0-9]*)$")
CHART_WIDTH = 1280
CHART_HEIGHT = 582
CHART_PADDING_LEFT = 44
CHART_PADDING_RIGHT = 48
CHART_PADDING_TOP = 36
# Bottom padding holds the rotated date labels and nothing else; keeping it tight
# pulls the pinned cards up towards the line they belong to.
CHART_PADDING_BOTTOM = 82
CHART_TICK_LABEL_X = -8
CHART_TICK_LABEL_Y = 11
CHART_HIT_MIN_HALF = 18.0
CHART_HIT_MIN_WIDTH = 4.0
CHART_HIT_MAX_DRIFT = 6.0
CHART_TICK_MIN_GAP_PX = 28.0
CHART_DOT_RADIUS = 3.4
CHAPTER_TITLES = {
    "Authenticated-Encryption-with-Associated-Data": "Authenticated Encryption with Associated Data",
    "Continuous-Key-Agreement": "Continuous Key Agreement",
    "Erasure-Codes": "Erasure Codes",
    "Forward-Secure-Authenticated-Encryption-with-Associated-Data":
        "Forward-Secure Authenticated Encryption with Associated Data",
    "Key-Encapsulation-Mechanism": "Key Encapsulation Mechanism",
    "Pseudorandom-Primitives": "Pseudorandom Primitives",
    "Ratcheting-Key-Encapsulation-Mechanism": "Ratcheting Key Encapsulation Mechanism",
    "Sparse-Continuous-Key-Agreement": "Sparse Continuous Key Agreement",
    "Secure-Messaging": "Secure Messaging",
    "Proof-Appendix": "Proof Appendix",
    # Slugs from the former per-chapter render, kept so stored history still
    # titles correctly.
    "Forward-Secure-AEAD": "Forward-Secure Authenticated Encryption with Associated Data",
    "PRF-PRNG": "Pseudorandom Primitives",
    "Pseudorandom-Function-and-Generator": "Pseudorandom Primitives",
    "Ratcheting-KEM": "Ratcheting Key Encapsulation Mechanism",
}
CHAPTER_ORDER = (
    "Authenticated-Encryption-with-Associated-Data",
    "Continuous-Key-Agreement",
    "Erasure-Codes",
    "Forward-Secure-Authenticated-Encryption-with-Associated-Data",
    "Key-Encapsulation-Mechanism",
    "Pseudorandom-Primitives",
    "Ratcheting-Key-Encapsulation-Mechanism",
    "Sparse-Continuous-Key-Agreement",
    "Secure-Messaging",
    "Proof-Appendix",
)


@dataclass(frozen=True)
class ChartWindow:
    start: datetime | None
    end: datetime | None


@dataclass(frozen=True)
class Atom:
    kind: str
    label: str
    title: str
    chapter: str
    href: str
    specified: bool
    verified: bool
    statement_uses: tuple[str, ...]
    proof_uses: tuple[str, ...]
    issues: tuple[int, ...]
    # Present declarations whose proved status does not decode; non-empty means
    # the manifest schema moved the status again.
    unreadable_status: tuple[str, ...] = ()


@dataclass(frozen=True)
class ReadyNextItem:
    chapter: str
    label: str
    href: str


def chapter_title(chapter: str) -> str:
    # Match the display titles used by the generated root chapter index.
    return CHAPTER_TITLES.get(chapter, chapter.replace("-", " "))


def chapter_sort_key(chapter: str) -> tuple[int, str]:
    # Match the explicit chapter order used by the generated root chapter index.
    try:
        return (CHAPTER_ORDER.index(chapter), "")
    except ValueError:
        return (len(CHAPTER_ORDER), chapter_title(chapter))


def strip_tags(html: str) -> str:
    # Remove HTML tags while preserving rough word boundaries.
    return re.sub(r"<[^>]*>", " ", html)


def compact_text(html: str) -> str:
    # Convert small HTML fragments into normalized display text.
    return html_module.unescape(re.sub(r"\s+", " ", strip_tags(html)).strip())


def code_decls(entry: dict) -> list[dict]:
    """Return the declarations recorded for one manifest entry."""
    code = entry.get("codeData")
    if not isinstance(code, dict):
        return []
    # verso-blueprint <= v4.32 wrote one source per node; v4.33 merged them into
    # literate declarations plus external anchors. Keep the legacy branches so
    # the script still reads pre-bump renders.
    if "external" in code:
        return code["external"].get("decls", [])
    if "inline" in code:
        node = code["inline"]
        return node.get("definedDefs", []) + node.get("definedTheorems", [])
    literate = code.get("literateDeclarations", {})
    if not isinstance(literate, dict):
        # A present but unreadable value must not fall back to "no declarations":
        # dropped declarations only make an atom easier to classify as verified.
        raise SystemExit(
            f"unreadable literateDeclarations for {entry.get('label', '<unlabeled>')}; "
            "the manifest schema likely changed again"
        )
    # verso-blueprint v4.37 records statuses in externalChecks as
    # [canonical, status] pairs and usually writes "provedStatus": null on the
    # declaration. Follow `BlockCodeData.displayExternalDecls`: for a present
    # declaration, a check overrides the recorded status, checks on one name
    # merge conservatively, and a name whose checks carry no status reads as
    # incomplete. A declaration without checks keeps its recorded status.
    merged: dict[str, str | None] = {}
    for name, raw in code.get("externalChecks", []):
        status = None if raw is None else decode_status(raw)
        previous = merged.get(name)
        merged[name] = merge_status(previous, status) if previous and status else previous or status
    external = [
        {**decl, STATUS_KEY: merged[decl.get("canonical")] or "incomplete"}
        if decl.get("present") is not False and decl.get("canonical") in merged
        else decl
        for decl in code.get("externalDecls", [])
    ]
    return literate.get("definedDefs", []) + literate.get("definedTheorems", []) + external


# Decoded statuses of verso-blueprint's `ProvedStatus`, plus UNREADABLE for a
# value this script cannot decode. Ordered as `ProvedStatus.mergeConservative`
# ranks them, with UNREADABLE above all so that it is never hidden by a merge.
UNREADABLE = "unreadable"
STATUS_RANK = {"proved": 0, "incomplete": 1, "axiomLike": 2, "missing": 3, UNREADABLE: 4}
# Key under which code_decls stores a status it already decoded.
STATUS_KEY = "_decodedStatus"


SORRY_WHERE = {"statement", "proof", "unknown"}


def valid_sorry_info(item: object) -> bool:
    # `SorryInfo`: location and origin are required, refs is an optional Nat.
    # Lean's derived `FromJson` ignores unknown fields, so this does too.
    return (
        isinstance(item, dict)
        and item.get("location") in SORRY_WHERE
        and item.get("origin") in {"direct", "dependency", "unknown"}
        and (item.get("refs") is None or (type(item["refs"]) is int and item["refs"] >= 0))
    )


def valid_verification_gap(item: object) -> bool:
    # `VerificationGap`: every field is required in the JSON.
    return (
        isinstance(item, dict)
        and item.get("location") in SORRY_WHERE
        and isinstance(item.get("declaration"), str)
        and item.get("reason") in {"bodyUnavailable", "declarationUnavailable", "uncheckedExpression"}
    )


def decode_status(raw: object) -> str:
    """Decode one serialized `ProvedStatus`, or return UNREADABLE."""
    # Nullary constructors serialize as strings. `incomplete` serializes as an
    # object whose two arrays are required and must hold valid elements, as
    # Lean's derived `FromJson` checks.
    if raw in ("proved", "missing", "axiomLike"):
        return raw
    if isinstance(raw, dict) and set(raw) == {"incomplete"} and isinstance(raw["incomplete"], dict):
        info = raw["incomplete"]
        if (
            isinstance(info.get("knownSorry"), list)
            and isinstance(info.get("unverified"), list)
            and all(valid_sorry_info(item) for item in info["knownSorry"])
            and all(valid_verification_gap(item) for item in info["unverified"])
        ):
            return "incomplete"
    return UNREADABLE


def merge_status(left: str, right: str) -> str:
    """Merge two decoded statuses as `ProvedStatus.mergeConservative` does."""
    return max(left, right, key=STATUS_RANK.__getitem__)


def decl_status(decl: dict) -> str:
    """Return the decoded status of a present declaration."""
    if STATUS_KEY in decl:
        return decl[STATUS_KEY]
    return decode_status(decl.get("provedStatus"))


def decl_proved(decl: dict) -> bool:
    """Report whether a manifest declaration is present and proved."""
    return decl.get("present") is not False and decl_status(decl) == "proved"


def decl_unreadable_status(decl: dict) -> bool:
    """Report whether a present declaration has a status that does not decode."""
    # A null status with no check, an unknown string or a malformed object is
    # unreadable. Decoded unproved statuses (missing, axiomLike, incomplete)
    # are not, so honest unproved code still records.
    return decl.get("present") is not False and decl_status(decl) == UNREADABLE


def dependency_labels(entry: dict, field: str) -> tuple[str, ...]:
    # Reduce manifest dependency records to labels for global Atom lookup.
    uses = entry.get(field, [])
    if not isinstance(uses, list):
        return ()
    return tuple(
        use["label"]
        for use in uses
        if isinstance(use, dict) and isinstance(use.get("label"), str) and use["label"]
    )


def issue_numbers(entry: dict) -> tuple[int, ...]:
    # GitHub issue numbers from the node's `gh-<n>` tags.
    tags = entry.get("tags", [])
    if not isinstance(tags, list):
        return ()
    numbers = {int(m.group(1)) for tag in tags if isinstance(tag, str) and (m := GH_TAG_RE.match(tag))}
    return tuple(sorted(numbers))


def progress_kind(entry: dict) -> str:
    """Count corollaries in the theorem series without changing their Blueprint kind."""
    kind = entry.get("kind", "")
    return "theorem" if kind == "corollary" else kind


def classify(entry: dict, chapter: str) -> Atom:
    # Convert one preview manifest entry into an Atom status record.
    decls = code_decls(entry)
    # Definitions and theorems use the same two-stage rule: a Lean block means the
    # atom is specified, and every declaration proved means it is verified.
    specified = bool(decls)
    verified = specified and all(decl_proved(decl) for decl in decls)
    return Atom(
        kind=progress_kind(entry),
        label=entry.get("label", ""),
        title=entry.get("title", ""),
        chapter=chapter,
        href=entry.get("href", ""),
        specified=specified,
        verified=verified,
        statement_uses=dependency_labels(entry, "statementUses"),
        proof_uses=dependency_labels(entry, "proofUses"),
        issues=issue_numbers(entry),
        unreadable_status=tuple(decl.get("canonical", "") for decl in decls if decl_unreadable_status(decl)),
    )


def chapter_from_href(href: str | None, fallback: str) -> str:
    # Unified Verso hrefs are site-root relative: "<chapter-slug>/...".
    if not href:
        return fallback
    path = href.split("#", 1)[0].strip("/")
    if not path:
        return fallback
    return path.split("/", 1)[0]


def load_atoms(site_dir: Path) -> list[Atom]:
    # Only the unified root manifest is read. Per-chapter manifests from the
    # former split renderer predate issue tags, so an aggregate over them would
    # silently track nothing; reject them instead of guessing.
    root_manifest = site_dir / MANIFEST_PATH
    if not root_manifest.exists():
        hint = (
            "Only the retired split-site render is present; it carries no issue tags."
            if any(site_dir.glob(f"*/{MANIFEST_PATH}"))
            else "Run scripts/render-docs-site.sh first."
        )
        raise SystemExit(f"No blueprint manifest at {root_manifest}. {hint}")

    atoms: list[Atom] = []
    seen_labels: set[str] = set()
    duplicates: set[str] = set()
    data = json.loads(root_manifest.read_text())
    for entry in data.get("previews", []):
        if entry.get("splitPreviewCopy"):
            continue
        if entry.get("targetKind") != "block" or progress_kind(entry) not in TRACKED_KINDS:
            continue
        atom = classify(entry, chapter_from_href(entry.get("href"), "Overview"))
        if atom.label in seen_labels:
            duplicates.add(atom.label)
        seen_labels.add(atom.label)
        atoms.append(atom)

    if duplicates:
        duplicate_list = ", ".join(sorted(duplicates))
        raise SystemExit(f"Duplicate blueprint labels found: {duplicate_list}")

    return atoms


def load_tracked_atoms(site_dir: Path) -> list[Atom]:
    # Track only authored Blueprint atoms that carry a GitHub issue tag.
    return [atom for atom in load_atoms(site_dir) if atom.issues]


def is_site_root_relative_href(href: str) -> bool:
    """Report whether a link is rooted at a rendered chapter."""
    path = href.split("#", 1)[0].strip("/")
    if not path or href.startswith(("http://", "https://", "#")):
        return False
    return path.split("/", 1)[0] in CHAPTER_TITLES


def normalize_chapter_href(chapter: str, href: str) -> str:
    # Make Blueprint-Summary links usable from the root index page.
    if href.startswith(("http://", "https://", "#")):
        return href
    if is_site_root_relative_href(href):
        return posixpath.normpath(href)
    return posixpath.normpath(f"{chapter}/Blueprint-Summary/{href}")


def normalize_atom_href(chapter: str, href: str) -> str:
    # Split-chapter hrefs are relative to the chapter root. Unified Verso hrefs
    # already include the chapter slug.
    if not href or href.startswith(("http://", "https://", "#")):
        return href
    if is_site_root_relative_href(href):
        return posixpath.normpath(href)
    return posixpath.normpath(f"{chapter}/{href}")


def extract_current_blocker_items(summary_html: str, chapter: str) -> list[ReadyNextItem]:
    # Extract atoms listed in a chapter's Current blockers summary section.
    return extract_summary_section_items(summary_html, chapter, "Current blockers")


def extract_summary_section_items(summary_html: str, chapter: str, section_title: str) -> list[ReadyNextItem]:
    # Parse one named disclosure section from a rendered Blueprint summary page.
    title_pattern = re.escape(section_title)
    match = re.search(
        rf'<details[^>]*class="[^"]*bp_summary_subsection[^"]*"[^>]*>\s*<summary>\s*{title_pattern}\s*\([^)]*\)\s*</summary>(.*?)</details>',
        summary_html,
        flags=re.IGNORECASE | re.DOTALL,
    )
    if not match:
        return []

    items: list[ReadyNextItem] = []
    for li_html in re.findall(r"<li\b[^>]*>(.*?)</li>", match.group(1), flags=re.IGNORECASE | re.DOTALL):
        anchor = re.search(r'<a[^>]*href="([^"]+)"[^>]*>(.*?)</a>', li_html, flags=re.IGNORECASE | re.DOTALL)
        if anchor is None:
            continue
        href = normalize_chapter_href(chapter, anchor.group(1).strip())
        label = compact_text(anchor.group(2))
        items.append(ReadyNextItem(chapter=chapter, label=label, href=href))
    return items


def dependencies_formalized(
    labels: tuple[str, ...],
    atom_by_label: dict[str, Atom],
    dependency_field: str,
    visited: frozenset[str] = frozenset(),
) -> bool:
    """Report whether every dependency is formalized."""
    # Reproduce Verso's dependency-closure check over the assembled split site.
    # Unlike a per-chapter render, this global index can follow cross-chapter
    # dependencies after all manifests have been generated.
    for label in labels:
        if label in visited:
            continue
        dependency = atom_by_label.get(label)
        if dependency is None or not dependency.verified:
            return False
        nested = getattr(dependency, dependency_field)
        if not dependencies_formalized(
            nested,
            atom_by_label,
            dependency_field,
            visited | {label},
        ):
            return False
    return True


def atom_ready_next(atom: Atom, atom_by_label: dict[str, Atom]) -> bool:
    """Report whether an unverified atom is ready for formalization."""
    if atom.verified:
        return False
    if atom.kind == "theorem":
        # Verso treats an existing incomplete proof as immediately actionable.
        if atom.specified:
            return True
        return dependencies_formalized(
            atom.statement_uses, atom_by_label, "statement_uses"
        ) and dependencies_formalized(
            atom.proof_uses, atom_by_label, "proof_uses"
        )
    return dependencies_formalized(
        atom.statement_uses, atom_by_label, "statement_uses"
    )


def load_ready_next_by_chapter(site_dir: Path) -> dict[str, list[ReadyNextItem]]:
    # Compute readiness from the global manifest set. Chapter-local Blueprint
    # summaries cannot classify entries whose prerequisites live in another
    # independently rendered manual.
    atoms = load_atoms(site_dir)
    atom_by_label = {atom.label: atom for atom in atoms}
    ready_by_chapter: dict[str, list[ReadyNextItem]] = defaultdict(list)
    for atom in atoms:
        if atom_ready_next(atom, atom_by_label):
            ready_by_chapter[atom.chapter].append(
                ReadyNextItem(
                    chapter=atom.chapter,
                    label=atom.label,
                    href=normalize_atom_href(atom.chapter, atom.href),
                )
            )
    return dict(ready_by_chapter)


def load_current_blockers_by_chapter(site_dir: Path) -> dict[str, list[ReadyNextItem]]:
    # Load Current blockers items from every chapter summary page.
    blockers_by_chapter: dict[str, list[ReadyNextItem]] = {}
    for summary_file in sorted(site_dir.glob("*/Blueprint-Summary/index.html")):
        chapter = summary_file.parts[-3]
        items = extract_current_blocker_items(summary_file.read_text(), chapter)
        if items:
            blockers_by_chapter[chapter] = items
    return blockers_by_chapter


def summarize(atoms: list[Atom]) -> dict[str, Counter]:
    # Count total/specified/verified atoms across the whole site.
    totals: dict[str, Counter] = {kind: Counter() for kind in TRACKED_KINDS}
    for atom in atoms:
        totals[atom.kind]["total"] += 1
        totals[atom.kind]["specified"] += int(atom.specified)
        totals[atom.kind]["verified"] += int(atom.verified)
    return totals


def summarize_by_chapter(atoms: list[Atom]) -> dict[str, dict[str, Counter]]:
    # Count total/specified/verified atoms separately for each chapter.
    chapters: dict[str, dict[str, Counter]] = defaultdict(lambda: {kind: Counter() for kind in TRACKED_KINDS})
    for atom in atoms:
        counter = chapters[atom.chapter][atom.kind]
        counter["total"] += 1
        counter["specified"] += int(atom.specified)
        counter["verified"] += int(atom.verified)
    return chapters


def print_counter(name: str, counter: Counter) -> None:
    # Print one text-report counter block.
    print(name)
    print(f"  Total:     {counter['total']}")
    print(f"  Specified: {counter['specified']}")
    print(f"  Verified:  {counter['verified']}")


def print_text_report(atoms: list[Atom], by_chapter: bool) -> None:
    # Print the command-line text report.
    totals = summarize(atoms)
    print("Blueprint Status")
    print_counter("Definitions", totals["definition"])
    print_counter("Theorems", totals["theorem"])

    if not by_chapter:
        return

    print("By Chapter")
    for chapter, chapter_totals in sorted(summarize_by_chapter(atoms).items()):
        definition = chapter_totals["definition"]
        theorem = chapter_totals["theorem"]
        print(
            f"  {chapter}: "
            f"definitions {definition['total']}/{definition['specified']}/{definition['verified']}, "
            f"theorems {theorem['total']}/{theorem['specified']}/{theorem['verified']}"
        )


def atoms_for(atoms: list[Atom], chapter: str, kind: str, metric: str) -> list[Atom]:
    # Select atoms for one chapter/kind/metric table cell.
    chapter_atoms = [atom for atom in atoms if atom.chapter == chapter and atom.kind == kind]
    if metric == "total":
        return chapter_atoms
    if metric == "specified":
        return [atom for atom in chapter_atoms if atom.specified]
    if metric == "verified":
        return [atom for atom in chapter_atoms if atom.verified]
    raise ValueError(f"unknown metric: {metric}")


def merge_atoms(*atom_lists: list[Atom]) -> list[Atom]:
    # Union atom lists by label, preserving a stable label order for popovers.
    seen: dict[str, Atom] = {}
    for atoms in atom_lists:
        for atom in atoms:
            seen[atom.label] = atom
    return sorted(seen.values(), key=lambda item: item.label)


def status_count_cell(
    chapter: str,
    kind: str,
    metric: str,
    atoms: list[Atom],
    extra_class: str = "",
) -> str:
    """Render one status-table count cell and its atom popover."""
    # Render one status-table cell with a count and atom popover.
    count = len(atoms)
    class_attr = f' class="{extra_class}"' if extra_class else ""
    chapter_text = html_module.escape(chapter_title(chapter))
    metric_text = html_module.escape(metric.capitalize())
    kind_text = html_module.escape(kind)
    atom_items = []

    # Counts in the table are focusable; the popover gives reviewers a quick path
    # from each aggregate number to the atoms that make it up.
    for atom in sorted(atoms, key=lambda item: item.label):
        label = html_module.escape(atom.label)
        title = html_module.escape(atom.title)
        href_chapter = atom.chapter if chapter == "ALL" else chapter
        href = html_module.escape(normalize_atom_href(href_chapter, atom.href), quote=True)
        detail = f" <span>{title}</span>" if title else ""
        atom_items.append(f'<li><a href="{href}"><code>{label}</code></a>{detail}</li>')
    if not atom_items:
        atom_items.append("<li>No atoms</li>")
    atom_list = "".join(atom_items)
    label = f"{metric_text} {kind_text} atoms for {chapter_text}"
    return (
        f'<td{class_attr}><span class="status-count" tabindex="0" aria-label="{label}">'
        f'<span class="status-number">{count}</span>'
        f'<span class="status-popover" role="tooltip"><ul>{atom_list}</ul></span>'
        "</span></td>"
    )


def load_history_document(path: Path | None) -> dict:
    # Load a complete history document, or an empty document when absent.
    if path is None or not path.exists():
        return {"snapshots": []}
    try:
        data = json.loads(path.read_text())
    except (OSError, json.JSONDecodeError):
        return {"snapshots": []}
    # Accept a bare snapshot list as a minimal history document.
    if isinstance(data, list):
        return {"snapshots": data}
    return data if isinstance(data, dict) else {"snapshots": []}


def git_output(args: list[str]) -> str | None:
    # Return git output, or None when git cannot answer the question at all.
    try:
        return subprocess.run(["git", *args], capture_output=True, text=True, check=True).stdout
    except (subprocess.CalledProcessError, OSError):
        return None


def snapshots_on_this_branch(snapshots: list[dict]) -> list[dict]:
    # Keep only snapshots whose commit is still reachable from HEAD. A recovered
    # history is merged by commit and never shrinks, so it accumulates commits
    # that a rebase, squash, or another branch left behind. Those would draw dots
    # linking to commits that no longer exist, and since attribution reads the
    # previous snapshot, they would also absorb the atoms of the commit that
    # followed them.
    snapshots = [snapshot for snapshot in snapshots if isinstance(snapshot, dict)]
    if not any(FULL_SHA_RE.match(str(snapshot.get("commit", ""))) for snapshot in snapshots):
        return snapshots
    # A shallow clone cannot tell a rewritten commit from a truncated one.
    if (git_output(["rev-parse", "--is-shallow-repository"]) or "").strip() != "false":
        return snapshots
    listed = git_output(["rev-list", "HEAD"])
    if not listed:
        return snapshots
    reachable = set(listed.split())

    def on_branch(snapshot: dict) -> bool:
        commit = str(snapshot.get("commit", ""))
        # Renders outside CI record a placeholder rather than a commit.
        return commit in reachable if FULL_SHA_RE.match(commit) else True

    return [snapshot for snapshot in snapshots if on_branch(snapshot)]


def snapshot_time(snapshot: dict) -> datetime | None:
    # Parse a snapshot's date field for sorting and chart placement.
    raw_date = snapshot.get("date")
    if not isinstance(raw_date, str) or not raw_date:
        return None
    try:
        parsed = datetime.fromisoformat(raw_date.replace("Z", "+00:00"))
        return parsed if parsed.tzinfo is not None else parsed.replace(tzinfo=timezone.utc)
    except ValueError:
        return None


def parse_datetime(raw_date: object) -> datetime | None:
    # Parse optional ISO timestamps from history metadata.
    if not isinstance(raw_date, str) or not raw_date:
        return None
    try:
        parsed = datetime.fromisoformat(raw_date.replace("Z", "+00:00"))
        return parsed if parsed.tzinfo is not None else parsed.replace(tzinfo=timezone.utc)
    except ValueError:
        return None


def sorted_history(path: Path | None) -> list[dict]:
    # Return history snapshots sorted by parsed timestamp.
    snapshots = load_history_document(path).get("snapshots", [])
    return sorted(snapshots, key=lambda snapshot: snapshot_time(snapshot) or datetime.min.replace(tzinfo=timezone.utc))


def chart_window(history: dict, snapshots: list[dict]) -> ChartWindow:
    # Resolve the chart time window from history metadata or snapshots.
    start = parse_datetime(history.get("projectStart"))
    if start is None and snapshots:
        start = snapshot_time(snapshots[0])
    end = parse_datetime(history.get("projectEnd")) or parse_datetime(DEFAULT_PROJECT_END)
    return ChartWindow(start=start, end=end)


def metric_value(snapshot: dict, kind: str, metric: str) -> int:
    # Read one integer metric from a history snapshot.
    if kind == CHART_ALL_KINDS:
        return sum(metric_value(snapshot, entry, metric) for entry in HISTORY_KINDS)
    counts = snapshot.get(kind, {})
    value = counts.get(metric)
    # Snapshots written before definitions carried both stages recorded their
    # single merged status as "specified".
    if value is None and kind == "definitions" and metric == "verified":
        value = counts.get("specified")
    return value if isinstance(value, int) else 0


def chart_coordinates(
    snapshots: list[dict],
    kind: str,
    metric: str,
    max_value: int,
    window: ChartWindow,
) -> list[tuple[float, float]]:
    """Map snapshot metrics to SVG coordinates."""
    # Map history metric values into SVG coordinates.
    if not snapshots:
        return []

    times = [snapshot_time(snapshot) for snapshot in snapshots]
    dated = [time for time in times if time is not None]
    first = window.start or (min(dated) if dated else None)
    last = window.end or (max(dated) if dated else None)
    span = (last - first).total_seconds() if first is not None and last is not None else 0
    plot_width = CHART_WIDTH - CHART_PADDING_LEFT - CHART_PADDING_RIGHT
    plot_height = CHART_HEIGHT - CHART_PADDING_TOP - CHART_PADDING_BOTTOM

    coordinates = []
    for index, snapshot in enumerate(snapshots):
        time = times[index]
        if first is not None and time is not None and span > 0:
            position = (time - first).total_seconds() / span
            x = CHART_PADDING_LEFT + plot_width * min(max(position, 0), 1)
        elif len(snapshots) > 1:
            x = CHART_PADDING_LEFT + plot_width * (index / (len(snapshots) - 1))
        else:
            x = CHART_PADDING_LEFT + plot_width
        value = metric_value(snapshot, kind, metric)
        y = CHART_PADDING_TOP + plot_height * (1 - (value / max_value if max_value else 0))
        coordinates.append((x, y))
    return coordinates


def chart_max_value(raw_max: int) -> int:
    # Round up to the next five-atom tick so the top line has visual headroom.
    return max(5, ((raw_max + 4) // 5) * 5)


def displayed_points(points: list[tuple[float, float]], full_width: bool = False) -> list[tuple[float, float]]:
    # Extend sparse point sets so SVG lines and areas remain visible.
    if full_width and points:
        extended = list(points)
        left = CHART_PADDING_LEFT
        right = CHART_WIDTH - CHART_PADDING_RIGHT
        if extended[0][0] > left:
            extended.insert(0, (left, extended[0][1]))
        if extended[-1][0] < right:
            extended.append((right, extended[-1][1]))
        return extended
    if len(points) != 1:
        return points
    x, y = points[0]
    right_x = CHART_WIDTH - CHART_PADDING_RIGHT if full_width else max(x, CHART_PADDING_LEFT + 2)
    return [(CHART_PADDING_LEFT, y), (right_x, y)]


def svg_path(points: list[tuple[float, float]]) -> str:
    # Build an SVG polyline path from chart points.
    if not points:
        return ""
    head, *tail = points
    parts = [f"M {head[0]:.1f} {head[1]:.1f}"]
    parts.extend(f"L {x:.1f} {y:.1f}" for x, y in tail)
    return " ".join(parts)


def svg_area(points: list[tuple[float, float]], full_width: bool = False) -> str:
    # Build an SVG filled area under a metric line.
    if not points:
        return ""
    points = displayed_points(points, full_width=full_width)
    baseline = CHART_HEIGHT - CHART_PADDING_BOTTOM
    first_x = points[0][0]
    last_x = points[-1][0]
    return f"M {first_x:.1f} {baseline:.1f} L " + svg_path(points)[2:] + f" L {last_x:.1f} {baseline:.1f} Z"


def chart_axis_labels(snapshots: list[dict], window: ChartWindow) -> tuple[str, str]:
    # Choose start/end labels for the chart axis.
    if window.start is not None and window.end is not None:
        return (window.start.date().isoformat(), window.end.date().isoformat())
    if not snapshots:
        return ("", "")
    first = snapshots[0].get("date", "")[:10]
    last = snapshots[-1].get("date", "")[:10]
    return (first, last)


def axis_x_for_time(time: datetime, window: ChartWindow) -> float:
    # Map a timestamp into an SVG x coordinate inside the chart window.
    plot_width = CHART_WIDTH - CHART_PADDING_LEFT - CHART_PADDING_RIGHT
    if window.start is None or window.end is None:
        return CHART_PADDING_LEFT
    span = (window.end - window.start).total_seconds()
    if span <= 0:
        return CHART_PADDING_LEFT
    position = (time - window.start).total_seconds() / span
    return CHART_PADDING_LEFT + plot_width * min(max(position, 0), 1)


def short_month_day(time: datetime) -> str:
    # Format weekly tick labels.
    return f"{time.strftime('%b')} {time.day}"


def day_month(time: datetime) -> str:
    # Format compact timeframe labels.
    return f"{time.day} {time.strftime('%b')}"


def chart_tick_markup(time: datetime, window: ChartWindow, baseline: float) -> str:
    # Render one x-axis tick and rotated date label.
    x = axis_x_for_time(time, window)
    label = html_module.escape(short_month_day(time))
    return (
        f'<g class="progress-chart-tick" transform="translate({x:.1f} {baseline:.1f})">'
        f'<line y2="6"/>'
        f'<text x="{CHART_TICK_LABEL_X}" y="{CHART_TICK_LABEL_Y}" '
        f'transform="rotate(-38 {CHART_TICK_LABEL_X} {CHART_TICK_LABEL_Y})">{label}</text>'
        f'</g>'
    )


def chart_week_ticks(window: ChartWindow) -> str:
    # Render weekly x-axis ticks across the chart window.
    if window.start is None or window.end is None:
        return ""
    ticks: list[str] = []
    tick_times: list[datetime] = []
    baseline = CHART_HEIGHT - CHART_PADDING_BOTTOM

    def append_tick(time: datetime, replace_nearby: bool = False) -> None:
        x = axis_x_for_time(time, window)
        if tick_times:
            prev_x = axis_x_for_time(tick_times[-1], window)
            if abs(x - prev_x) < CHART_TICK_MIN_GAP_PX:
                if not replace_nearby:
                    return
                # Prefer the project-end label over a weekly tick that sits on top of it.
                tick_times[-1] = time
                ticks[-1] = chart_tick_markup(time, window, baseline)
                return
        tick_times.append(time)
        ticks.append(chart_tick_markup(time, window, baseline))

    current = window.start
    while current <= window.end:
        append_tick(current)
        current = current + timedelta(days=7)
    if tick_times:
        append_tick(window.end, replace_nearby=True)
    return "".join(ticks)


def plain_human_date(snapshot: dict) -> str:
    # Format a snapshot date for tooltip/attribute text (unescaped).
    parsed = snapshot_time(snapshot)
    if parsed is None:
        return str(snapshot.get("date", ""))[:10]
    return f"{parsed.strftime('%b')} {parsed.day}, {parsed.year}"


def human_date(snapshot: dict) -> str:
    # Format a snapshot date for human-readable HTML text.
    return html_module.escape(plain_human_date(snapshot))


def tracking_days(snapshots: list[dict], window: ChartWindow) -> int:
    # Count the number of calendar days covered by the chart.
    if window.start is not None and window.end is not None:
        return max(1, (window.end.date() - window.start.date()).days + 1)
    dated = [time for time in (snapshot_time(snapshot) for snapshot in snapshots) if time is not None]
    if len(dated) < 2:
        return 1
    return max(1, (max(dated).date() - min(dated).date()).days + 1)


def chart_guides(snapshots: list[dict], kind: str, metrics: tuple[str, ...], max_value: int, window: ChartWindow) -> str:
    # Render horizontal guide lines for the latest metric values, ending at the
    # latest snapshot so they do not continue past the last commit.
    guides = []
    latest_points = chart_coordinates(snapshots[-1:], kind, metrics[0] if metrics else "total", max_value, window)
    if not latest_points:
        return ""
    latest_x = latest_points[-1][0]
    latest = snapshots[-1]
    for metric in metrics:
        value = metric_value(latest, kind, metric)
        if value <= 0:
            continue
        points = chart_coordinates([latest], kind, metric, max_value, window)
        if not points:
            continue
        _x, y = points[-1]
        metric_class = html_module.escape(metric, quote=True)
        metric_text = html_module.escape(metric.title())
        guides.append(
            f'<line class="progress-chart-guide {metric_class}" '
            f'x1="{CHART_PADDING_LEFT}" y1="{y:.1f}" '
            f'x2="{latest_x:.1f}" y2="{y:.1f}">'
            f'<title>{metric_text}: {value}</title></line>'
        )
    return "".join(guides)


def chart_gridlines(max_value: int) -> str:
    # Render horizontal gridlines every five atoms.
    if max_value <= 5:
        return ""
    plot_height = CHART_HEIGHT - CHART_PADDING_TOP - CHART_PADDING_BOTTOM
    lines = []
    for value in range(5, max_value + 1, 5):
        y = CHART_PADDING_TOP + plot_height * (1 - value / max_value)
        lines.append(
            f'<g class="progress-chart-gridline">'
            f'<line x1="{CHART_PADDING_LEFT}" y1="{y:.1f}" '
            f'x2="{CHART_WIDTH - CHART_PADDING_RIGHT}" y2="{y:.1f}">'
            f'<title>{value} atoms</title></line>'
            f'<text x="{CHART_PADDING_LEFT - 8}" y="{y:.1f}">{value}</text>'
            f'</g>'
        )
    return "".join(lines)


def chart_timeframe(snapshots: list[dict], window: ChartWindow) -> str:
    # Report the span that carries data. The x-axis runs on to the project
    # deadline, but that empty tail is not part of the timeframe.
    first = window.start if window.start is not None else (snapshot_time(snapshots[0]) if snapshots else None)
    last = snapshot_time(snapshots[-1]) if snapshots else None
    if last is None:
        last = window.end
    if first is None or last is None:
        return ""
    # Spell the years out once the span crosses a year boundary, where a bare
    # "7 May - 28 Jan" reads as if the chart ran backwards.
    same_year = first.year == last.year
    first_text = html_module.escape(day_month(first) if same_year else f"{day_month(first)} {first.year}")
    last_text = html_module.escape(day_month(last) if same_year else f"{day_month(last)} {last.year}")
    return f"Data timeframe: {first_text} - {last_text}"


def chart_hit_bounds(xs: list[float]) -> list[tuple[float, float]]:
    # Split the plot at the midpoints between snapshots so each band covers the
    # points nearest to it. Overlapping bands would let a later sibling win SVG
    # hit-testing and highlight a point beside the cursor.
    if not xs:
        return []
    left_edge = CHART_PADDING_LEFT
    right_edge = CHART_WIDTH - CHART_PADDING_RIGHT
    if len(xs) == 1:
        x = xs[0]
        return [(max(left_edge, x - CHART_HIT_MIN_HALF), min(right_edge, x + CHART_HIT_MIN_HALF))]

    # The window runs past the last commit; do not claim that empty space.
    last_gap = (xs[-1] - xs[-2]) / 2
    end_edge = min(right_edge, max(xs[-1] + last_gap, xs[-1] + CHART_HIT_MIN_WIDTH))
    count = len(xs)
    # Commits landing on the same day sit a fraction of a pixel apart, which would
    # leave one of them with no reachable hover band. Hold a minimum width and let
    # it push the boundaries apart, capped so a band never strays far from its own
    # point.
    min_width = min(CHART_HIT_MIN_WIDTH, (end_edge - left_edge) / count)
    boundaries = [left_edge]
    for index in range(count - 1):
        midpoint = (xs[index] + xs[index + 1]) / 2
        earliest = boundaries[-1] + min_width
        latest = min(
            end_edge - (count - 1 - index) * min_width,
            xs[index + 1] + CHART_HIT_MAX_DRIFT,
        )
        boundaries.append(min(max(midpoint, earliest), max(latest, boundaries[-1])))
    boundaries.append(end_edge)
    return list(zip(boundaries[:-1], boundaries[1:]))


def pull_request_ref(subject: str) -> tuple[str, str]:
    # Recover the pull request behind a commit subject. Squash merges keep the
    # number as a suffix; merge commits name it up front.
    squashed = SQUASHED_PULL_RE.search(subject)
    if squashed is not None:
        return squashed.group(1), SQUASHED_PULL_RE.sub("", subject).strip()
    merged = MERGE_PULL_RE.match(subject)
    if merged is not None:
        return merged.group(1), MERGE_PULL_RE.sub("", subject).strip()
    return "", subject


def snapshot_metric_labels(snapshot: dict, kind: str, metric: str) -> set[str] | None:
    # Read the atom labels recorded behind one metric count. Snapshots written
    # before labels existed report None: unknown is not the same as empty, and
    # subtracting an empty set would credit every atom to the next commit.
    if kind == CHART_ALL_KINDS:
        parts = [snapshot_metric_labels(snapshot, entry, metric) for entry in HISTORY_KINDS]
        if any(part is None for part in parts):
            return None
        return set().union(*parts)
    counts = snapshot.get(kind, {})
    raw = counts.get(f"{metric}Labels")
    if raw is None and kind == "definitions" and metric == "verified":
        raw = counts.get("specifiedLabels")
    if not isinstance(raw, list):
        return None
    return {label for label in raw if isinstance(label, str) and label}


def new_atoms_at(
    snapshots: list[dict],
    index: int,
    kind: str,
    metrics: tuple[str, ...],
    atom_by_label: dict[str, Atom],
) -> list[dict]:
    """Return atoms that first reached a metric at one snapshot."""
    # Report the atoms that first reached a metric at this snapshot.
    seen: dict[str, dict] = {}
    for metric in metrics:
        current = snapshot_metric_labels(snapshots[index], kind, metric)
        previous = snapshot_metric_labels(snapshots[index - 1], kind, metric) if index > 0 else set()
        if current is None or previous is None:
            continue
        for label in sorted(current - previous):
            atom = atom_by_label.get(label)
            entry = seen.setdefault(
                label,
                {
                    "label": label,
                    "title": atom.title if atom is not None else "",
                    "href": normalize_atom_href(atom.chapter, atom.href) if atom is not None else "",
                    "metrics": [],
                },
            )
            entry["metrics"].append(metric)
    return [seen[label] for label in sorted(seen)]


def group_indices_by_day(snapshots: list[dict]) -> list[list[int]]:
    # Collect the snapshots that share a calendar day. Several commits can land
    # within minutes of each other, which would otherwise stack points on one x.
    groups: list[list[int]] = []
    current_day: str | None = None
    for index, snapshot in enumerate(snapshots):
        time = snapshot_time(snapshot)
        day = time.date().isoformat() if time is not None else str(snapshot.get("date", ""))[:10]
        if groups and day == current_day:
            groups[-1].append(index)
            continue
        groups.append([index])
        current_day = day
    return groups


def commit_ref(snapshot: dict) -> tuple[str, str, str]:
    # Name a snapshot's commit by its pull request where one merged it, and by
    # the short hash otherwise.
    pull_request, subject = pull_request_ref(str(snapshot.get("subject") or "").strip())
    short_commit = str(snapshot.get("shortCommit") or snapshot.get("commit") or "").strip()
    full_commit = str(snapshot.get("commit") or short_commit).strip()
    if pull_request:
        return f"#{pull_request}", f"{REPO_PULL_URL}{pull_request}", subject
    return short_commit, (f"{REPO_COMMIT_URL}{full_commit}" if full_commit else ""), subject


def commit_entry(
    snapshots: list[dict],
    index: int,
    kind: str,
    metrics: tuple[str, ...],
    atom_by_label: dict[str, Atom],
) -> dict:
    """Build the history-card data for one commit."""
    # Describe one commit for its own card: the state it left behind, where it
    # links, and what it added.
    snapshot = snapshots[index]
    ref, url, subject = commit_ref(snapshot)
    return {
        "ref": ref,
        "url": url,
        "subject": subject,
        "metrics": {
            metric: metric_value(snapshot, kind, metric) for metric in ("total",) + metrics
        },
        "newAtoms": new_atoms_at(snapshots, index, kind, metrics, atom_by_label),
    }


def chart_hover_layer(
    snapshots: list[dict],
    groups: list[list[int]],
    kind: str,
    metrics: tuple[str, ...],
    max_value: int,
    window: ChartWindow,
    atom_by_label: dict[str, Atom],
) -> str:
    """Render chart hover targets and metric markers."""
    # Emit focusable hover targets, crosshairs, and metric dots for each day.
    if not snapshots or not groups:
        return ""
    points = [snapshots[group[-1]] for group in groups]
    total_points = chart_coordinates(points, kind, "total", max_value, window)
    metric_points = {
        metric: chart_coordinates(points, kind, metric, max_value, window)
        for metric in metrics
    }
    bounds = chart_hit_bounds([x for x, _y in total_points])
    baseline = CHART_HEIGHT - CHART_PADDING_BOTTOM
    plot_height = baseline - CHART_PADDING_TOP
    marks = []
    for index, group in enumerate(groups):
        snapshot = points[index]
        x, total_y = total_points[index]
        band_start, band_end = bounds[index]
        date_text = plain_human_date(snapshot)
        total_text = str(metric_value(snapshot, kind, "total"))
        attrs = [
            f'data-date="{html_module.escape(date_text, quote=True)}"',
            f'data-total="{html_module.escape(total_text, quote=True)}"',
        ]
        for metric in metrics:
            attrs.append(
                f'data-{html_module.escape(metric, quote=True)}="'
                f'{html_module.escape(str(metric_value(snapshot, kind, metric)), quote=True)}"'
            )
        commits = [
            commit_entry(snapshots, entry, kind, metrics, atom_by_label) for entry in group
        ]
        payload = html_module.escape(json.dumps(commits, separators=(",", ":")), quote=True)
        attrs.append(f"data-commits='{payload}'")
        dots = [
            f'<circle class="progress-chart-dot total" cx="{x:.1f}" cy="{total_y:.1f}" '
            f'r="{CHART_DOT_RADIUS}"/>'
        ]
        for metric in metrics:
            _mx, my = metric_points[metric][index]
            metric_class = html_module.escape(metric, quote=True)
            dots.append(
                f'<circle class="progress-chart-dot {metric_class}" '
                f'cx="{x:.1f}" cy="{my:.1f}" r="{CHART_DOT_RADIUS}"/>'
            )
        # Cap the crosshair at the highest dot of the day: running it to the top
        # of the plot would cross the total line and point at nothing.
        top_y = min([total_y] + [metric_points[metric][index][1] for metric in metrics])
        marks.append(
            f'<g class="progress-chart-hit" tabindex="0" role="button" '
            f'aria-label="{html_module.escape(date_text, quote=True)}: '
            f'total {html_module.escape(total_text, quote=True)}" '
            f'{" ".join(attrs)}>'
            f'<rect class="progress-chart-hitarea" x="{band_start:.1f}" y="{CHART_PADDING_TOP}" '
            f'width="{band_end - band_start:.1f}" height="{plot_height}" />'
            f'<line class="progress-chart-crosshair" x1="{x:.1f}" y1="{top_y:.1f}" '
            f'x2="{x:.1f}" y2="{baseline}" />'
            f'{"".join(dots)}'
            f'</g>'
        )
    return "".join(marks)


def progress_chart(
    title: str,
    kind: str,
    metrics: tuple[str, ...],
    snapshots: list[dict],
    window: ChartWindow,
    max_value: int,
    atom_by_label: dict[str, Atom],
) -> str:
    """Render one complete progress-chart card."""
    # Render one complete progress chart card.
    if not snapshots:
        return ""
    # Plot the end-of-day state: commits hours apart would otherwise stack on one
    # x and draw a vertical step.
    groups = group_indices_by_day(snapshots)
    daily = [snapshots[group[-1]] for group in groups]
    total_points = chart_coordinates(daily, kind, "total", max_value, window)
    # Stop series at the latest snapshot/commit; the empty future window stays blank.
    total_path = html_module.escape(svg_path(displayed_points(total_points)), quote=True)
    metric_paths = []
    latest = daily[-1]
    legend_items = [f'<span><i class="progress-swatch total"></i>Total {metric_value(latest, kind, "total")}</span>']
    for metric in metrics:
        points = chart_coordinates(daily, kind, metric, max_value, window)
        path = html_module.escape(svg_path(displayed_points(points)), quote=True)
        area = html_module.escape(svg_area(points), quote=True)
        metric_class = html_module.escape(metric, quote=True)
        metric_label = html_module.escape(metric.title())
        metric_paths.append(f'<path class="progress-chart-area {metric_class}" d="{area}"/>')
        metric_paths.append(f'<path class="progress-chart-line {metric_class}" d="{path}"/>')
        metric_value_text = metric_value(latest, kind, metric)
        legend_items.append(f'<span><i class="progress-swatch {metric_class}"></i>{metric_label} {metric_value_text}</span>')
    timeframe_text = chart_timeframe(daily, window)
    title_text = html_module.escape(title)
    gridlines = chart_gridlines(max_value)
    guides = chart_guides(daily, kind, metrics, max_value, window)
    week_ticks = chart_week_ticks(window)
    hover_layer = chart_hover_layer(snapshots, groups, kind, metrics, max_value, window, atom_by_label)
    if timeframe_text:
        legend_items.append(f'<span class="progress-chart-timeframe">{timeframe_text}</span>')
    legend = "".join(legend_items)
    metric_markup = "".join(metric_paths)
    metrics_attr = html_module.escape(",".join(("total",) + metrics), quote=True)
    return f'''
        <article class="progress-chart-card" data-progress-metrics="{metrics_attr}">
          <div class="progress-chart-wrap">
            <svg class="progress-chart" viewBox="0 0 {CHART_WIDTH} {CHART_HEIGHT}" role="img" aria-label="{title_text} progress over time">
              <line class="progress-chart-axis" x1="{CHART_PADDING_LEFT}" y1="{CHART_HEIGHT - CHART_PADDING_BOTTOM}" x2="{CHART_WIDTH - CHART_PADDING_RIGHT}" y2="{CHART_HEIGHT - CHART_PADDING_BOTTOM}"/>
              <line class="progress-chart-axis" x1="{CHART_PADDING_LEFT}" y1="{CHART_PADDING_TOP}" x2="{CHART_PADDING_LEFT}" y2="{CHART_HEIGHT - CHART_PADDING_BOTTOM}"/>
              {gridlines}
              {guides}
              <path class="progress-chart-line total" d="{total_path}"/>
              {metric_markup}
              {week_ticks}
              {hover_layer}
            </svg>
            <div class="progress-chart-tooltip" hidden></div>
          </div>
          <div class="progress-chart-pins" aria-label="Pinned snapshots" hidden></div>
          <div class="progress-chart-legend">{legend}</div>
        </article>'''


def print_progress_charts(history_file: Path | None, atom_by_label: dict[str, Atom]) -> None:
    # Print the combined definition and theorem progress chart section.
    history = load_history_document(history_file)
    snapshots = sorted(
        snapshots_on_this_branch(history.get("snapshots", [])),
        key=lambda snapshot: snapshot_time(snapshot) or datetime.min.replace(tzinfo=timezone.utc),
    )
    if not snapshots:
        return
    window = chart_window(history, snapshots)
    max_value = chart_max_value(
        max(metric_value(snapshot, CHART_ALL_KINDS, "total") for snapshot in snapshots)
    )
    print('      <div class="progress-history" aria-label="Blueprint progress chart">')
    print('        <div class="progress-chart-grid">')
    print(progress_chart(
        "Specified and verified atoms",
        CHART_ALL_KINDS,
        ("specified", "verified"),
        snapshots,
        window,
        max_value,
        atom_by_label,
    ))
    print('        </div>')
    print('      </div>')


def print_html_summary(atoms: list[Atom], history_file: Path | None = None, site_dir: Path | None = None) -> None:
    # Print the root HTML status table, charts, and references section.
    chapters = summarize_by_chapter(atoms)
    ready_next_by_chapter = load_ready_next_by_chapter(site_dir) if site_dir is not None else {}
    current_blockers_by_chapter = load_current_blockers_by_chapter(site_dir) if site_dir is not None else {}
    atom_by_label = {atom.label: atom for atom in atoms}

    def items_by_kind_by_chapter(items_by_chapter: dict[str, list[ReadyNextItem]]) -> dict[str, dict[str, list[Atom]]]:
        atoms_by_chapter: dict[str, dict[str, list[Atom]]] = {}
        for chapter, items in items_by_chapter.items():
            kind_map: dict[str, list[Atom]] = {"definition": [], "theorem": []}
            for item in items:
                atom = atom_by_label.get(item.label)
                if atom is None:
                    continue
                kind_map[atom.kind].append(atom)
            atoms_by_chapter[chapter] = kind_map
        return atoms_by_chapter

    ready_next_atoms_by_chapter = items_by_kind_by_chapter(ready_next_by_chapter)
    current_blocker_atoms_by_chapter = items_by_kind_by_chapter(current_blockers_by_chapter)
    all_ready_next_definitions = [
        atom for chapter_map in ready_next_atoms_by_chapter.values() for atom in chapter_map["definition"]
    ]
    all_ready_next_theorems = merge_atoms(
        [
            atom
            for chapter_map in ready_next_atoms_by_chapter.values()
            for atom in chapter_map["theorem"]
        ],
        [
            atom
            for chapter_map in current_blocker_atoms_by_chapter.values()
            for atom in chapter_map["theorem"]
        ],
    )
    print('    <section class="blueprint-status" aria-labelledby="blueprint-status-heading">')
    print('      <h2 id="blueprint-status-heading">Blueprint Status and Progress</h2>')
    print_progress_charts(history_file, atom_by_label)
    print('      <table class="status-table" aria-label="Per-chapter blueprint status">')
    print('        <thead>')
    print('          <tr><th scope="col" rowspan="2">Chapter</th><th scope="colgroup" colspan="4">Definitions</th><th class="theorem-group" scope="colgroup" colspan="4">Theorems</th></tr>')
    print('          <tr><th scope="col">Total</th><th scope="col">Specified</th><th scope="col">Verified</th><th scope="col">Ready next</th><th class="theorem-group" scope="col">Total</th><th scope="col">Specified</th><th scope="col">Verified</th><th scope="col">Ready next</th></tr>')
    print('        </thead>')
    print('        <tbody>')
    all_cells = "".join(
        [
            status_count_cell("ALL", "definition", "total", [atom for atom in atoms if atom.kind == "definition"]),
            status_count_cell("ALL", "definition", "specified", [atom for atom in atoms if atom.kind == "definition" and atom.specified]),
            status_count_cell("ALL", "definition", "verified", [atom for atom in atoms if atom.kind == "definition" and atom.verified]),
            status_count_cell("ALL", "definition", "ready next", all_ready_next_definitions),
            status_count_cell("ALL", "theorem", "total", [atom for atom in atoms if atom.kind == "theorem"], "theorem-group"),
            status_count_cell("ALL", "theorem", "specified", [atom for atom in atoms if atom.kind == "theorem" and atom.specified]),
            status_count_cell("ALL", "theorem", "verified", [atom for atom in atoms if atom.kind == "theorem" and atom.verified]),
            status_count_cell("ALL", "theorem", "ready next", all_ready_next_theorems),
        ]
    )
    print(f'          <tr class="status-all-row"><th scope="row">ALL</th>{all_cells}</tr>')
    for chapter in sorted(chapters, key=chapter_sort_key):
        chapter_text = html_module.escape(chapter_title(chapter))
        definition_total = atoms_for(atoms, chapter, "definition", "total")
        definition_specified = atoms_for(atoms, chapter, "definition", "specified")
        definition_verified = atoms_for(atoms, chapter, "definition", "verified")
        theorem_total = atoms_for(atoms, chapter, "theorem", "total")
        theorem_specified = atoms_for(atoms, chapter, "theorem", "specified")
        theorem_verified = atoms_for(atoms, chapter, "theorem", "verified")
        theorem_ready_next = merge_atoms(
            ready_next_atoms_by_chapter.get(chapter, {}).get("theorem", []),
            current_blocker_atoms_by_chapter.get(chapter, {}).get("theorem", []),
        )
        cells = "".join(
            [
                status_count_cell(chapter, "definition", "total", definition_total),
                status_count_cell(chapter, "definition", "specified", definition_specified),
                status_count_cell(chapter, "definition", "verified", definition_verified),
                status_count_cell(
                    chapter,
                    "definition",
                    "ready next",
                    ready_next_atoms_by_chapter.get(chapter, {}).get("definition", []),
                ),
                status_count_cell(chapter, "theorem", "total", theorem_total, "theorem-group"),
                status_count_cell(chapter, "theorem", "specified", theorem_specified),
                status_count_cell(chapter, "theorem", "verified", theorem_verified),
                status_count_cell(chapter, "theorem", "ready next", theorem_ready_next),
            ]
        )
        chapter_href = html_module.escape(f"{chapter}/", quote=True)
        print(f'          <tr><th scope="row"><a class="status-chapter-link" href="{chapter_href}">{chapter_text}</a></th>{cells}</tr>')
    print('        </tbody>')
    print('      </table>')
    print('      <section class="status-references" aria-labelledby="status-references-heading">')
    print('        <h3 id="status-references-heading">References</h3>')
    print('        <ul>')
    print('          <li class="status-ref-item"><a class="status-ref-title" href="https://eprint.iacr.org/2018/1037" target="_blank" rel="noreferrer noopener">The Double Ratchet: Security Notions, Proofs, and Modularization for the Signal Protocol</a><span class="status-ref-authors">Joel Alwen, Sandro Coretti, Yevgeniy Dodis</span><span class="status-ref-venue">EUROCRYPT 2019</span></li>')
    print('          <li class="status-ref-item"><a class="status-ref-title" href="https://eprint.iacr.org/2025/078" target="_blank" rel="noreferrer noopener">Triple Ratchet: A Bandwidth-Efficient Hybrid-Secure Signal Protocol</a><span class="status-ref-authors">Yevgeniy Dodis, Daniel Jost, Shuichi Katsumata, Thomas Prest, Rolfe Schmidt</span><span class="status-ref-venue">EUROCRYPT 2025</span></li>')
    print('          <li class="status-ref-item"><a class="status-ref-title" href="https://eprint.iacr.org/2025/2267" target="_blank" rel="noreferrer noopener">How to Compare Bandwidth-Constrained Two-Party Secure Messaging Protocols: A Quest for a More Efficient and Secure Post-Quantum Protocol</a><span class="status-ref-authors">Benedikt Auerbach, Yevgeniy Dodis, Daniel Jost, Shuichi Katsumata, Rolfe Schmidt</span><span class="status-ref-venue">USENIX Security 2025</span></li>')
    print('          <li class="status-ref-item"><a class="status-ref-title" href="https://github.com/Verified-zkEVM/VCV-io" target="_blank" rel="noreferrer noopener">VCV-io</a><span class="status-ref-authors">Formalized Cryptography Proofs in Lean 4</span><span class="status-ref-venue">GitHub Repository</span></li>')
    print('          <li class="status-ref-item"><a class="status-ref-title" href="https://github.com/Beneficial-AI-Foundation/secure-messaging" target="_blank" rel="noreferrer noopener">secure-messaging (project source)</a><span class="status-ref-authors">Lean/VCVio specifications and proofs for secure messaging protocols</span><span class="status-ref-venue">GitHub Repository</span></li>')
    print('        </ul>')
    print('      </section>')
    print('    </section>')


def json_report(atoms: list[Atom]) -> dict:
    # Build a machine-readable summary of atom status.
    totals = summarize(atoms)
    chapters = summarize_by_chapter(atoms)
    return {
        "summary": {
            kind: {
                "total": totals[kind]["total"],
                "specified": totals[kind]["specified"],
                "verified": totals[kind]["verified"],
                "missing": totals[kind]["total"] - totals[kind]["specified"],
                "unproved": totals[kind]["specified"] - totals[kind]["verified"],
            }
            for kind in TRACKED_KINDS
        },
        "chapters": {
            chapter: {
                kind: {
                    "total": chapter_totals[kind]["total"],
                    "specified": chapter_totals[kind]["specified"],
                    "verified": chapter_totals[kind]["verified"],
                }
                for kind in TRACKED_KINDS
            }
            for chapter, chapter_totals in sorted(chapters.items())
        },
        # Issue numbers select the tracked set but are not part of the report format.
        "atoms": [{k: v for k, v in atom.__dict__.items() if k != "issues"} for atom in atoms],
    }


def main() -> None:
    # Parse CLI options and choose text, JSON, or HTML output.
    parser = argparse.ArgumentParser(description="Aggregate Verso blueprint atom status from the rendered site manifest.")
    parser.add_argument("--site-dir", type=Path, default=DEFAULT_SITE_DIR)
    parser.add_argument("--all-atoms", action="store_true", help="Report every rendered Blueprint atom, including untracked helpers.")
    parser.add_argument("--by-chapter", action="store_true")
    parser.add_argument("--html-summary", action="store_true")
    parser.add_argument("--history-file", type=Path)
    parser.add_argument("--json", action="store_true", dest="as_json")
    args = parser.parse_args()

    atoms = load_atoms(args.site_dir) if args.all_atoms else load_tracked_atoms(args.site_dir)
    if args.html_summary:
        print_html_summary(atoms, args.history_file, args.site_dir)
    elif args.as_json:
        print(json.dumps(json_report(atoms), indent=2, sort_keys=True))
    else:
        print_text_report(atoms, args.by_chapter)


if __name__ == "__main__":
    main()
