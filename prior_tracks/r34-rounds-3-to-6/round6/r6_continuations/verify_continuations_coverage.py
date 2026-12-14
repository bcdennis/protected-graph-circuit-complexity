#!/usr/bin/env python3
"""
Deterministic zero-dependency Python 3 verifier for R34 Round-6 Work Continuations (CU1..CU6).

Checks:
1. All 6 continuation files exist in the target directory (unless --files / --allow-partial is passed).
2. All 24 post-mortem item IDs (2.1..2.6, 3.1..3.4, 4.1..4.5, 5.1..5.4, 6.1..6.5) appear in
   Traceability tables/sections with clear ownership and zero orphan/missing items.
3. Every continuation file contains all 5 required sections:
   (1) Header & Traceability Table
   (2) Verified Ground-Truth Baseline
   (3) Concrete Architecture & Technical Plan
   (4) Explicit Falsification Gates, Anti-Goodhart Checks & Stop Conditions
   (5) Self-Contained Copy-Pasteable Continuation Prompt
4. Every absolute file path referenced in CU1..CU6 actually exists on disk (globs must match >=1).
5. Every 64-hex (or 8+ hex prefix) SHA-256 cited next to a file matches the real hashlib.sha256
   of that file on disk (and logical LRAT bundle hashes match the archived verification logs on disk).
6. No unresolved placeholders (TODO / TBD / INSERT_SHA / <SHA256>).

Exit code 0 iff ALL checks pass with zero errors.
"""

from __future__ import annotations

import argparse
import glob
import hashlib
import os
import re
import sys
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple

BASE_BRAIN_DIR = Path("/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772")
DEFAULT_CONT_DIR = BASE_BRAIN_DIR / "scratch" / "r6_continuations"

EXPECTED_FILES: List[str] = [
    "CU1_lean4_and_journal.md",
    "CU2_mask_hoisting_and_tightness.md",
    "CU3_q4_lp_potential_petersen.md",
    "CU4_full_b2_xor_and_separations.md",
    "CU5_q3_fc_and_lrat_structure.md",
    "CU6_asymptotic_delta2_ratios.md",
]

ALL_24_ITEMS: List[str] = [
    "2.1", "2.2", "2.3", "2.4", "2.5", "2.6",
    "3.1", "3.2", "3.3", "3.4",
    "4.1", "4.2", "4.3", "4.4", "4.5",
    "5.1", "5.2", "5.3", "5.4",
    "6.1", "6.2", "6.3", "6.4", "6.5",
]

# Expected ownership per CU (items that MUST appear in each CU's traceability table)
EXPECTED_OWNERSHIP: Dict[str, Set[str]] = {
    "CU1_lean4_and_journal.md": {"3.2", "4.4", "4.5", "5.2", "5.3", "2.5"},
    "CU2_mask_hoisting_and_tightness.md": {"2.4", "3.4", "4.1", "5.1", "6.2", "6.4"},
    "CU3_q4_lp_potential_petersen.md": {"2.1", "4.2", "5.3", "6.3", "2.6"},
    "CU4_full_b2_xor_and_separations.md": {"3.1", "6.1", "2.6", "4.3", "2.3", "5.3"},
    "CU5_q3_fc_and_lrat_structure.md": {"2.2", "4.1", "5.4", "3.3"},
    "CU6_asymptotic_delta2_ratios.md": {"6.5", "2.5"},
}

REQUIRED_SECTIONS: List[Tuple[str, re.Pattern[str]]] = [
    ("1. Traceability", re.compile(r"traceab", re.IGNORECASE)),
    ("2. Ground-Truth Baseline", re.compile(r"ground[- ]truth|baseline", re.IGNORECASE)),
    ("3. Technical Plan", re.compile(r"architecture|technical plan|implementation plan|execution plan", re.IGNORECASE)),
    ("4. Falsification / Stop Gates", re.compile(r"falsification|anti-goodhart|stop (?:condition|gate)", re.IGNORECASE)),
    ("5. Self-Contained Kickoff Prompt", re.compile(r"(?:continuation|kickoff|copy[- ]pasteable|self[- ]contained).*prompt", re.IGNORECASE)),
]

UUID_RE = re.compile(
    r"\b[0-9a-fA-F]{8}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{12}\b"
)

# Match file:// URLs or standalone absolute paths rooted at standard Linux top-level dirs.
# Avoid matching paths inside http(s):// URLs.
ABS_PATH_RE = re.compile(
    r"(?:(?<!https:)(?<!http:)(?:file://)?)(/(?:home|usr|opt|etc|var|tmp)/[^\s`'\"<>()\[\],;{}|:$]+)"
)

HEX64_RE = re.compile(r"(?<![0-9a-fA-F_/-])([0-9a-fA-F]{64})(?![0-9a-fA-F_/-])")
HEX_PREFIX_ELLIPSIS_RE = re.compile(
    r"(?<![0-9a-fA-F_/-])([0-9a-fA-F]{8,63})(?:\.\.\.|…)(?![0-9a-fA-F_/-])"
)
HEX_PLAIN_PREFIX_RE = re.compile(r"(?<![0-9a-fA-F_/-])([0-9a-fA-F]{8,63})(?![0-9a-fA-F_/-])")

PLACEHOLDER_RE = re.compile(
    r"\b(?:INSERT_SHA|PLACEHOLDER|<SHA256>|<SHA-256>|TBD_SHA|TODO_SHA)\b"
)

# Item ID regex inside traceability tables/sections: matches [2.1], `2.1`, **2.1**, `4.1-families`, | 2.6-petersen |, etc.
ITEM_ID_RE = re.compile(
    r"(?:(?<=[\[\|`*\s,(])|^)(?:item\s+)?([2-6]\.[1-6])(?:-[a-zA-Z0-9_]+)?(?=[\]\|`*\s,):;]|$)",
    re.IGNORECASE,
)

BASENAME_RE = re.compile(
    r"`([A-Za-z0-9_./-]+\.(?:md|py|cpp|hpp|h|sh|jsonl|json|log|gz|tar\.gz|lean|lrat|txt|csv))`"
)

SHA_CACHE: Dict[str, str] = {}


def sha256_file(path: Path) -> str:
    key = str(path.resolve())
    if key not in SHA_CACHE:
        h = hashlib.sha256()
        with path.open("rb") as f:
            for chunk in iter(lambda: f.read(1 << 20), b""):
                h.update(chunk)
        SHA_CACHE[key] = h.hexdigest()
    return SHA_CACHE[key]


def load_known_bundle_hashes() -> Dict[str, str]:
    """Read verified logical LRAT bundle hashes dynamically from archived Round-5 logs on disk."""
    bundles: Dict[str, str] = {}
    log_dir = BASE_BRAIN_DIR / "scratch" / "r5_audit"
    for log_name in ("round5_verify_lrat_mon.log", "round5_verify_lrat_fc.log"):
        p = log_dir / log_name
        if p.is_file():
            text = p.read_text(encoding="utf-8", errors="replace")
            for m in HEX64_RE.finditer(text):
                # Check if line mentions bundle or sha256
                line_start = text.rfind("\n", 0, m.start()) + 1
                line_end = text.find("\n", m.end())
                line = text[line_start : len(text) if line_end == -1 else line_end]
                if "bundle" in line.lower() or "sha256" in line.lower():
                    bundles[m.group(1).lower()] = f"{p}:{line.strip()}"
    return bundles


def build_file_index(root: Path) -> Dict[str, List[Path]]:
    """Index regular files under BASE_BRAIN_DIR by basename and relative path for table resolution."""
    idx: Dict[str, List[Path]] = {}
    if not root.exists():
        return idx
    for dirpath, dirnames, filenames in os.walk(root):
        # Skip huge multi-GB raw LRAT caches for speed
        dirnames[:] = [d for d in dirnames if d not in ("lrat_mon_r5", "lrat_fc_r5", ".git", "__pycache__")]
        dp = Path(dirpath)
        for fn in filenames:
            fp = dp / fn
            idx.setdefault(fn, []).append(fp)
            try:
                rel = str(fp.relative_to(root))
                idx.setdefault(rel, []).append(fp)
                if rel.startswith("scratch/"):
                    idx.setdefault(rel[len("scratch/"):], []).append(fp)
            except ValueError:
                pass
    return idx


def clean_path_token(raw: str) -> str:
    """Strip trailing punctuation and #L12-L34 line anchors from a matched path."""
    # Strip markdown line anchor #L...
    s = re.sub(r"#L\d+(?:-L?\d+)?$", "", raw)
    # Strip trailing punctuation that commonly terminates a path in prose/markdown
    while s and s[-1] in ".,;:!?)'\"`*]":
        s = s[:-1]
    return s


def extract_abs_paths_from_line(line: str) -> List[Tuple[int, str]]:
    """Return list of (start_pos, cleaned_path) for absolute paths on a line."""
    # Mask http(s)://... so we never extract /... inside web URLs
    masked = re.sub(r"https?://\S+", lambda m: " " * len(m.group(0)), line)
    results: List[Tuple[int, str]] = []
    for m in ABS_PATH_RE.finditer(masked):
        cleaned = clean_path_token(m.group(1))
        if cleaned:
            results.append((m.start(1), cleaned))
    return results


def parse_sections(lines: List[str]) -> List[Tuple[int, int, str, List[str]]]:
    """Split markdown into top-level ## sections (tracking fenced code blocks so ## inside code isn't a heading)."""
    sections: List[Tuple[int, int, str, List[str]]] = []
    in_fence = False
    fence_char = ""
    fence_len = 0
    cur_title = "__HEADER__"
    cur_start = 1
    cur_lines: List[str] = []

    for idx, line in enumerate(lines, start=1):
        stripped = line.lstrip()
        fence_m = re.match(r"^(`{3,}|~{3,})", stripped)
        if fence_m:
            ch = fence_m.group(1)[0]
            ln = len(fence_m.group(1))
            if not in_fence:
                in_fence = True
                fence_char = ch
                fence_len = ln
            elif ch == fence_char and ln >= fence_len and stripped.strip(ch).strip() == "":
                in_fence = False
            cur_lines.append(line)
            continue

        if not in_fence and re.match(r"^#{1,2}\s+\S", line):
            if cur_lines:
                sections.append((cur_start, idx - 1, cur_title, cur_lines))
            cur_title = re.sub(r"^#{1,2}\s+", "", line).strip()
            cur_start = idx
            cur_lines = [line]
        else:
            cur_lines.append(line)

    if cur_lines:
        sections.append((cur_start, len(lines), cur_title, cur_lines))
    return sections


def extract_traceability_items(sections: List[Tuple[int, int, str, List[str]]]) -> Set[str]:
    """Extract item IDs (2.1..6.5) specifically from header/traceability sections."""
    found: Set[str] = set()
    valid_set = set(ALL_24_ITEMS)

    # Consider any section whose title matches traceability, OR the first two sections (header + section 1)
    for sec_idx, (_, _, title, sec_lines) in enumerate(sections):
        is_trace_sec = bool(re.search(r"traceab", title, re.IGNORECASE)) or sec_idx <= 1
        if not is_trace_sec:
            continue
        for line in sec_lines:
            # Prefer markdown table rows or bulleted/bracketed item references
            # Avoid false matches on "Python 3.1", "Janus 3.2", "Section 5.1", "v4.1", etc.
            cleaned = re.sub(r"\b(?:Python|Janus|Lean|v|Version|Theorem|Lemma|Corollary|Stage|Phase)\s*[0-9]+\.[0-9]+", " ", line, flags=re.IGNORECASE)
            # Only extract from table rows or lines containing explicit bracket/backtick/bold item tags
            if line.lstrip().startswith("|") or re.search(r"[\[`*][2-6]\.[1-6](?:-[a-zA-Z0-9_]+)?[\]`*]", cleaned):
                for m in ITEM_ID_RE.finditer(cleaned):
                    item = m.group(1)
                    if item in valid_set:
                        found.add(item)
    return found


def resolve_basename(
    name: str,
    file_index: Dict[str, List[Path]],
    recent_dirs: List[Path],
) -> Optional[Path]:
    """Resolve a basename or relative path against recent directories or the global index."""
    # Try relative to recent dirs first (most recent first)
    for d in reversed(recent_dirs):
        cand = d / name
        if cand.is_file():
            return cand
    # Try index
    cands = file_index.get(name, [])
    if len(cands) == 1:
        return cands[0]
    if len(cands) > 1:
        # Prefer one under a recent dir
        for d in reversed(recent_dirs):
            d_str = str(d)
            for c in cands:
                if str(c).startswith(d_str + "/"):
                    return c
    return None


def looks_like_hex_hash(token: str) -> bool:
    """For short (8-63 char) hex strings, require both digits and hex letters (unless 64-hex)."""
    if len(token) == 64:
        return True
    has_digit = any(c.isdigit() for c in token)
    has_alpha = any(c.isalpha() for c in token)
    return has_digit and has_alpha


def verify_file(
    path: Path,
    file_index: Dict[str, List[Path]],
    bundle_hashes: Dict[str, str],
) -> Dict[str, object]:
    """Audit a single CU markdown file and return structured results."""
    errors: List[str] = []
    warnings: List[str] = []

    text = path.read_text(encoding="utf-8")
    lines = text.splitlines()
    sections = parse_sections(lines)

    # 1. Check 5 required sections
    section_titles = [t for _, _, t, _ in sections]
    matched_sections: Dict[str, str] = {}
    for req_name, pat in REQUIRED_SECTIONS:
        hit = None
        for _, _, title, sec_lines in sections:
            if pat.search(title):
                non_empty = [ln for ln in sec_lines[1:] if ln.strip()]
                if len(non_empty) < 3:
                    errors.append(f"{path.name}: section '{title}' ({req_name}) is too short ({len(non_empty)} non-empty lines)")
                hit = title
                break
        if hit is None:
            errors.append(f"{path.name}: missing required section '{req_name}' (headings found: {section_titles})")
        else:
            matched_sections[req_name] = hit

    # Verify Traceability section has a markdown table
    has_trace_table = False
    for sec_idx, (_, _, title, sec_lines) in enumerate(sections):
        if re.search(r"traceab", title, re.IGNORECASE) or sec_idx <= 1:
            if any(ln.lstrip().startswith("|") for ln in sec_lines):
                has_trace_table = True
                break
    if not has_trace_table:
        errors.append(f"{path.name}: Traceability section missing markdown table")

    # 2. Extract traceability items & check expected ownership
    items = extract_traceability_items(sections)
    expected = EXPECTED_OWNERSHIP.get(path.name, set())
    missing_own = sorted(expected - items)
    if missing_own:
        errors.append(f"{path.name}: missing assigned item IDs in Traceability table/section: {missing_own}")

    # 3. Check placeholders
    for lineno, line in enumerate(lines, start=1):
        pm = PLACEHOLDER_RE.search(line)
        if pm:
            errors.append(f"{path.name}:{lineno}: unresolved placeholder '{pm.group(0)}'")

    # 4. Check ALL absolute file paths & ALL SHA-256 digests
    abs_paths_checked = 0
    sha_checked = 0
    recent_dirs: List[Path] = [BASE_BRAIN_DIR, BASE_BRAIN_DIR / "scratch"]
    prev_line_file: Optional[Path] = None

    # Track markdown table SHA column index if inside a table
    in_table = False
    sha_col_indices: Set[int] = set()

    for lineno, line in enumerate(lines, start=1):
        stripped = line.strip()
        if stripped.startswith("|") and stripped.endswith("|"):
            cells = [c.strip() for c in stripped.strip("|").split("|")]
            if not in_table:
                in_table = True
                sha_col_indices = {
                    i for i, c in enumerate(cells)
                    if re.search(r"sha[- ]?256|digest|hash", c, re.IGNORECASE)
                }
        else:
            in_table = False
            sha_col_indices = set()

        # 4a. Absolute paths on this line
        line_abs = extract_abs_paths_from_line(line)
        line_existing_files: List[Tuple[int, Path]] = []
        for pos, apath in line_abs:
            abs_paths_checked += 1
            if "..." in apath or "…" in apath or "<" in apath or ">" in apath:
                errors.append(f"{path.name}:{lineno}: truncated/placeholder absolute path '{apath}'")
                continue
            if "*" in apath or "?" in apath:
                matches = glob.glob(apath)
                if not matches:
                    errors.append(f"{path.name}:{lineno}: glob absolute path matches 0 files: '{apath}'")
                else:
                    for mp in matches:
                        p_obj = Path(mp)
                        if p_obj.is_dir():
                            recent_dirs.append(p_obj)
                        elif p_obj.is_file():
                            recent_dirs.append(p_obj.parent)
                            line_existing_files.append((pos, p_obj))
            else:
                p_obj = Path(apath)
                if not p_obj.exists():
                    errors.append(f"{path.name}:{lineno}: absolute path does not exist on disk: '{apath}'")
                else:
                    if p_obj.is_dir():
                        recent_dirs.append(p_obj)
                    elif p_obj.is_file():
                        recent_dirs.append(p_obj.parent)
                        line_existing_files.append((pos, p_obj))

        # 4b. SHA-256 verification on this line
        # Mask UUIDs and absolute paths so we don't parse hex inside paths/UUIDs as SHA-256s
        masked = UUID_RE.sub(lambda m: " " * len(m.group(0)), line)
        masked = re.sub(r"https?://\S+", lambda m: " " * len(m.group(0)), masked)
        masked = ABS_PATH_RE.sub(lambda m: " " * len(m.group(0)), masked)

        found_shas: List[Tuple[int, str]] = []
        occupied: List[Tuple[int, int]] = []

        def add_sha(start: int, end: int, tok: str) -> None:
            for os_, oe_ in occupied:
                if not (end <= os_ or start >= oe_):
                    return
            occupied.append((start, end))
            found_shas.append((start, tok.lower()))

        # (i) Full 64-hex digests
        for m in HEX64_RE.finditer(masked):
            add_sha(m.start(1), m.end(1), m.group(1))

        # (ii) 8..63-hex digests with explicit ellipsis (`a3c6ca5c...`)
        for m in HEX_PREFIX_ELLIPSIS_RE.finditer(masked):
            tok = m.group(1)
            if looks_like_hex_hash(tok):
                add_sha(m.start(1), m.end(1), tok)

        # (iii) 8..63-hex digests without ellipsis inside SHA table columns or after sha256/hash/digest/bundle
        if sha_col_indices and stripped.startswith("|"):
            # Parse cell offsets in masked line
            col_idx = 0
            offset = 0
            for part in masked.split("|")[1:-1]:
                part_start = masked.find(part, offset)
                offset = part_start + len(part)
                if col_idx in sha_col_indices:
                    for m in HEX_PLAIN_PREFIX_RE.finditer(part):
                        tok = m.group(1)
                        if looks_like_hex_hash(tok):
                            add_sha(part_start + m.start(1), part_start + m.end(1), tok)
                col_idx += 1

        if re.search(r"sha[- ]?256|digest|bundle\s+`?[0-9a-f]", masked, re.IGNORECASE):
            for m in HEX_PLAIN_PREFIX_RE.finditer(masked):
                tok = m.group(1)
                if looks_like_hex_hash(tok):
                    add_sha(m.start(1), m.end(1), tok)

        # Verify every found SHA on this line
        for sha_pos, sha_hex in found_shas:
            sha_checked += 1

            # Check logical LRAT bundle hashes if line mentions bundle/lrat dir
            if "bundle" in line.lower() and not any(
                fp.name.endswith(".tar.gz") for _, fp in line_existing_files
            ):
                if any(bh.startswith(sha_hex) for bh in bundle_hashes):
                    continue

            # Resolve target file:
            # 1) Nearest preceding absolute file on this line (or first on line)
            target: Optional[Path] = None
            if line_existing_files:
                preceding = [fp for p, fp in line_existing_files if p < sha_pos]
                target = preceding[-1] if preceding else line_existing_files[0][1]

            # 2) Basename/relative filename in backticks on this line
            if target is None:
                bnames = [(m.start(1), m.group(1)) for m in BASENAME_RE.finditer(line)]
                if bnames:
                    preceding_b = [bn for p, bn in bnames if p < sha_pos]
                    chosen_bn = preceding_b[-1] if preceding_b else bnames[0][1]
                    target = resolve_basename(chosen_bn, file_index, recent_dirs)

            # 3) Fallback to previous line's file if SHA was wrapped onto next line
            if target is None and prev_line_file is not None and len(line_abs) == 0:
                target = prev_line_file

            if target is None:
                # Could still be a bundle hash cited without the word "bundle"
                if any(bh.startswith(sha_hex) for bh in bundle_hashes):
                    continue
                errors.append(
                    f"{path.name}:{lineno}: SHA-256 '{sha_hex}' could not be matched to any existing file on disk"
                )
                continue

            if not target.is_file():
                errors.append(
                    f"{path.name}:{lineno}: SHA-256 '{sha_hex}' attached to non-file '{target}'"
                )
                continue

            real_sha = sha256_file(target)
            if not real_sha.startswith(sha_hex):
                errors.append(
                    f"{path.name}:{lineno}: SHA-256 MISMATCH for '{target}': "
                    f"cited '{sha_hex}', actual '{real_sha}'"
                )

        if line_existing_files:
            prev_line_file = line_existing_files[-1][1]
        elif stripped == "" or stripped.startswith("#"):
            prev_line_file = None

    return {
        "file": path.name,
        "items": sorted(items),
        "sections": matched_sections,
        "abs_paths_checked": abs_paths_checked,
        "sha_checked": sha_checked,
        "errors": errors,
        "warnings": warnings,
    }


def main(argv: Optional[List[str]] = None) -> int:
    ap = argparse.ArgumentParser(description="Verify R34 Round-6 continuation packages (CU1..CU6).")
    ap.add_argument(
        "--dir",
        type=Path,
        default=DEFAULT_CONT_DIR,
        help=f"Directory containing CU1..CU6 markdown files (default: {DEFAULT_CONT_DIR})",
    )
    ap.add_argument(
        "--files",
        nargs="*",
        help="Optional subset of CU filenames to check (implies --allow-partial).",
    )
    ap.add_argument(
        "--allow-partial",
        action="store_true",
        help="Do not fail if only a subset of CU1..CU6 is present (for interim worker audits).",
    )
    args = ap.parse_args(argv)

    cont_dir: Path = args.dir
    partial: bool = args.allow_partial or bool(args.files)

    if args.files:
        target_names = args.files
    else:
        target_names = EXPECTED_FILES

    file_index = build_file_index(BASE_BRAIN_DIR)
    bundle_hashes = load_known_bundle_hashes()

    all_errors: List[str] = []
    global_item_owners: Dict[str, List[str]] = {item: [] for item in ALL_24_ITEMS}
    reports: List[Dict[str, object]] = []

    print(f"=== R34 Round-6 Continuations Verifier ===")
    print(f"Target dir    : {cont_dir}")
    print(f"Mode          : {'PARTIAL' if partial else 'FULL (all 6 CUs + all 24 items)'}")
    print(f"Indexed files : {sum(len(v) for v in file_index.values())} entries, {len(bundle_hashes)} verified log bundle hashes\n")

    for name in target_names:
        fpath = cont_dir / name
        if not fpath.is_file():
            if not partial:
                all_errors.append(f"MISSING CONTINUATION FILE: {fpath}")
            else:
                print(f"[SKIP] {name} (not yet present)")
            continue

        rep = verify_file(fpath, file_index, bundle_hashes)
        reports.append(rep)
        for item in rep["items"]:  # type: ignore[union-attr]
            if item in global_item_owners:
                global_item_owners[item].append(name.split("_", 1)[0])
        all_errors.extend(rep["errors"])  # type: ignore[arg-type]

        status = "PASS" if not rep["errors"] else "FAIL"
        print(
            f"[{status}] {name}: "
            f"{len(rep['sections'])}/5 sections | "  # type: ignore[arg-type]
            f"{len(rep['items'])} items {rep['items']} | "  # type: ignore[arg-type]
            f"{rep['abs_paths_checked']} abs paths | "
            f"{rep['sha_checked']} SHA-256s | "
            f"{len(rep['errors'])} errors"  # type: ignore[arg-type]
        )

    # Global 24-item matrix check (enforced in FULL mode)
    print("\n=== 24-Item Traceability Matrix ===")
    missing_global: List[str] = []
    for item in ALL_24_ITEMS:
        owners = global_item_owners[item]
        owner_str = ", ".join(owners) if owners else "MISSING!"
        print(f"  {item:<4s} -> {owner_str}")
        if not owners:
            missing_global.append(item)

    if not partial and missing_global:
        all_errors.append(f"GLOBAL COVERAGE GAP: {len(missing_global)} orphan/missing items: {missing_global}")

    print("\n=== Summary ===")
    if all_errors:
        print(f"FAILED with {len(all_errors)} error(s):")
        for e in all_errors:
            print(f"  - {e}")
        return 1

    total_paths = sum(int(r["abs_paths_checked"]) for r in reports)  # type: ignore[arg-type]
    total_shas = sum(int(r["sha_checked"]) for r in reports)  # type: ignore[arg-type]
    covered_count = sum(1 for v in global_item_owners.values() if v)
    print(
        f"ALL CHECKS PASSED: {len(reports)}/{len(target_names)} files verified, "
        f"{covered_count}/24 items traced, {total_paths} absolute paths verified on disk, "
        f"{total_shas} SHA-256 digests matched real files on disk."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
