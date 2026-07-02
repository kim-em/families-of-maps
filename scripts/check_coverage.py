#!/usr/bin/env python3
"""Check that every original Lean file appears, in order, inside the ```lean
blocks of its designated literate module.

Normalization: trailing whitespace stripped, blank lines dropped, `import` lines
dropped, and the original's module docstring (/-! ... -/ at the top level) dropped.
Everything else must appear verbatim, in order (as a subsequence of the module's
concatenated block lines, so prose may be interleaved between code chunks).
"""

import argparse
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

# literate module -> list of original files whose code it carries (in order)
MAPPING: dict[str, list[str]] = {
    "FamiliesOfMaps/Statement.lean": ["original/ChallengeDeps.lean"],
    "FamiliesOfMaps/Reduction.lean": ["original/Submission/Reduction.lean"],
    "FamiliesOfMaps/MainTheorems.lean": ["original/Submission.lean"],
    "FamiliesOfMaps/HandleFamilies.lean": [
        "original/Submission/Handles.lean",
        "original/Submission/HandleFamily.lean",
    ],
    "FamiliesOfMaps/Realization.lean": [
        "original/Submission/Realization.lean",
        "original/Submission/HandleConstruction.lean",
    ],
    "FamiliesOfMaps/Quantile.lean": ["original/Submission/Quantile.lean"],
    "FamiliesOfMaps/QuantileLabelling.lean": ["original/Submission/QuantileLabelling.lean"],
    "FamiliesOfMaps/LipschitzPOU.lean": ["original/Submission/LipschitzPOU.lean"],
    "FamiliesOfMaps/BiLipSlice.lean": ["original/Submission/BiLipSlice.lean"],
    "FamiliesOfMaps/BiLipReparam.lean": ["original/Submission/BiLipReparam.lean"],
    "FamiliesOfMaps/Triangulation.lean": ["original/Submission/Triangulation.lean"],
    "FamiliesOfMaps/Cones.lean": ["original/Submission/Cone.lean"],
    "FamiliesOfMaps/Regular.lean": ["original/Submission/Regular.lean"],
    "FamiliesOfMaps/Barycentric.lean": ["original/Submission/Barycentric.lean"],
    "FamiliesOfMaps/Mesh.lean": ["original/Submission/Fine.lean"],
    "FamiliesOfMaps/Auxiliary.lean": [
        "original/Submission/Facets.lean",
        "original/Submission/Union.lean",
        "original/Submission/Collapse.lean",
        "original/Submission/Fineness.lean",
        "original/Submission/Helpers.lean",
    ],
}

# Original files intentionally NOT rendered on the site (benchmark plumbing).
EXCLUDED = {
    "original/Challenge.lean",
    "original/Solution.lean",
    "original/WorkspaceTest.lean",
}


def normalize_original(path: Path) -> list[str]:
    text = path.read_text()
    # Drop the top-level module docstring(s) /-! ... -/ (non-greedy, may be several).
    text = re.sub(r"/-!.*?-/\n?", "", text, flags=re.DOTALL)
    lines = []
    for line in text.splitlines():
        line = line.rstrip()
        if not line:
            continue
        if re.match(r"^import\s", line):
            continue
        lines.append(line)
    return lines


def extract_blocks(path: Path) -> list[str]:
    lines = []
    in_block = False
    for line in path.read_text().splitlines():
        if not in_block and re.match(r"^```lean\s*$", line):
            in_block = True
            continue
        if in_block and re.match(r"^```\s*$", line):
            in_block = False
            continue
        if in_block:
            line = line.rstrip()
            if not line:
                continue
            if re.match(r"^import\s", line):
                continue
            lines.append(line)
    return lines


def check_module(module: str, originals: list[str]) -> list[str]:
    errors = []
    block_lines = extract_blocks(ROOT / module)
    j = 0
    for orig in originals:
        want = normalize_original(ROOT / orig)
        start_j = j
        matched = 0
        for line in want:
            while j < len(block_lines) and block_lines[j] != line:
                j += 1
            if j == len(block_lines):
                errors.append(
                    f"{module}: {orig}: matched {matched}/{len(want)} lines; "
                    f"first missing line ({orig} line content):\n    {line!r}\n"
                    f"  (search began at block line {start_j} of {len(block_lines)})"
                )
                break
            matched += 1
            j += 1
    return errors


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--only", help="check a single literate module (path)")
    args = parser.parse_args()

    mapping = MAPPING
    if args.only:
        key = args.only if args.only in MAPPING else f"FamiliesOfMaps/{args.only}.lean"
        if key not in MAPPING:
            print(f"unknown module {args.only}", file=sys.stderr)
            return 2
        mapping = {key: MAPPING[key]}
    else:
        # Completeness: MAPPING must cover exactly the site-scope files.
        all_orig = {
            str(p.relative_to(ROOT))
            for p in (ROOT / "original").rglob("*.lean")
        }
        mapped = {o for objs in MAPPING.values() for o in objs}
        missing = all_orig - mapped - EXCLUDED
        extra = mapped - all_orig
        if missing:
            print(f"FAIL: original files not mapped to any page: {sorted(missing)}")
            return 1
        if extra:
            print(f"FAIL: mapped files that do not exist: {sorted(extra)}")
            return 1

    errors = []
    for module, originals in mapping.items():
        errors.extend(check_module(module, originals))

    if errors:
        print("COVERAGE FAILURES:")
        for e in errors:
            print(" -", e)
        return 1
    n = sum(len(v) for v in mapping.values())
    print(f"OK: {n} original file(s) fully covered across {len(mapping)} literate module(s).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
