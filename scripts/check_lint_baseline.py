"""Check that Risch.Lint.DroppedHyp's baseline only shrinks (the lead, 2026-12-19).

Run: python3 scripts/check_lint_baseline.py [--base REV] [--root DIR]

The baseline, Risch/Lint/DroppedHypBaseline.lean, lists (theorem, hypotheses it may drop): the
linter's flags present when it landed, not reported. Against the baseline at REV (default: the
merge-base of HEAD and origin/main; pre-flight runs this, and gate_merge.sh runs pre-flight on the
exact merge, whose merge-base is main), the working tree's copy must add no theorem and no
hypothesis. Removing entries (fixed theorems) is the only allowed change.

Fails (exit 1) on: a new (theorem, hypothesis) pair; a line that looks like an entry but does not
parse; a missing baseline in the working tree; a baseline missing at REV while the linter exists
there (deleting the file must not reset it). Passes when REV has neither (the linter's landing).
Exit 2 on a setup error (REV unknown). Self-test with negative controls:
scripts/test_check_lint_baseline.py.
"""

import argparse
import re
import subprocess
import sys
from pathlib import Path

BASELINE = "Risch/Lint/DroppedHypBaseline.lean"
LINTER = "Risch/Lint/DroppedHyp.lean"
ENTRY = re.compile(r"^\s*\(`(\S+?),\s*\[(.*?)\]\),?\s*$")
NAME = re.compile(r"`(\S+?)(?=[,\]\s]|$)")


def parse(text, where):
    """The (theorem, hypothesis) pairs of a baseline text; errors for lines that look like entries."""
    pairs, errors = set(), []
    for i, line in enumerate(text.splitlines(), 1):
        if not line.lstrip().startswith("(`"):
            continue
        m = ENTRY.match(line)
        if not m:
            errors.append(f"{where}:{i}: an entry that does not parse: {line.strip()}")
            continue
        hyps = NAME.findall(m.group(2))
        if not hyps:
            errors.append(f"{where}:{i}: an entry with no hypotheses: {line.strip()}")
        for h in hyps:
            pairs.add((m.group(1), h))
    return pairs, errors


def git(root, *args):
    return subprocess.run(["git", "-C", str(root), *args], capture_output=True, text=True)


def main(argv):
    ap = argparse.ArgumentParser()
    ap.add_argument("--base")
    ap.add_argument("--root", default=str(Path(__file__).resolve().parent.parent))
    a = ap.parse_args(argv[1:])
    root = Path(a.root)
    base = a.base
    if base is None:
        r = git(root, "merge-base", "HEAD", "origin/main")
        if r.returncode != 0:
            print("check_lint_baseline: cannot determine the merge-base with origin/main", file=sys.stderr)
            return 2
        base = r.stdout.strip()
    if git(root, "rev-parse", "--verify", "-q", base + "^{commit}").returncode != 0:
        print(f"check_lint_baseline: unknown revision {base}", file=sys.stderr)
        return 2
    path = root / BASELINE
    if not path.is_file():
        print(f"error: {BASELINE} is missing", file=sys.stderr)
        return 1
    head, errors = parse(path.read_text(encoding="utf-8"), BASELINE)
    old = git(root, "show", f"{base}:{BASELINE}")
    if old.returncode != 0:
        if git(root, "cat-file", "-e", f"{base}:{LINTER}").returncode == 0:
            errors.append(f"{BASELINE} is missing at {base[:12]} while {LINTER} exists there")
            basepairs = set()
        else:
            basepairs = None  # the linter's landing: the baseline is introduced
    else:
        basepairs, e2 = parse(old.stdout, f"{base[:12]}:{BASELINE}")
        errors += e2
    if basepairs is not None:
        for t, h in sorted(head - basepairs):
            errors.append(f"{BASELINE}: new entry ({t}, {h}) not in the baseline at {base[:12]}: "
                          "the baseline can only shrink; fix the theorem (include/omit) instead")
    for e in errors:
        print(f"error: {e}", file=sys.stderr)
    if errors:
        return 1
    if basepairs is None:
        print(f"lint baseline introduced: {len(head)} (theorem, hypothesis) pairs "
              f"({len({t for t, _ in head})} theorems)")
    else:
        print(f"lint baseline only shrinks: {len(head)} pairs, {len(basepairs)} at {base[:12]}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
