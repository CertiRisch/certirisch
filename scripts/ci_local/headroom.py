"""The gate record's test-headroom table (ADR 0057 amendment D, D-7; signed off by the lead,
2026-11-24: T1's watch list is data-driven, with the local gate writing per-file times into the record).

Usage: python3 scripts/ci_local/headroom.py OUT_DIR SRC_DIR [LEAN_DECISION]

Reads OUT_DIR/run_tests.tsv and OUT_DIR/kernel_examples.tsv (the run's per-file times) and the
limits of SRC_DIR/scripts/run_tests.py (the checked-out commit's own TIMED, BUDGET, DEFAULT_SECS,
imported, so the table and the gate use one source). Prints a Markdown section: every file over
FRAC_RECORD (50%) of its limit, and every file that did not pass, with time, limit and ratio. A file
whose limit is None (no limit) has no ratio and is listed only if it did not pass.

The section always has the marker line `<!-- headroom: ... -->`, which scripts/t1_watch.py reads:
`ok` when both files were read, `skipped` when the Lean lanes did not run (LEAN_DECISION `skip`),
`missing` when a file is absent although they ran. Exit 0 in every case: the record says what it
had; the reader treats `missing` as an error.
"""

import csv
import importlib.util
import sys
from pathlib import Path

FRAC_RECORD = 0.5
FILES = ("run_tests.tsv", "kernel_examples.tsv")
# a gate that stops early leaves the phase logs unmerged (scripts/ci_local/run_steps.py merges them
# into run_tests.tsv only when both phases ran): review M-3, the timeout of K0-2b's first gate is
# in run_tests.parallel.tsv only
PHASES = ("run_tests.parallel.tsv", "run_tests.timed.tsv")


def tsvs(out):
    """(state, paths): `ok` with run_tests.tsv and kernel_examples.tsv; `partial` with whatever
    per-file logs exist (the phase logs when run_tests.tsv is absent); `missing` with none."""
    out = Path(out)
    tests = [out / FILES[0]] if (out / FILES[0]).is_file() else [out / n for n in PHASES if (out / n).is_file()]
    kern = [out / FILES[1]] if (out / FILES[1]).is_file() else []
    if (out / FILES[0]).is_file() and kern:
        return "ok", tests + kern
    if tests or kern:
        return "partial", tests + kern
    return "missing", []


def limits(src):
    spec = importlib.util.spec_from_file_location("run_tests_limits", Path(src) / "scripts/run_tests.py")
    rt = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(rt)

    def limit(f):
        for table in (rt.TIMED, rt.BUDGET):
            if f in table:
                return table[f]
        return rt.DEFAULT_SECS
    return limit


def rows(out, limit, paths=None):
    res = []
    for path in (paths if paths is not None else [Path(out) / n for n in FILES]):
        for r in csv.DictReader(open(path), delimiter="\t"):
            lim = limit(r["file"])
            secs = float(r["secs"])
            ratio = None if lim is None else secs / lim
            if r["status"] != "ok" or (ratio is not None and ratio > FRAC_RECORD):
                res.append((r["file"], secs, lim, ratio, r["status"]))
    res.sort(key=lambda x: (x[4] == "ok", -(x[3] if x[3] is not None else 0)))
    return res


def main(argv):
    out, src = argv[0], argv[1]
    decision = argv[2] if len(argv) > 2 else "run"
    print()
    print("### Test headroom (files over 50% of their run_tests.py limit, and files that did not pass)")
    print()
    if decision == "skip":
        print("<!-- headroom: skipped -->")
        print("Lean lanes skipped (no relevant change): no per-file times in this run.")
        return 0
    state, paths = tsvs(out)
    if state == "missing":
        print("<!-- headroom: missing -->")
        print("Per-file times missing: no run_tests.tsv, phase log or kernel_examples.tsv (the lanes ran).")
        return 0
    rs = rows(out, limits(src), paths)
    print(f"<!-- headroom: {state} -->")
    if state == "partial":
        print(f"Partial: read {', '.join(p.name for p in paths)} (the gate stopped before merging them).")
        print()
    print("| File | Status | Time (s) | Limit (s) | Ratio |")
    print("|---|---|---|---|---|")
    for f, secs, lim, ratio, st in rs:
        print(f"| `{f}` | {st} | {secs:.1f} | {'none' if lim is None else f'{lim:g}'} | "
              f"{'' if ratio is None else f'{ratio:.3f}'} |")
    if not rs:
        print("| (none) | | | | |")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
