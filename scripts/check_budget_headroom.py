"""Compare every run_tests.py limit with the file's solo time from T1 data (lead, 2026-11-26).

    python3 scripts/check_budget_headroom.py [--src DIR] [--min-ratio 3.5] TSV...

The limits are SRC_DIR/scripts/run_tests.py's own (TIMED, BUDGET, DEFAULT_SECS; default the
repository this script is in), imported as scripts/ci_local/headroom.py does. The solo times are
T1's per-file timings, alone under the gate lock: scripts/t1_interleave.sh's TSV (file, main_secs,
main_peak_kb, main_rc, branch_secs, branch_peak_kb, branch_rc; the `main` side is read) or the older
one (file, secs, peak_kb, rc). Only rows with rc 0 count. Across the given files each test file's
solo time is the **largest** seen (the conservative choice: a limit must cover the slowest solo run).

For every file with a solo time it prints the limit, where it comes from, and limit / solo. Every
file under --min-ratio (default 3.5) is listed with a proposed limit:
- a BUDGET or default-limit file (the parallel phase): about 4x solo, rounded up to 30 s (the
  SIZING RULE in run_tests.py, lead 2026-11-20);
- a TIMED file (run one at a time, after the parallel phase): flagged, not sized: the 4x rule is for
  the parallel phase, and a timed file's limit is a decision of its own (e.g. a documented bound).
Files with a limit but no solo time are listed as unknown. Exit 0: none under; 1: some under (a
report, not a gate step); 2: a malformed input. Self-test: scripts/test_check_budget_headroom.py.
"""

import argparse
import importlib.util
import math
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def limits(src):
    spec = importlib.util.spec_from_file_location("run_tests_limits_b", Path(src) / "scripts/run_tests.py")
    rt = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(rt)
    return rt.TIMED, rt.BUDGET, rt.DEFAULT_SECS


class BadInput(Exception):
    pass


def read_solo(paths):
    """{file: (max solo secs, the TSV it came from)} over the given T1 TSVs (rc 0 rows only)."""
    solo = {}
    for p in paths:
        lines = Path(p).read_text().splitlines()
        if not lines:
            raise BadInput(f"{p}: empty")
        head = lines[0].split("\t")
        if head[:4] == ["file", "main_secs", "main_peak_kb", "main_rc"] and len(head) == 7:
            si, ri, n = 1, 3, 7
        elif head == ["file", "secs", "peak_kb", "rc"]:
            si, ri, n = 1, 3, 4
        else:
            raise BadInput(f"{p}: unknown header {head}")
        for i, line in enumerate(lines[1:], 2):
            if line == "done" or not line.strip():
                continue
            f = line.split("\t")
            if len(f) != n or not f[0].endswith(".lean"):
                raise BadInput(f"{p}:{i}: malformed row {line!r}")
            if f[ri] != "0":
                continue
            try:
                s = float(f[si])
            except ValueError:
                raise BadInput(f"{p}:{i}: seconds {f[si]!r} not a number")
            if not s > 0:
                raise BadInput(f"{p}:{i}: seconds {s} not positive")
            if s > solo.get(f[0], (0, None))[0]:
                solo[f[0]] = (s, p)
    return solo


def main(argv):
    ap = argparse.ArgumentParser()
    ap.add_argument("tsv", nargs="+")
    ap.add_argument("--src", default=str(ROOT))
    ap.add_argument("--min-ratio", type=float, default=3.5)
    a = ap.parse_args(argv)
    timed, budget, default = limits(a.src)
    try:
        solo = read_solo(a.tsv)
    except (BadInput, OSError) as e:
        print(f"check_budget_headroom: {e}")
        return 2
    under, rows = [], []
    for f in sorted(solo):
        s, src = solo[f]
        if f in timed:
            lim, kind = timed[f], "TIMED"
        elif f in budget:
            lim, kind = budget[f], "BUDGET"
        else:
            lim, kind = default, "default"
        if lim is None:
            rows.append(f"| `{f}` | {s:.1f} | none ({kind}) | – |")
            continue
        r = lim / s
        rows.append(f"| `{f}` | {s:.1f} | {lim} ({kind}) | {r:.2f} |")
        if r < a.min_ratio:
            under.append((f, s, lim, kind, r))
    print(f"Solo times: the largest rc-0 time per file across {len(a.tsv)} T1 file(s); limits from "
          f"{Path(a.src) / 'scripts/run_tests.py'}.\n")
    print("| file | solo (s) | limit (s) | limit / solo |\n|---|---|---|---|")
    print("\n".join(rows))
    print(f"\nUnder {a.min_ratio}x solo: {len(under)}")
    for f, s, lim, kind, r in under:
        if kind == "TIMED":
            print(f"- `{f}`: {lim} s TIMED, {r:.2f}x solo {s:.1f} s: timed phase (one at a time); "
                  "the 4x rule is for the parallel phase: for the lead (not sized)")
        else:
            prop = int(math.ceil(4 * s / 30) * 30)
            print(f"- `{f}`: {lim} s ({kind}), {r:.2f}x solo {s:.1f} s: proposed BUDGET {prop} s "
                  "(about 4x solo, the SIZING RULE)")
    known = set(timed) | set(budget)
    unknown = sorted(f for f in known if f not in solo)
    print(f"\nWith a limit but no solo time (unknown): {len(unknown)}")
    for f in unknown:
        print(f"- `{f}`")
    return 1 if under else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
