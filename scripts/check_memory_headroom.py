"""Compare every test file's peak memory in recent gates with its cap (lead, 2026-11-26).

    python3 scripts/check_memory_headroom.py [--src DIR] [--runs DIR] [--last N] [--min-frac 0.9]

The companion of scripts/check_budget_headroom.py for memory. The caps are SRC_DIR/scripts/
run_tests.py's own (RSS_MB per file, else its DEFAULT_RSS_MB, --rss-mb's default (6144 MB before it; default SRC_DIR: the
repository this script is in)). The peaks are the gates' per-file logs: the newest N (default 5) run
directories under --runs (default ~/scratch/ci-local/runs) that have per-file times
(run_tests.tsv, or run_tests.parallel.tsv / run_tests.timed.tsv when the gate stopped before merging
them, and kernel_examples.tsv); each file's peak is the **largest** peak_rss_mb seen, a run killed
for memory included. It prints every file at or above --min-frac of its cap, and how many files
that import Risch (`import Risch` in SRC_DIR's Test/ file) peak within 5% of the default cap.
Exit 0: none at or above; 1: some (a report, not a gate step); 2: malformed input.
Self-test: scripts/test_check_memory_headroom.py.
"""

import argparse
import csv
import importlib.util
import os
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LOGS = ("run_tests.tsv", "run_tests.parallel.tsv", "run_tests.timed.tsv", "kernel_examples.tsv")


class BadInput(Exception):
    pass


def caps(src):
    spec = importlib.util.spec_from_file_location("run_tests_caps", Path(src) / "scripts/run_tests.py")
    rt = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(rt)
    return dict(rt.RSS_MB), getattr(rt, "DEFAULT_RSS_MB", 6144)


def run_dirs(runs, last):
    """The newest `last` run directories (by the timestamp in their name) with per-file logs."""
    out = []
    for d in sorted(Path(runs).glob("*-*T*Z"), key=lambda p: p.name.rsplit("-", 1)[-1], reverse=True):
        o = d / "out"
        if any((o / n).is_file() for n in LOGS):
            out.append(o)
        if len(out) == last:
            break
    return out


def peaks(dirs):
    """file -> (largest peak MB, the run it was seen in)."""
    best = {}
    for o in dirs:
        names = [n for n in LOGS if (o / n).is_file()]
        if "run_tests.tsv" in names:  # merged: the phase logs repeat it
            names = [n for n in names if not n.startswith("run_tests.") or n == "run_tests.tsv"]
        for n in names:
            with open(o / n, newline="") as fh:
                rows = list(csv.reader(fh, delimiter="\t"))
            if not rows or rows[0][:1] != ["file"] or "peak_rss_mb" not in rows[0]:
                raise BadInput(f"{o / n}: no header with peak_rss_mb")
            i = rows[0].index("peak_rss_mb")
            for r in rows[1:]:
                if len(r) != len(rows[0]):
                    raise BadInput(f"{o / n}: a row with {len(r)} fields: {r}")
                try:
                    mb = int(float(r[i]))
                except ValueError:
                    raise BadInput(f"{o / n}: peak_rss_mb not a number: {r}")
                if mb > best.get(r[0], (-1, ""))[0]:
                    best[r[0]] = (mb, o.parent.name)
    return best


def imports_risch(src, f):
    p = Path(src) / f
    return p.is_file() and re.search(r"^import Risch\s*$", p.read_text(), re.M) is not None


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--src", default=str(ROOT))
    ap.add_argument("--runs", default=os.path.expanduser("~/scratch/ci-local/runs"))
    ap.add_argument("--last", type=int, default=5)
    ap.add_argument("--min-frac", type=float, default=0.9)
    a = ap.parse_args(argv)
    try:
        cap, dflt = caps(a.src)
        dirs = run_dirs(a.runs, a.last)
        if not dirs:
            raise BadInput(f"no run directories with per-file logs under {a.runs}")
        pk = peaks(dirs)
    except BadInput as e:
        print(f"check_memory_headroom: {e}", file=sys.stderr)
        return 2
    print(f"runs read ({len(dirs)}): " + ", ".join(d.parent.name for d in dirs))
    rows = sorted(((mb / cap.get(f, dflt), f, mb, cap.get(f, dflt), run)
                   for f, (mb, run) in pk.items()), reverse=True)
    hot = [r for r in rows if r[0] >= a.min_frac]
    print(f"\nAt or above {a.min_frac:.0%} of the cap: {len(hot)}")
    for frac, f, mb, c, run in hot:
        src = "RSS_MB" if f in cap else "default"
        print(f"- `{f}`: peak {mb} MB of {c} MB ({src}), {frac:.1%} (run {run})")
    near = [r for r in rows if r[1] not in cap and r[2] >= 0.95 * dflt
            and imports_risch(a.src, r[1])]
    print(f"\nFiles importing Risch within 5% of the {dflt} MB default "
          f"(peak >= {0.95 * dflt:.0f} MB): {len(near)}")
    for frac, f, mb, c, run in near:
        print(f"- `{f}`: {mb} MB ({frac:.1%})")
    return 1 if hot else 0


if __name__ == "__main__":
    sys.exit(main())
