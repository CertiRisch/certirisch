"""The gate record's near-limit line (the lead, 2026-12-21): every timed item at or above WARN_FRAC (80%) of its
time limit, so a split can be planned before the limit is reached. A warning only: it never changes the result.

Usage: python3 scripts/ci_local/near_limit.py OUT_DIR SRC_DIR HOST_SECS

Reads the run's own outputs in OUT_DIR and the limits of the checked-out commit SRC_DIR (one source for the gate
and this line):
  - selftests.tsv (the trust-base self-tests; script, status, rc, secs): limit scripts/run_selftests.py's
    limit_for(script, DEFAULT_LIMIT);
  - host_selftests.tsv (n, name, status, rc, secs): limit HOST_SECS (scripts/ci_local.sh passes its own);
  - steps.tsv (n, name, status, rc, secs, ...): the routecheck and m3timeguard rows, limits ROUTECHECK_SECS and
    M3TIME_SECS of scripts/ci_local/run_steps.py;
  - run_tests.tsv and kernel_examples.tsv (or the phase logs), as scripts/ci_local/headroom.py reads them, limits
    scripts/run_tests.py's.
Skipped rows (status starting `skipped`, or 0 s) are not timed. A missing file contributes nothing.

Prints one line for the record's header list:
  - Near limit (>= 80% of its time limit): none
  - Near limit (>= 80% of its time limit): 2: test_x.py 742 s of 900 s (82%); Host self-test: scripts/t.sh 480 s of 600 s (80%)
and the marker `<!-- near-limit: N -->` on a second line. Exit 0 always (2 on a usage error).
Self-test: scripts/ci_local/test_near_limit.py.
"""

import csv
import importlib.util
import re
import sys
from pathlib import Path

WARN_FRAC = 0.80
HERE = Path(__file__).resolve().parent


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def _tsv(path):
    p = Path(path)
    if not p.is_file():
        return []
    return list(csv.reader(open(p), delimiter="\t"))[1:]


def _const(path, name):
    m = re.search(rf"^{name} = (\d+)", Path(path).read_text(), re.M)
    return int(m.group(1)) if m else None


def items(out, src, host_secs):
    """[(label, secs, limit)] for every timed item of the run."""
    out, src = Path(out), Path(src)
    res = []
    rs = _load("run_selftests_limits", src / "scripts/run_selftests.py")
    for r in _tsv(out / "selftests.tsv"):
        if len(r) >= 4 and not r[1].startswith("skipped") and r[3]:
            res.append((r[0], float(r[3]), rs.limit_for(r[0], rs.DEFAULT_LIMIT)))
    for r in _tsv(out / "host_selftests.tsv"):
        if len(r) >= 5 and not r[2].startswith("skipped") and r[4]:
            res.append((r[1], float(r[4]), float(host_secs)))
    steps = src / "scripts/ci_local/run_steps.py"
    lims = {"routecheck": _const(steps, "ROUTECHECK_SECS"), "m3timeguard": _const(steps, "M3TIME_SECS")}
    for r in _tsv(out / "steps.tsv"):
        if len(r) >= 5 and not r[2].startswith("skipped") and r[4]:
            for key, lim in lims.items():
                if r[1].startswith(key) and lim:
                    res.append((key, float(r[4]), float(lim)))
    hr = _load("headroom_rows", HERE / "headroom.py")
    state, paths = hr.tsvs(out)
    if paths:
        limit = hr.limits(src)
        for path in paths:
            for r in csv.DictReader(open(path), delimiter="\t"):
                lim = limit(r["file"])
                if lim:
                    res.append((r["file"], float(r["secs"]), float(lim)))
    return [x for x in res if x[1] > 0]


def near(out, src, host_secs):
    hits = [(lab, s, lim) for lab, s, lim in items(out, src, host_secs) if s >= WARN_FRAC * lim]
    hits.sort(key=lambda x: -x[1] / x[2])
    return hits


def main(argv):
    if len(argv) != 3:
        print(__doc__.split("\n\n")[1], file=sys.stderr)
        return 2
    hits = near(*argv)
    head = f"- Near limit (>= {WARN_FRAC:.0%} of its time limit): "
    if not hits:
        print(head + "none")
    else:
        print(head + f"{len(hits)}: " + "; ".join(
            f"{lab} {s:.0f} s of {lim:.0f} s ({s / lim:.0%})" for lab, s, lim in hits))
    print(f"<!-- near-limit: {len(hits)} -->")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
