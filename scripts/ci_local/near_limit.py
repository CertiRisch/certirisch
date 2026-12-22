"""The gate record's near-limit line (the lead, 2026-12-21): every timed item at or above WARN_FRAC (80%) of its
time limit, so a split can be planned before the limit is reached. A warning only: it never changes the result.

Usage: python3 scripts/ci_local/near_limit.py OUT_DIR SRC_DIR HOST_SECS [LEAN_DECISION]

Reads the run's own outputs in OUT_DIR and the limits of the checked-out commit SRC_DIR (one source for the gate
and this line):
  - selftests.tsv (the trust-base self-tests; script, status, rc, secs): limit scripts/run_selftests.py's
    limit_for(script, DEFAULT_LIMIT);
  - host_selftests.tsv (n, name, status, rc, secs): limit HOST_SECS (scripts/ci_local.sh passes its own);
  - steps.tsv (n, name, status, rc, secs, ...): the routecheck and m3timeguard rows, limits ROUTECHECK_SECS and
    M3TIME_SECS of scripts/ci_local/run_steps.py;
  - run_tests.tsv and kernel_examples.tsv (or the phase logs), as scripts/ci_local/headroom.py reads them, limits
    scripts/run_tests.py's.
Rows the run skipped on purpose (status starting `skipped`, or 0 s) are not timed, and neither are the test
files when the Lean lanes were skipped (LEAN_DECISION `skip`, as ci_local.sh decides). Nothing else is skipped
silently (the lead, 2026-12-21): a missing results file, a limit constant that cannot be found, and a timed test
file with no limit (unless NO_LIMIT lists it, with its reason) are listed as not checked.

Prints one line for the record's header list, with the number of timed items checked:
  - Near limit (>= 80% of its time limit): none (of 143 timed items)
  - Near limit (>= 80% of its time limit): 2 (of 143 timed items): test_x.py 742 s of 900 s (82%); Host self-test: scripts/t.sh 480 s of 600 s (80%)
  - Near limit (>= 80% of its time limit): none (of 141 timed items); not checked: routecheck (no limit found)
and the marker `<!-- near-limit: N; timed: T; not-checked: M -->` on a second line. Exit 0 always (2 on a usage
error).
Self-test: scripts/ci_local/test_near_limit.py.
"""

import csv
import importlib.util
import re
import sys
from pathlib import Path

WARN_FRAC = 0.80
# Test files with no run_tests.py limit on purpose, with the reason (the lead, 2026-12-21). They are not listed as
# not checked; any other file without a limit is. scripts/ci_local/test_near_limit.py fails if a file here gains
# a limit or no longer exists, so the list cannot go stale.
NO_LIMIT = {
    "Test/ArrayTiming.lean": "its time bound is enforced by scripts/array_timing.py (the array timing step), "
                             "not by a run_tests.py limit",
}
HERE = Path(__file__).resolve().parent


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def _tsv(path):
    """The rows of a TSV results file (header dropped), or None when the file is missing."""
    p = Path(path)
    if not p.is_file():
        return None
    return list(csv.reader(open(p), delimiter="\t"))[1:]


def _const(path, name):
    p = Path(path)
    m = re.search(rf"^{name} = (\d+)", p.read_text(), re.M) if p.is_file() else None
    return int(m.group(1)) if m else None


def items(out, src, host_secs, lean_decision="run"):
    """([(label, secs, limit)] for every timed item of the run, [(what, why)] for what could not be checked).

    Not silent (the lead, 2026-12-21): a missing results file, a limit constant that cannot be found, and a timed
    test file with no limit are reported as not checked. Items the run skipped on purpose are neither: rows whose
    status starts with `skipped` (or 0 s), and the test-file results when the Lean lanes were skipped
    (LEAN_DECISION `skip`)."""
    out, src = Path(out), Path(src)
    res, unchecked = [], []
    rs = _load("run_selftests_limits", src / "scripts/run_selftests.py")
    default = getattr(rs, "DEFAULT_LIMIT", None)
    rows = _tsv(out / "selftests.tsv")
    if rows is None:
        unchecked.append(("selftests.tsv", "missing"))
    elif default is None:
        unchecked.append(("trust-base self-tests", "no DEFAULT_LIMIT in scripts/run_selftests.py"))
    else:
        for r in rows:
            if len(r) >= 4 and not r[1].startswith("skipped") and r[3]:
                res.append((r[0], float(r[3]), rs.limit_for(r[0], default)))
    rows = _tsv(out / "host_selftests.tsv")
    if rows is None:
        unchecked.append(("host_selftests.tsv", "missing"))
    else:
        for r in rows:
            if len(r) >= 5 and not r[2].startswith("skipped") and r[4]:
                res.append((r[1], float(r[4]), float(host_secs)))
    steps = src / "scripts/ci_local/run_steps.py"
    lims = {"routecheck": _const(steps, "ROUTECHECK_SECS"), "m3timeguard": _const(steps, "M3TIME_SECS")}
    for key, lim in lims.items():
        if lim is None:
            unchecked.append((key, "no limit found"))
    rows = _tsv(out / "steps.tsv")
    if rows is None:
        unchecked.append(("steps.tsv", "missing"))
    else:
        for r in rows:
            if len(r) >= 5 and not r[2].startswith("skipped") and r[4]:
                for key, lim in lims.items():
                    if r[1].startswith(key) and lim:
                        res.append((key, float(r[4]), float(lim)))
    if lean_decision != "skip":
        hr = _load("headroom_rows", HERE / "headroom.py")
        state, paths = hr.tsvs(out)
        if state != "ok":
            unchecked.append(("test files", "results missing" if state == "missing" else
                              "partial results: " + ", ".join(p.name for p in paths)))
        if paths:
            limit = hr.limits(src)
            for path in paths:
                for r in csv.DictReader(open(path), delimiter="\t"):
                    lim = limit(r["file"])
                    if lim:
                        res.append((r["file"], float(r["secs"]), float(lim)))
                    elif float(r["secs"]) > 0 and r["file"] not in NO_LIMIT:
                        unchecked.append((r["file"], "no limit"))
    return [x for x in res if x[1] > 0], unchecked


def near(out, src, host_secs, lean_decision="run"):
    timed, unchecked = items(out, src, host_secs, lean_decision)
    hits = [(lab, s, lim) for lab, s, lim in timed if s >= WARN_FRAC * lim]
    hits.sort(key=lambda x: -x[1] / x[2])
    return hits, len(timed), unchecked


def main(argv):
    if len(argv) not in (3, 4):
        print(__doc__.split("\n\n")[1], file=sys.stderr)
        return 2
    hits, n, unchecked = near(*argv)
    line = f"- Near limit (>= {WARN_FRAC:.0%} of its time limit): "
    if not hits:
        line += f"none (of {n} timed items)"
    else:
        line += f"{len(hits)} (of {n} timed items): " + "; ".join(
            f"{lab} {s:.0f} s of {lim:.0f} s ({s / lim:.0%})" for lab, s, lim in hits)
    if unchecked:
        line += "; not checked: " + ", ".join(f"{what} ({why})" for what, why in unchecked)
    print(line)
    print(f"<!-- near-limit: {len(hits)}; timed: {n}; not-checked: {len(unchecked)} -->")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
