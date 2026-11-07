"""Run every Test/*.lean and Test/Kernel/*.lean with `lake env lean`, in two phases.

1. Correctness files, in parallel (`--jobs`, default 10). Each job runs under
   scripts/proclimit.py with a per-job resident-memory cap (`--rss-mb`) and a
   system guard: a job is killed when the system's used memory comes within
   `--sys-reserve-mb` of MemTotal (the machine is shared).
2. Timing-sensitive files (TIMED below), afterwards, one at a time, so their
   times are not distorted by the parallel phase.

A file fails ("FAIL f") when lean exits non-zero or proclimit kills it (the
status is printed), and errs ("ERR f") when its output contains "error",
as in the sequential loop this replaces. Prints `tests fail=0|1` and exits 1
on any failure. Per-file times and peak RSS go to `--log` (TSV).

Run: python3 scripts/run_tests.py [--jobs N] [--rss-mb M] [--only FILE...] [--timed FILE=SECS...]
"""

import argparse
import concurrent.futures as cf
import os
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(HERE))
import proclimit  # noqa: E402

# file -> time limit in seconds (None: no limit). Run sequentially after the rest.
TIMED = {
    "Test/ArrayTiming.lean": None,             # bound enforced by scripts/array_timing.py
    "Test/CorpusCertificates.lean": 300,       # task-11 budget: 5 min per certificate file
    "Test/ManyLogsCertificates.lean": 300,     # same
    "Test/P10cAccept.lean": None,              # lead's 5-minute bound (documented in the file)
    "Test/HermiteGcdU.lean": 120,              # v0.5 review M-1: ~5 s with gcdU, > 300 s scaled
    "Test/FastResultant.lean": 120,            # P10c status 13: ~30 s; Euclidean ~40 min on case 21
    "Test/LogPartFast.lean": 400,             # P11.13 item 4: ~105 s; dynGcd alone > 30 min on case 21
    "Test/RunU.lean": 240,                    # P11a: the run end to end on exp towers (~50 s)
    "Test/RunULog.lean": 240,                 # P11a (1): ~51 s, the log-below-exp runs
    "Test/UnknownIffExample.lean": 600,      # P11-iff: the run on ∫ e^{b₀} (~250 s interpreted)
    "Test/LocalIffPositive.lean": 1800,      # P11a review M-1/L-2: two runs on ∫ e^{bM} (~16 min)
    "Test/P11bCheckpoint.lean": 600,         # P11b checkpoint: log over exp end to end (~145 s, 4.5 GB)
    "Test/P11bMixed.lean": 900,              # P11b: the run on mixed towers, incl. ∫ xˣ (~375 s; P14 M2)
    "Test/B1PathTest.lean": 1800,            # ADR 0007 P2: the path test, risch/rischB/rischW on T4b (~13 min)
    "Test/Kernel/ExitExamples.lean": 600,    # Phase 3 exit: risch in the kernel (~85 s, 13 GB peak)
}

# Per-file resident-memory caps (MB) overriding --rss-mb, for timed files only.
# Test/Kernel/ is not in CI's `Test/*.lean` loop: the private runner has too little memory for
# whole-algorithm kernel evaluation (ADR 0005 "Phase 3 exit"); the local suite runs it.
RSS_MB = {
    "Test/Kernel/ExitExamples.lean": 20000,
}
NO_LIMIT = 10 ** 9


def run_one(f, secs, rss_mb, sys_mb):
    st, wall, peak, rc, out, err = proclimit.run_limited(
        ["lake", "env", "lean", f], secs or NO_LIMIT, rss_mb, cwd=str(ROOT), sys_mb=sys_mb)
    msgs = []
    if st != "ok" or rc != 0:
        msgs.append(f"FAIL {f}" + (f" ({st})" if st != "ok" else ""))
    if "error" in out + err:
        msgs.append(f"ERR {f}")
    return f, st, wall, peak, rc, msgs


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--jobs", type=int, default=10)
    ap.add_argument("--rss-mb", type=int, default=6144)
    ap.add_argument("--sys-reserve-mb", type=int, default=proclimit.SYS_RESERVE_MB)
    ap.add_argument("--log", default=os.path.expanduser("~/scratch/run_tests.tsv"))
    ap.add_argument("--only", nargs="+", help="run only these files (for controls)")
    ap.add_argument("--timed", nargs="+", default=[], metavar="FILE=SECS",
                    help="treat FILE as timing-sensitive with this limit (for controls)")
    a = ap.parse_args()
    for spec in a.timed:
        f, secs = spec.rsplit("=", 1)
        TIMED[f] = float(secs)

    os.chdir(ROOT)
    files = a.only or sorted(str(p.relative_to(ROOT)) for p in
                             [*(ROOT / "Test").glob("*.lean"), *(ROOT / "Test" / "Kernel").glob("*.lean")])
    if not files:
        print("error: no Test/*.lean files found", file=sys.stderr)
        sys.exit(1)
    sys_mb = proclimit.default_sys_mb(a.sys_reserve_mb)
    par = [f for f in files if f not in TIMED]
    seq = [f for f in files if f in TIMED]
    results = []

    t0 = time.monotonic()
    with cf.ThreadPoolExecutor(max_workers=a.jobs) as ex:
        futs = [ex.submit(run_one, f, None, a.rss_mb, sys_mb) for f in par]
        for fu in cf.as_completed(futs):
            results.append(fu.result())
    t_par = time.monotonic() - t0

    load = os.getloadavg()[0]
    t1 = time.monotonic()
    for f in seq:
        results.append(run_one(f, TIMED[f], RSS_MB.get(f, a.rss_mb), sys_mb))
    t_seq = time.monotonic() - t1

    fail = 0
    for f, st, wall, peak, rc, msgs in sorted(results):
        for m in msgs:
            print(m)
            fail = 1
    Path(a.log).parent.mkdir(parents=True, exist_ok=True)
    with open(a.log, "w") as fh:
        fh.write("file\tphase\tstatus\trc\tsecs\tpeak_rss_mb\n")
        for f, st, wall, peak, rc, _ in sorted(results, key=lambda r: -r[2]):
            fh.write(f"{f}\t{'timed' if f in TIMED else 'parallel'}\t{st}\t{rc}\t{wall:.1f}\t{peak}\n")
    peak_max = max((r[3] for r in results), default=0)
    print(f"parallel: {len(par)} files, {a.jobs} jobs, {t_par:.0f} s; "
          f"timed: {len(seq)} files sequential, {t_seq:.0f} s (1-min load at start {load:.1f}); "
          f"max peak RSS {peak_max} MB; details {a.log}")
    print(f"tests fail={fail}")
    sys.exit(fail)


if __name__ == "__main__":
    main()
