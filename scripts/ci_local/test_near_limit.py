"""Self-test of scripts/ci_local/near_limit.py (the gate record's near-limit line; the lead, 2026-12-21).

    python3 scripts/ci_local/test_near_limit.py

A fixture run directory (~/scratch/test_near_limit-XXXXXXXX/, removed when the test passes, kept with a
.selftest-failed marker when it fails) holds one item at 79% and one at 80% of its limit for each kind the line
reads: trust-base self-tests (selftests.tsv, with a LIMITS script at 79% of its own 1,200 s that would be 106% of the
global 900 s), host self-tests (host_selftests.tsv), the routecheck and m3timeguard steps (steps.tsv), and test files
(run_tests.tsv, kernel_examples.tsv), plus skipped rows. The limits are this checkout's own. Exactly the four 80%
items must be listed, the 79% ones and the skipped rows not; an empty run directory gives `none`.

Negative controls: the same check run against three mutants of near_limit.py (in a temporary copy) must fail:
the threshold raised to 81%; the host self-test rows not read; the per-script LIMITS ignored (the global limit
for every script). Exit 0 when every case passes, 1 otherwise.
"""

import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
SCRIPT = ROOT / "scripts/ci_local/near_limit.py"
HOST_SECS = 600

FIXTURE = {
    "selftests.tsv": "script\tstatus\trc\tsecs\tlast line\tlog\n"
                     "test_nl_a.py\tpassed\t0\t711.0\tok\t/out/a.log\n"          # 79% of 900: not listed
                     "test_nl_b.py\tpassed\t0\t720.0\tok\t/out/b.log\n"          # 80% of 900: listed
                     "test_k0_wrappers.py\tpassed\t0\t950.0\tok\t/out/k.log\n"   # 79% of its 1,200: not listed
                     "test_nl_skip.py\tskipped (no relevant change)\t\t0.0\t\t/out/s.log\n",
    "host_selftests.tsv": "n\tname\tstatus\trc\tsecs\n"
                          "H1\tHost self-test: scripts/test_nl_h1.sh\tpassed\t0\t474.0\n"   # 79%
                          "H2\tHost self-test: scripts/test_nl_h2.sh\tpassed\t0\t480.0\n"   # 80%
                          "H3\tHost self-test: scripts/test_nl_h3.sh\tskipped\t\t0.0\n",
    "steps.tsv": "n\tname\tstatus\trc\tsecs\tlane\tstart\tend\n"
                 "23\troutecheck (compiled routed check, ADR 0017; local only)\tpassed\t0\t1422.0\tS3\t0\t1\n"  # 79%
                 "24\tm3timeguard (ADR 0060's compiled timing guard; local only)\tpassed\t0\t1440.0\tS3\t1\t2\n"  # 80%
                 "18\tTest files (parallel phase)\tpassed\t0\t5000.0\tL1\t0\t5000\n",  # not a timed item here
    "run_tests.tsv": "file\tstatus\tsecs\n"
                     "Test/NearLimitA.lean\tok\t237.0\n"   # 79% of 300
                     "Test/NearLimitB.lean\tok\t240.0\n",  # 80% of 300
    "kernel_examples.tsv": "file\tstatus\tsecs\n"
                           "Test/Kernel/NearLimitK.lean\tok\t100.0\n",
}
WANT = ["test_nl_b.py 720 s of 900 s (80%)",
        "Host self-test: scripts/test_nl_h2.sh 480 s of 600 s (80%)",
        "m3timeguard 1440 s of 1800 s (80%)",
        "Test/NearLimitB.lean 240 s of 300 s (80%)"]
NOT = ["test_nl_a.py", "test_k0_wrappers.py", "test_nl_skip.py", "test_nl_h1.sh", "test_nl_h3.sh",
       "routecheck", "NearLimitA", "NearLimitK", "Test files"]


def run(script, out):
    r = subprocess.run([sys.executable, str(script), str(out), str(ROOT), str(HOST_SECS)],
                       capture_output=True, text=True)
    return r.returncode, r.stdout


def check(script, work):
    """Problems with `script` on the fixture (empty list: correct)."""
    probs = []
    full = work / "run"
    full.mkdir(parents=True, exist_ok=True)
    for name, text in FIXTURE.items():
        (full / name).write_text(text)
    rc, out = run(script, full)
    lines = out.splitlines()
    if rc != 0 or len(lines) != 2:
        return [f"fixture: exit {rc}, output {out!r}"]
    head, marker = lines
    if not head.startswith("- Near limit (>= 80% of its time limit): 4: "):
        probs.append(f"fixture: header {head!r}")
    for w in WANT:
        if w not in head:
            probs.append(f"fixture: {w!r} not listed")
    for n in NOT:
        if n in head:
            probs.append(f"fixture: {n!r} listed")
    if marker != "<!-- near-limit: 4 -->":
        probs.append(f"fixture: marker {marker!r}")
    empty = work / "empty"
    empty.mkdir(parents=True, exist_ok=True)
    rc, out = run(script, empty)
    if rc != 0 or out != "- Near limit (>= 80% of its time limit): none\n<!-- near-limit: 0 -->\n":
        probs.append(f"empty run: exit {rc}, output {out!r}")
    return probs


MUTANTS = [
    ("threshold 81%", "WARN_FRAC = 0.80", "WARN_FRAC = 0.81"),
    ("host rows not read", 'for r in _tsv(out / "host_selftests.tsv"):', 'for r in _tsv(out / "host_selftests.none"):'),
    ("LIMITS ignored", "rs.limit_for(r[0], rs.DEFAULT_LIMIT)", "rs.DEFAULT_LIMIT"),
]


def main():
    scratch = Path(os.path.expanduser("~/scratch"))
    scratch.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_near_limit-", dir=scratch))
    fails = []
    probs = check(SCRIPT, work / "honest")
    if probs:
        fails += probs
    else:
        print("ok   honest: the four 80% items listed, the 79% and skipped ones not; empty run: none")
    src = SCRIPT.read_text()
    for name, old, new in MUTANTS:
        if src.count(old) != 1:
            fails.append(f"mutant {name}: pattern {old!r} does not occur exactly once")
            continue
        d = work / ("mutant-" + re.sub(r"\W+", "-", name))
        d.mkdir(parents=True)
        m = d / "near_limit.py"
        m.write_text(src.replace(old, new))
        shutil.copy(SCRIPT.parent / "headroom.py", d / "headroom.py")
        if check(m, d):
            print(f"ok   control: mutant '{name}' fails the check")
        else:
            fails.append(f"mutant {name}: passed the check (the test has no teeth here)")
    if fails:
        print("test_near_limit: FAILED")
        print("\n".join("  " + f for f in fails))
        (work / ".selftest-failed").write_text("test_near_limit.py failed\n")
        print(f"work dir kept: {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"test_near_limit: all passed (1 honest case, {len(MUTANTS)} negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
