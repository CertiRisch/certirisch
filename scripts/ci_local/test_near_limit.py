"""Self-test of scripts/ci_local/near_limit.py (the gate record's near-limit line; the lead, 2026-12-21).

    python3 scripts/ci_local/test_near_limit.py

Fixture run directories under ~/scratch/test_near_limit-XXXXXXXX/ (removed when the test passes, kept with a
.selftest-failed marker when it fails):
  - honest: one item at 79% and one at 80% of its limit for each kind the line reads (trust-base self-tests in
    selftests.tsv, with a LIMITS script at 79% of its own 1,200 s that would be 106% of the global 900 s; host
    self-tests; the routecheck and m3timeguard steps; test files), skipped rows, and a timed test file with no
    limit (Test/ArrayTiming.lean). Exactly the four 80% items listed, of 10 timed items; the no-limit file listed
    as not checked; the 79% and skipped rows not listed. Limits: this checkout's own.
  - a limit constant renamed (ROUTECHECK_SECS in a copy of the source scripts): routecheck listed as not checked
    (no limit found), 9 timed items.
  - a results file removed (host_selftests.tsv): listed as not checked (missing), 8 timed items.
  - an empty run directory: every results file listed as missing; with LEAN_DECISION `skip`, the test files are
    not (the run skipped them on purpose).
  - a test file with no limit that near_limit.py's NO_LIMIT does not list (TIMED gains one in a copy of
    run_tests.py): listed as not checked (no limit); ArrayTiming, which NO_LIMIT lists, is not, here or above.
NO_LIMIT's staleness check: every listed file exists, has no run_tests.py limit and a reason; the test fails
otherwise, with two controls (a copy where the listed file gains a limit; a NO_LIMIT listing a missing file).
Negative controls: the same checks against six mutants of near_limit.py (in a temporary copy) must fail: the
threshold raised to 81%; the host self-test rows not read; the per-script LIMITS ignored; the not-checked
reporting removed (the renamed-constant, removed-file and unlisted-no-limit cases must all fail on it); NO_LIMIT
ignored (the honest case fails); every no-limit file exempt (the unlisted-no-limit case fails). Exit 0 when
every case passes, 1 otherwise.
"""

import importlib.util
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
HEAD = "- Near limit (>= 80% of its time limit): "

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
                     "Test/NearLimitB.lean\tok\t240.0\n"   # 80% of 300
                     "Test/ArrayTiming.lean\tok\t50.0\n",  # no limit (run_tests.py's TIMED): not checked
    "kernel_examples.tsv": "file\tstatus\tsecs\n"
                           "Test/Kernel/NearLimitK.lean\tok\t100.0\n",
}
WANT = ["test_nl_b.py 720 s of 900 s (80%)",
        "Host self-test: scripts/test_nl_h2.sh 480 s of 600 s (80%)",
        "m3timeguard 1440 s of 1800 s (80%)",
        "Test/NearLimitB.lean 240 s of 300 s (80%)"]
NOT = ["test_nl_a.py", "test_k0_wrappers.py", "test_nl_skip.py", "test_nl_h1.sh", "test_nl_h3.sh",
       "routecheck 1422", "NearLimitA", "NearLimitK", "Test files ("]
SRC_FILES = ["scripts/run_selftests.py", "scripts/run_tests.py", "scripts/proclimit.py", "scripts/ci_local/run_steps.py"]


def run(script, out, src=ROOT, lean="run"):
    r = subprocess.run([sys.executable, str(script), str(out), str(src), str(HOST_SECS), lean],
                       capture_output=True, text=True)
    return r.returncode, r.stdout


def fixture(d, drop=()):
    d.mkdir(parents=True, exist_ok=True)
    for name, text in FIXTURE.items():
        if name not in drop:
            (d / name).write_text(text)
    return d


def expect(probs, case, script, out, src=ROOT, lean="run", count=None, listed=(), absent=(), not_checked=()):
    rc, text = run(script, out, src, lean)
    lines = text.splitlines()
    if rc != 0 or len(lines) != 2:
        probs.append(f"{case}: exit {rc}, output {text!r}")
        return
    head, marker = lines
    if not head.startswith(HEAD):
        probs.append(f"{case}: header {head!r}")
    if count is not None and f"of {count} timed items)" not in head:
        probs.append(f"{case}: wanted 'of {count} timed items' in {head!r}")
    for w in listed:
        if w not in head:
            probs.append(f"{case}: {w!r} not listed")
    for n in absent:
        if n in head:
            probs.append(f"{case}: {n!r} listed")
    nc = head.split("; not checked: ", 1)[1] if "; not checked: " in head else ""
    for w in not_checked:
        if w not in nc:
            probs.append(f"{case}: {w!r} not reported as not checked (got {nc!r})")
    if not re.fullmatch(r"<!-- near-limit: \d+; timed: \d+; not-checked: \d+ -->", marker):
        probs.append(f"{case}: marker {marker!r}")


def srccopy(dst):
    """A copy of the source files near_limit.py reads (limits), plus NO_LIMIT's files, under dst."""
    for f in SRC_FILES + ["Test/ArrayTiming.lean"]:
        (dst / f).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(ROOT / f, dst / f)
    return dst


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def stale(script, src=ROOT):
    """Problems with near_limit.py's NO_LIMIT list against the source tree `src`: a listed file that no longer
    exists, or that has gained a run_tests.py limit, or a listed file without a reason. Empty: the list is current."""
    nl = load(script, "near_limit_under_test")
    rt = load(src / "scripts/run_tests.py", "run_tests_under_test")
    probs = []
    for f, why in nl.NO_LIMIT.items():
        if not (src / f).is_file():
            probs.append(f"NO_LIMIT lists {f}, which no longer exists")
        # run_tests.py's own lookup order (as scripts/ci_local/headroom.py: TIMED, then BUDGET, else the default)
        lim = rt.TIMED[f] if f in rt.TIMED else rt.BUDGET[f] if f in rt.BUDGET else rt.DEFAULT_SECS
        if lim is not None:
            probs.append(f"NO_LIMIT lists {f}, which has a limit now ({lim} s)")
        if not why.strip():
            probs.append(f"NO_LIMIT lists {f} without a reason")
    return probs


def check(script, work):
    """Problems with `script` on the fixtures (empty list: correct)."""
    probs = []
    expect(probs, "honest", script, fixture(work / "honest"), count=10, listed=["4 (of 10 timed items): "] + WANT,
           absent=NOT + ["ArrayTiming", "not checked"])
    # a test file with no limit that NO_LIMIT does not list (run_tests.py's TIMED gains one in a copy): reported
    src_nl = srccopy(work / "src-nolimit")
    rt = src_nl / "scripts/run_tests.py"
    t = rt.read_text()
    if t.count("TIMED = {\n") != 1:
        probs.append("unlisted-no-limit: 'TIMED = {' not found exactly once in run_tests.py")
    rt.write_text(t.replace("TIMED = {\n", 'TIMED = {\n    "Test/NearLimitNone.lean": None,\n', 1))
    d = fixture(work / "nolimit")
    (d / "run_tests.tsv").write_text(FIXTURE["run_tests.tsv"] + "Test/NearLimitNone.lean\tok\t40.0\n")
    expect(probs, "unlisted-no-limit", script, d, src=src_nl, count=10, absent=["ArrayTiming"],
           not_checked=["Test/NearLimitNone.lean (no limit)"])
    src = srccopy(work / "src-renamed")
    steps = src / "scripts/ci_local/run_steps.py"
    t = steps.read_text()
    if t.count("\nROUTECHECK_SECS = ") != 1:
        probs.append("renamed-constant: ROUTECHECK_SECS not found exactly once in run_steps.py")
    steps.write_text(t.replace("\nROUTECHECK_SECS = ", "\nROUTECHECK_SECONDS = "))
    expect(probs, "renamed-constant", script, fixture(work / "renamed"), src=src, count=9,
           not_checked=["routecheck (no limit found)"])
    expect(probs, "removed-file", script, fixture(work / "removed", drop=("host_selftests.tsv",)), count=8,
           absent=["test_nl_h2.sh"], not_checked=["host_selftests.tsv (missing)"])
    empty = work / "empty"
    empty.mkdir(parents=True, exist_ok=True)
    expect(probs, "empty", script, empty, count=0, listed=["none (of 0 timed items)"],
           not_checked=["selftests.tsv (missing)", "host_selftests.tsv (missing)", "steps.tsv (missing)",
                        "test files (results missing)"])
    expect(probs, "empty, lanes skipped", script, empty, lean="skip", count=0, absent=["test files"],
           not_checked=["selftests.tsv (missing)"])
    return probs


MUTANTS = [
    ("threshold 81%", "WARN_FRAC = 0.80", "WARN_FRAC = 0.81", None),
    ("host rows not read", 'rows = _tsv(out / "host_selftests.tsv")', 'rows = _tsv(out / "host_selftests.none") or []',
     None),
    ("LIMITS ignored", "rs.limit_for(r[0], default)", "default", None),
    ("not-checked reporting removed", "unchecked.append(", "(lambda *a: None)(",
     ("renamed-constant", "removed-file", "unlisted-no-limit")),
    ("NO_LIMIT ignored", ' and r["file"] not in NO_LIMIT', "", ("honest",)),
    ("every no-limit file exempt", ' and r["file"] not in NO_LIMIT', " and False", ("unlisted-no-limit",)),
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
        print("ok   honest: the four 80% items of 10, ArrayTiming (NO_LIMIT) not reported; an unlisted no-limit file, "
              "a renamed constant and a removed file reported; empty runs")
    st = stale(SCRIPT)
    if st:
        fails += ["the NO_LIMIT list is stale: " + p for p in st]
    else:
        print(f"ok   NO_LIMIT current: {', '.join(load(SCRIPT, 'nl').NO_LIMIT)} (no limit, file exists, reason given)")
    # controls: the staleness check catches a listed file that gains a limit, and one that no longer exists
    src_lim = srccopy(work / "src-gains-limit")
    rt = src_lim / "scripts/run_tests.py"
    t = rt.read_text()
    old_at = '"Test/ArrayTiming.lean": None,'
    if t.count(old_at) != 1:
        fails.append("stale control: ArrayTiming's TIMED entry not found exactly once")
    else:
        rt.write_text(t.replace(old_at, '"Test/ArrayTiming.lean": 300,'))
        if any("has a limit now" in p for p in stale(SCRIPT, src_lim)):
            print("ok   control: a listed file that gains a limit makes the list stale")
        else:
            fails.append("stale control: a listed file with a limit was not caught")
    gone = work / "stale-gone" / "near_limit.py"
    gone.parent.mkdir(parents=True)
    gone.write_text(SCRIPT.read_text().replace("NO_LIMIT = {\n", 'NO_LIMIT = {\n    "Test/NoSuchFile.lean": "control",\n', 1))
    if any("no longer exists" in p for p in stale(gone)):
        print("ok   control: a listed file that no longer exists makes the list stale")
    else:
        fails.append("stale control: a listed file that does not exist was not caught")
    src = SCRIPT.read_text()
    for name, old, new, must in MUTANTS:
        n = src.count(old)
        if n < 1 or (must is None and n != 1):
            fails.append(f"mutant {name}: pattern {old!r} occurs {n} times")
            continue
        d = work / ("mutant-" + re.sub(r"\W+", "-", name))
        d.mkdir(parents=True)
        m = d / "near_limit.py"
        m.write_text(src.replace(old, new))
        shutil.copy(SCRIPT.parent / "headroom.py", d / "headroom.py")
        got = check(m, d)
        if not got:
            fails.append(f"mutant {name}: passed the check (the test has no teeth here)")
        elif must and not all(any(p.startswith(c + ":") for p in got) for c in must):
            fails.append(f"mutant {name}: not every case in {must} failed: {got}")
        else:
            print(f"ok   control: mutant '{name}' fails the check" + (f" (cases {', '.join(must)})" if must else ""))
    if fails:
        print("test_near_limit: FAILED")
        print("\n".join("  " + f for f in fails))
        (work / ".selftest-failed").write_text("test_near_limit.py failed\n")
        print(f"work dir kept: {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"test_near_limit: all passed (6 cases, the NO_LIMIT staleness check with 2 controls, "
          f"{len(MUTANTS)} mutant controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
