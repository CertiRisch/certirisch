"""Self-test of the gate lock (run: python3 scripts/test_gate_lock.py), CLAUDE.md rules 9, 12.

Load-sensitive scripts take scripts/ci_local.sh's lock (`proclimit.gate_lock`; fullsuite.sh in
bash), so they wait for a running gate instead of competing with it. Each control uses a private
`CI_LOCAL_DIR` in a fresh scratch directory, with the lock held by a holder that takes it exactly
as ci_local.sh does (`exec 9>"$BASE/lock"; flock 9`) for HOLD seconds:
  waits (negative controls: a run must not start while the gate holds the lock):
    run_tests.py on a tiny passing file; fullsuite.sh (stub steps); each prints "waiting" and
    finishes only after the holder releases;
  does not wait (positive controls): with CI_LOCAL_OUT set (inside the gate), with GITHUB_ACTIONS
    set (GitHub's runner), under a parent holding the lock (RISCH_GATE_LOCK_HELD; no deadlock:
    a gate_lock holder that runs run_tests.py finishes), and with the lock free;
  close-on-exec: a gate_lock holder that exits leaving a child running (started with
    close_fds=False, as os.system would) does not leave the lock held by that child.
  the corpus runners' correctness mode (CLAUDE.md rule 12: corpus and correctness runs never take
    the lock): for each of run_corpus.py, run_expcorpus.py, run_expr_corpus.py,
    run_route_corpus.py, many_logs.py and run_norm_route_corpus.py (ADR 0024; its lock is taken
    inside `--run`, so its cases pass `--run`), under RISCH_GATE_LOCK_PROBE=1 (gate_lock reports its
    decision and exits), with the lock held: without `--no-lock` it waits and takes the lock
    (negative control: the default is unchanged); with `--no-lock` it does not wait and does not
    take it. run_route_corpus.py and run_norm_route_corpus.py refuse `--no-lock --time-tests` (a
    timing measurement).
    run_expcorpus.py, run_expr_corpus.py and run_route_corpus.py import sympy when they load. Inside
    CI (CI_LOCAL_OUT or GITHUB_ACTIONS set), whose image has no sympy, these three are reported
    "skipped: no sympy" when sympy is absent; outside CI a missing sympy fails the test, never skips
    (lead, 2026-11-14). run_corpus.py and many_logs.py, which share proclimit.gate_lock's decision,
    are always checked.
"""

import importlib.util

import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
HOLD = 4.0
CLEAN = {k: v for k, v in os.environ.items()
         if k not in ("CI_LOCAL_OUT", "GITHUB_ACTIONS", "RISCH_GATE_LOCK_HELD",
                      "RISCH_GATE_LOCK_PROBE")}
# the corpus runners that take the lock themselves, each with a --no-lock correctness mode
# (file names written out, so scripts/test_docs_only.sh's tripwire sees every script this test runs)
RUNNERS = ("run_corpus.py", "run_expcorpus.py", "run_expr_corpus.py", "run_route_corpus.py",
           "many_logs.py", "run_norm_route_corpus.py")
# extra arguments that reach the lock (run_norm_route_corpus.py takes it inside --run; ADR 0024 N4,
# case drafted in N4's report, added by the lead's instruction, 2026-11-14)
RUNNER_ARGS = {"run_norm_route_corpus.py": ["--run"]}
# the runners that import sympy when they load (directly, through run_expcorpus or route_producers)
NEEDS_SYMPY = ("run_expcorpus.py", "run_expr_corpus.py", "run_route_corpus.py")


def holder(base):
    """Hold $base/lock as ci_local.sh does, for HOLD seconds; return once it is held."""
    p = subprocess.Popen(["bash", "-c", f'exec 9>"{base}/lock"; flock 9; echo held; sleep {HOLD}'],
                         stdout=subprocess.PIPE, text=True)
    assert p.stdout.readline().strip() == "held"
    return p


def timed(cmd, env, timeout=120):
    t0 = time.monotonic()
    try:
        r = subprocess.run(cmd, cwd=ROOT, env=env, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return f"timeout after {timeout} s (a deadlock?)", "", time.monotonic() - t0
    return r.returncode, r.stdout + r.stderr, time.monotonic() - t0


def main():
    work = Path(tempfile.mkdtemp(prefix="test_gate_lock-", dir=Path.home() / "scratch"))
    good = work / "Good.lean"
    good.write_text("#guard (1 : Nat) + 1 == 2\n")
    run_tests = [sys.executable, str(HERE / "run_tests.py"), "--jobs", "1", "--log",
                 str(work / "log.tsv"), "--only", str(good)]
    fails = []

    def case(name, cmd, extra_env, want_wait, held=True, want_out=None):
        base = work / name.replace(" ", "_")
        base.mkdir()
        env = {**CLEAN, "CI_LOCAL_DIR": str(base), **extra_env}
        h = holder(base) if held else None
        rc, out, secs = timed(cmd, env)
        if h:
            h.wait()
        waited = "waiting" in out
        if rc != 0:
            fails.append(f"{name}: exit {rc}\n{out[-800:]}")
        if want_out and want_out not in out:
            fails.append(f"{name}: expected {want_out!r} in the output\n{out[-800:]}")
        if want_wait and not (waited and secs >= HOLD - 1):
            fails.append(f"{name}: did not wait for the lock ({secs:.1f} s, 'waiting' "
                         f"{'printed' if waited else 'not printed'})")
        if not want_wait and (waited or (held and secs >= HOLD)):
            fails.append(f"{name}: waited for the lock ({secs:.1f} s)")

    case("run_tests waits", run_tests, {}, True)
    case("fullsuite waits", [str(HERE / "fullsuite.sh")],
         {"FULLSUITE_STEPS": "selftest-pass", "FULLSUITE_LOGDIR": str(work / "fs")}, True)
    case("inside the gate", run_tests, {"CI_LOCAL_OUT": str(work)}, False)
    case("on GitHub", run_tests, {"GITHUB_ACTIONS": "true"}, False)
    case("lock free", run_tests, {}, False, held=False)
    nested = [sys.executable, "-c",
              f"import subprocess, sys; sys.path.insert(0, {str(HERE)!r}); import proclimit; "
              f"proclimit.gate_lock('outer'); "
              f"sys.exit(subprocess.run({run_tests!r}).returncode)"]
    case("nested under a holder (no deadlock)", nested, {}, False, held=False)

    # the corpus runners: the default waits and takes the lock; --no-lock does neither
    probe = {"RISCH_GATE_LOCK_PROBE": "1"}
    in_ci = bool(os.environ.get("CI_LOCAL_OUT") or os.environ.get("GITHUB_ACTIONS"))
    have_sympy = importlib.util.find_spec("sympy") is not None
    skipped = []
    if not have_sympy and not in_ci:
        fails.append("sympy is not installed: outside CI the sympy runners must be checked "
                     f"({', '.join(NEEDS_SYMPY)}); install sympy for {sys.executable}")
    for script in RUNNERS:
        if script in NEEDS_SYMPY and not have_sympy:
            skipped.append(script[:-3])
            continue
        runner = script[:-3]
        cmd = [sys.executable, str(HERE / script), *RUNNER_ARGS.get(script, [])]
        case(f"{runner} waits", cmd, probe, True, want_out=f"{runner}: gate lock taken (probe)")
        case(f"{runner} --no-lock", cmd + ["--no-lock"], probe, False,
             want_out=f"{runner}: gate lock not taken (probe)")
    if have_sympy:
        rc, out, _ = timed([sys.executable, str(HERE / "run_route_corpus.py"), "--no-lock",
                            "--time-tests"], {**CLEAN, "CI_LOCAL_DIR": str(work), **probe},
                           timeout=60)
        if rc != 2 or "timing measurement" not in out:
            fails.append(f"run_route_corpus --no-lock --time-tests: not refused (exit {rc})\n"
                         f"{out[-800:]}")
    rc, out, _ = timed([sys.executable, str(HERE / "run_norm_route_corpus.py"), "--no-lock",
                        "--time-tests"], {**CLEAN, "CI_LOCAL_DIR": str(work), **probe}, timeout=60)
    if rc != 2 or "timing measurement" not in out:
        fails.append(f"run_norm_route_corpus --no-lock --time-tests: not refused (exit {rc})\n"
                     f"{out[-800:]}")
    for runner in skipped:
        print(f"{runner}: skipped: no sympy")

    # close-on-exec: the holder exits, its child keeps running; the lock must be free
    base = work / "cloexec"
    base.mkdir()
    env = {**CLEAN, "CI_LOCAL_DIR": str(base)}
    parent = [sys.executable, "-c",
              f"import subprocess, sys; sys.path.insert(0, {str(HERE)!r}); import proclimit; "
              f"proclimit.gate_lock('parent'); "
              f"subprocess.Popen(['sleep', '{HOLD}'], start_new_session=True, close_fds=False)"]
    subprocess.run(parent, env=env, check=True, timeout=30)
    r = subprocess.run(["bash", "-c", f'exec 9>"{base}/lock"; flock -n 9'], timeout=10)
    if r.returncode != 0:
        fails.append("close-on-exec: the lock is still held after its holder exited (by its child)")

    if fails:
        print("gate lock self-test FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"kept {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    checked = len(RUNNERS) - len(skipped)
    refusal = ("--no-lock --time-tests refused by both" if have_sympy
               else "--no-lock --time-tests refused by run_norm_route_corpus (run_route_corpus's "
                    "skipped: no sympy)")
    print("gate lock self-test passed (2 waits: run_tests.py, fullsuite.sh; 4 no-waits: inside the "
          "gate, on GitHub, lock free, nested under a holder; close-on-exec; "
          f"{checked} corpus runners: each waits by default and not with --no-lock"
          f"{f' ({len(skipped)} skipped: no sympy)' if skipped else ''}; {refusal})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
