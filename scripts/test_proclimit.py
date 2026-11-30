"""Self-test of scripts/proclimit.py (run: python3 scripts/test_proclimit.py).

Each check has a negative control showing that the check can fail.
"""

import os
import signal
import subprocess
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from proclimit import kill_session, run_limited, run_limited_rusage, session_pids  # noqa: E402

HERE = Path(__file__).resolve().parent
# a unique sleep duration marks the processes this test starts
MARK = f"sleep 100.{os.getpid()}"


def marked():
    """PIDs of sleeps started by this test (their argv carries MARK)."""
    out = subprocess.run(["pgrep", "-f", MARK], capture_output=True, text=True).stdout
    return [int(p) for p in out.split() if int(p) != os.getpid()]


def sleeper():
    return MARK


def wait_until(cond, secs=30.0):
    """Poll `cond` every 50 ms until it holds or `secs` pass; return its last value."""
    deadline = time.monotonic() + secs
    while not (v := cond()) and time.monotonic() < deadline:
        time.sleep(0.05)
    return v


def test_timeout_kills_grandchildren():
    # the shell starts a background grandchild, then waits: on timeout the
    # whole session, grandchild included, must be gone
    st, secs, *_ = run_limited(["sh", "-c", f"({sleeper()}) & {sleeper()}"], 1)
    assert st == "timeout", st
    assert secs < 10, secs
    assert marked() == [], marked()


def test_orphan_is_found():
    # the parent exits at once, leaving a reparented grandchild in its session:
    # the run is "ok", but the grandchild must still be killed
    st, *_ = run_limited(["sh", "-c", f"({sleeper()}) & exit 0"], 30)
    assert st == "ok", st
    # polled (reaping can lag under load); a real survivor sleeps 100 s, so 5 s cannot hide it
    assert wait_until(lambda: marked() == [], 5.0), marked()


def test_negative_control_session_scan():
    # without the cleanup, the scan must see the live process (else the
    # survivor check could never fire)
    p = subprocess.Popen(["sh", "-c", sleeper()], start_new_session=True)
    try:
        assert wait_until(lambda: marked() != []), "the command never started"
        assert p.pid in session_pids(p.pid)
    finally:
        assert kill_session(p.pid) == []
        p.wait()
    assert marked() == []


def test_wrapper_killed_by_sigterm():
    # killing the wrapper (as `timeout` does) must take its command down too
    w = subprocess.Popen([sys.executable, str(HERE / "proclimit.py"), "--secs", "100", "--",
                          "sh", "-c", sleeper()])
    # negative control: the command is running (polled: startup is slow under load)
    assert wait_until(lambda: marked() != []), "the command never started"
    w.send_signal(signal.SIGTERM)
    w.wait(timeout=10)
    # polled (reaping can lag under load); a real survivor sleeps 100 s, so 5 s cannot hide it
    assert wait_until(lambda: marked() == [], 5.0), marked()


def test_output_and_rc():
    st, _, _, rc, out, _ = run_limited(["sh", "-c", "echo hi; exit 3"], 10)
    assert (st, rc, out) == ("ok", 3, "hi\n"), (st, rc, out)


BUSY = "import time\nt = time.process_time()\nwhile time.process_time() - t < {s}: pass\n"


def test_cpu_secs_counts_cpu_not_wall():
    # a busy grandchild (python under sh) counts; a sleeping command's wall time does not
    st, wall, _, rc, _, _, cpu = run_limited_rusage(
        ["sh", "-c", f"{sys.executable} -c '{BUSY.format(s=1.0)}'; true"], 60)
    assert (st, rc) == ("ok", 0) and cpu is not None and 0.9 <= cpu <= wall + 0.5, (st, rc, cpu, wall)
    st, wall, _, rc, _, _, cpu = run_limited_rusage(["sleep", "1.2"], 60)
    # negative control: wall time is not reported as CPU time
    assert (st, rc) == ("ok", 0) and wall >= 1.2 and cpu < 0.3, (wall, cpu)


def test_cpu_secs_after_timeout():
    # a killed run is still reaped through wait4: its CPU time is a number, near the limit
    st, _, _, _, _, _, cpu = run_limited_rusage([sys.executable, "-c", BUSY.format(s=30)], 1)
    assert st == "timeout" and cpu is not None and 0.5 <= cpu <= 5, (st, cpu)


def test_poll_keeps_rusage():
    # gate record f2cd96a9 (2026-11-29): run_limited_rusage returned CPU None for a normal run. The
    # child had exited between communicate() slices and the loop's poll() reaped it; CPython's
    # poll() uses os.waitpid, not _try_wait, so the rusage was lost. Reproduced deterministically:
    # let the child exit, then reap it with poll() alone.
    import proclimit

    p = proclimit._RusagePopen(["true"])
    time.sleep(0.3)
    assert p.poll() == 0 and p.rusage is not None, (p.returncode, p.rusage)
    # negative control: the class without the poll() override (as before the fix) loses the
    # rusage on the same path, so the case above exercises the path that failed
    class Old(subprocess.Popen):
        rusage = None
        _try_wait = proclimit._RusagePopen._try_wait

    q = Old(["true"])
    time.sleep(0.3)
    assert q.poll() == 0 and q.rusage is None, (q.returncode, q.rusage)
    # the wait() path still records it, and an unfinished child is not reaped by poll()
    w = proclimit._RusagePopen(["sleep", "0.3"])
    assert w.poll() is None and w.rusage is None
    assert w.wait() == 0 and w.rusage is not None


def test_cpu_secs_never_lost_on_short_runs():
    # many short runs, each exiting at a different point of a communicate() slice: none loses its
    # CPU time (the race above lost it now and then)
    for i in range(40):
        st, _, _, rc, _, _, cpu = run_limited_rusage(["sh", "-c", f"sleep 0.0{i % 10}"], 30)
        assert (st, rc) == ("ok", 0) and cpu is not None, (i, st, rc, cpu)
        st, _, _, rc, _, _, cpu = run_limited_rusage(["true"], 30, capture=False)
        assert (st, rc) == ("ok", 0) and cpu is not None, (i, st, rc, cpu)


def test_run_limited_unchanged():
    # run_limited keeps its 6 values for its callers
    assert len(run_limited(["true"], 10)) == 6


if __name__ == "__main__":
    for name, fn in list(globals().items()):
        if name.startswith("test_"):
            fn()
            print("ok", name, flush=True)
    print("all proclimit tests passed")
