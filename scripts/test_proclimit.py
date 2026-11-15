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


def test_run_limited_unchanged():
    # run_limited keeps its 6 values for its callers
    assert len(run_limited(["true"], 10)) == 6


if __name__ == "__main__":
    for name, fn in list(globals().items()):
        if name.startswith("test_"):
            fn()
            print("ok", name, flush=True)
    print("all proclimit tests passed")
