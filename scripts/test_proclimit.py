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


def cgroup_mode():
    """Does this machine give proclimit cgroup CPU accounting? (Probed by proclimit itself.)"""
    import proclimit

    cg = proclimit._cg_new()
    if cg is not None:
        proclimit._cg_remove(cg)
    return cg is not None


# the shape of run_tests.py's runs: the worker is a grandchild (lake -> lean), busy until killed
GRANDCHILD = ["sh", "-c", f"{sys.executable} -c '{BUSY.format(s=30)}'; true"]


def test_cpu_secs_after_timeout():
    # ADR 0060 §11ay: a killed run reports about its real CPU (cgroup accounting) or nothing,
    # never the ~1 s of its unreaped parent. The busy grandchild works for the whole 3 s limit.
    if cgroup_mode():
        st, wall, _, _, _, _, cpu = run_limited_rusage(GRANDCHILD, 3)
        assert st == "timeout" and cpu is not None and 0.6 * wall <= cpu <= wall + 0.5, (st, wall, cpu)
        st, wall, _, _, _, _, cpu = run_limited_rusage([sys.executable, "-c", BUSY.format(s=30)], 1)
        assert st == "timeout" and cpu is not None and 0.5 <= cpu <= 5, (st, cpu)
    else:
        st, _, _, _, _, _, cpu = run_limited_rusage(GRANDCHILD, 3)
        assert st == "timeout" and cpu is None, (st, cpu)
    print(f"  (cgroup CPU accounting: {'on' if cgroup_mode() else 'off'})")


def test_cpu_secs_fallback_without_cgroup():
    # with cgroup accounting off (as in a container whose /sys/fs/cgroup is read-only), a killed run
    # reports None, and a run that ended by itself still reports wait4's figure
    os.environ["RISCH_CPU_CGROUP"] = "0"
    try:
        st, _, _, _, _, _, cpu = run_limited_rusage(GRANDCHILD, 2)
        assert st == "timeout" and cpu is None, (st, cpu)
        st, wall, _, rc, _, _, cpu = run_limited_rusage(
            ["sh", "-c", f"{sys.executable} -c '{BUSY.format(s=1.0)}'; true"], 60)
        assert (st, rc) == ("ok", 0) and cpu is not None and 0.9 <= cpu <= wall + 0.5, (st, cpu)
    finally:
        del os.environ["RISCH_CPU_CGROUP"]


def _busy_grandchild():
    """GRANDCHILD started in its own session: (its Popen, the busy python's PID)."""
    import proclimit

    p = proclimit._RusagePopen(GRANDCHILD, start_new_session=True)

    def py():
        for q in session_pids(p.pid):
            try:
                with open(f"/proc/{q}/comm") as fh:
                    if q != p.pid and fh.read().startswith("python"):
                        return q
            except OSError:
                pass
        return None

    return p, wait_until(py, 30.0)


def test_negative_control_wait4_on_kill():
    # the old figure: wait4 on the parent of a killed busy grandchild gives about 0 s although the
    # grandchild worked for 3 s; this is what the checks above must not report.
    # sh is killed and seen dead (a zombie: this process has not reaped it) before python is
    # killed, so sh cannot reap python first. Killing both in one sweep (kill_session) let a
    # late-waking sh reap the already dead python under CPU contention, and wait4 then counted
    # python's CPU (gate record 30d0c061: 3.0 s; reproduced 28 of 40 runs with the session
    # sharing a core with a busy process; lead, 2026-12-08).
    import proclimit

    p, py = _busy_grandchild()
    assert py is not None, "no busy python in the session"
    time.sleep(3)
    os.kill(p.pid, signal.SIGKILL)
    assert wait_until(lambda: proclimit._state(p.pid) == "Z", 30.0), proclimit._state(p.pid)
    kill_session(p.pid)
    p.wait()
    cpu = p.rusage.ru_utime + p.rusage.ru_stime
    assert cpu < 0.5, cpu


def test_positive_control_wait4_counts_reaped_grandchild():
    # positive control of the negative control above: when sh does reap the killed python, wait4
    # on sh counts python's CPU, so the ~0 s above comes from the kill order, not from wait4
    # missing CPU in general
    import proclimit

    p, py = _busy_grandchild()
    assert py is not None, "no busy python in the session"
    time.sleep(2)
    os.kill(py, signal.SIGKILL)
    assert wait_until(lambda: proclimit._state(py) is None, 30.0), proclimit._state(py)  # reaped by sh
    kill_session(p.pid)
    p.wait()
    cpu = p.rusage.ru_utime + p.rusage.ru_stime
    assert cpu >= 0.5, cpu


def test_no_cgroup_left_behind():
    # every run removes its child cgroup, killed or not
    import proclimit

    own = proclimit._own_cgroup()
    if own is None or not cgroup_mode():
        return
    run_limited_rusage(GRANDCHILD, 1)
    run_limited_rusage(["true"], 30)
    left = [d for d in os.listdir(own) if d.startswith(f"proclimit-{os.getpid()}-")]
    assert not left, left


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
