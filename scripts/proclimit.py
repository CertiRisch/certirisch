"""Run a command under time and memory limits, and leave nothing behind.

Used by scripts/run_corpus.py, scripts/many_logs.py, scripts/array_timing.py and
scripts/run_tests.py, and as a wrapper:
    python3 scripts/proclimit.py [--secs S] [--rss-mb M] [--sys-mb M | --sys-reserve-mb R] -- CMD...

The command starts in a new session. Its whole session is killed (SIGKILL)
when it exceeds `secs` seconds, when the resident memory of the session
exceeds `rss_mb`, when the system's used memory exceeds `sys_mb` (by default
MemTotal minus a 4 GB reserve, `default_sys_mb`: the machine is shared, so no
absolute system-wide figure), and also
when this wrapper receives SIGTERM/SIGINT or exits. Afterwards every process
of the session must be gone: a survivor (for example a `lean` child of `lake`
that outlived its parent) is killed and reported as an error. Sessions are
found through /proc (Linux), so children reparented to init are still found.
Uses only the Python standard library.

`gate_lock(what)`: load-sensitive scripts (run_tests.py, array_timing.py, run_corpus.py,
run_expcorpus.py, many_logs.py; fullsuite.sh in bash) take the lock of scripts/ci_local.sh
(`$CI_LOCAL_DIR/lock`, default ~/scratch/ci-local/lock), so they wait for a running gate instead of
competing with it, and a gate waits for them (lead, 2026-11-08). Skipped inside CI (CI_LOCAL_OUT
or GITHUB_ACTIONS set: the gate itself, or GitHub's runner) and under a parent that holds it
(RISCH_GATE_LOCK_HELD, set by the holder, so nested scripts do not deadlock).
"""

import argparse
import atexit
import fcntl
import os
import signal
import subprocess
import sys
import time

_live_sessions = set()
GATE_LOCK_HELD = "RISCH_GATE_LOCK_HELD"
_gate_lock_fh = None


def gate_lock(what):
    """Wait for, then hold until exit, scripts/ci_local.sh's lock (see the module docstring).
    Returns the lock path, or None when skipped."""
    global _gate_lock_fh
    if any(os.environ.get(v) for v in ("CI_LOCAL_OUT", "GITHUB_ACTIONS", GATE_LOCK_HELD)):
        return None
    base = os.environ.get("CI_LOCAL_DIR") or os.path.expanduser("~/scratch/ci-local")
    os.makedirs(base, exist_ok=True)
    path = os.path.join(base, "lock")
    fh = open(path, "a")  # close-on-exec: child processes do not hold the lock
    try:
        fcntl.flock(fh, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        print(f"{what}: a local CI run or another measurement holds {path}; waiting",
              file=sys.stderr, flush=True)
        t0 = time.monotonic()
        fcntl.flock(fh, fcntl.LOCK_EX)
        print(f"{what}: got {path} after {time.monotonic() - t0:.0f} s", file=sys.stderr,
              flush=True)
    _gate_lock_fh = fh
    os.environ[GATE_LOCK_HELD] = "1"
    return path


def session_pids(sid):
    """PIDs whose session id is `sid` (from /proc/<pid>/stat)."""
    pids = []
    for name in os.listdir("/proc"):
        if not name.isdigit():
            continue
        try:
            with open(f"/proc/{name}/stat") as fh:
                stat = fh.read()
        except OSError:
            continue
        # the command name may contain spaces; fields after ')' are fixed
        fields = stat.rsplit(")", 1)[1].split()
        if int(fields[3]) == sid:  # field 6 of stat: session id
            pids.append(int(name))
    return pids


def session_rss_mb(sid):
    total = 0
    for pid in session_pids(sid):
        try:
            with open(f"/proc/{pid}/status") as fh:
                for line in fh:
                    if line.startswith("VmRSS:"):
                        total += int(line.split()[1])
        except OSError:
            pass
    return total // 1024


def system_used_mb():
    with open("/proc/meminfo") as fh:
        info = dict(line.split(":", 1) for line in fh)
    kb = lambda key: int(info[key].split()[0])  # noqa: E731
    return (kb("MemTotal") - kb("MemAvailable")) // 1024


SYS_RESERVE_MB = 4096


def total_mb():
    with open("/proc/meminfo") as fh:
        for line in fh:
            if line.startswith("MemTotal:"):
                return int(line.split()[1]) // 1024
    raise RuntimeError("MemTotal not found in /proc/meminfo")


def default_sys_mb(reserve_mb=SYS_RESERVE_MB):
    """System-memory limit: MemTotal minus `reserve_mb` (relative, not absolute)."""
    return total_mb() - reserve_mb


def kill_session(sid, wait_secs=5.0):
    """SIGKILL every process of the session; return the PIDs still alive after
    `wait_secs` (normally none)."""
    deadline = time.monotonic() + wait_secs
    while True:
        pids = session_pids(sid)
        for pid in pids:
            try:
                os.kill(pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
        # zombies are gone once reaped; ignore them
        alive = [p for p in pids if _state(p) not in ("Z", None)]
        if not alive or time.monotonic() > deadline:
            return alive
        time.sleep(0.05)


def _state(pid):
    try:
        with open(f"/proc/{pid}/stat") as fh:
            return fh.read().rsplit(")", 1)[1].split()[0]
    except OSError:
        return None


def _cleanup_all():
    for sid in list(_live_sessions):
        kill_session(sid)
        _live_sessions.discard(sid)


def _on_signal(signum, _frame):
    _cleanup_all()
    sys.exit(128 + signum)


atexit.register(_cleanup_all)
for _sig in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP):
    signal.signal(_sig, _on_signal)


class SurvivorError(RuntimeError):
    pass


def run_limited(cmd, secs, rss_mb=None, cwd=None, sys_mb=None, capture=True):
    """Run cmd. Returns (status, secs, peak_rss_mb, returncode, stdout, stderr);
    status is "ok", "timeout", "memory" or "system-memory". Raises
    SurvivorError if a process of the session cannot be killed."""
    p = subprocess.Popen(cmd, cwd=cwd, stdout=subprocess.PIPE if capture else None,
                         stderr=subprocess.PIPE if capture else None, text=True,
                         start_new_session=True)
    sid = p.pid
    _live_sessions.add(sid)
    t0 = time.monotonic()
    peak, status = 0, "ok"
    out, err, done = "", "", False
    try:
        while p.poll() is None:
            peak = max(peak, session_rss_mb(sid))
            if time.monotonic() - t0 > secs:
                status = "timeout"
            elif rss_mb is not None and peak > rss_mb:
                status = "memory"
            elif sys_mb is not None and system_used_mb() > sys_mb:
                status = "system-memory"
            if status != "ok":
                break
            try:
                out, err = p.communicate(timeout=0.05)
                done = True
            except subprocess.TimeoutExpired:
                pass
    finally:
        # the command's session must not outlive it, whatever happened
        survivors = kill_session(sid)
        _live_sessions.discard(sid)
    if not done:
        try:
            out, err = p.communicate(timeout=5)
        except subprocess.TimeoutExpired:
            p.wait()
    if survivors:
        raise SurvivorError(f"processes survived in session {sid}: {survivors}")
    return (status, time.monotonic() - t0, peak, p.returncode, out or "", err or "")


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--secs", type=float, default=600)
    ap.add_argument("--rss-mb", type=int, default=None)
    ap.add_argument("--sys-mb", type=int, default=None,
                    help="absolute system-memory limit (default: MemTotal minus --sys-reserve-mb)")
    ap.add_argument("--sys-reserve-mb", type=int, default=SYS_RESERVE_MB)
    ap.add_argument("cmd", nargs=argparse.REMAINDER)
    a = ap.parse_args()
    cmd = a.cmd[1:] if a.cmd[:1] == ["--"] else a.cmd
    sys_mb = a.sys_mb if a.sys_mb is not None else default_sys_mb(a.sys_reserve_mb)
    status, secs, peak, rc, _, _ = run_limited(cmd, a.secs, a.rss_mb, sys_mb=sys_mb,
                                              capture=False)
    print(f"proclimit: status={status} rc={rc} secs={secs:.0f} peak_rss_mb={peak} survivors=0",
          file=sys.stderr, flush=True)
    sys.exit(rc if status == "ok" and rc is not None else 124)


if __name__ == "__main__":
    main()
