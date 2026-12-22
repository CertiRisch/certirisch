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

`gate_lock(what, take=False)`: the corpus runners' correctness mode (`--no-lock`; lead,
2026-11-11, CLAUDE.md rule 12): corpus and correctness runs never take the gate lock, only timing
measurements do. It prints that the lock is not taken and that the run's times are not
measurements, and returns at once. `pop_no_lock()` reads `--no-lock` for scripts without argparse.
`RISCH_GATE_LOCK_PROBE=1` (scripts/test_gate_lock.py only): `gate_lock` prints its decision and
exits 0 right after it, so the self-test checks each runner's decision without running a corpus.

CPU time (`run_limited_rusage`'s 7th value; lead, 2026-12-07): where cgroup v2 is writable (the
host: our own systemd scope), each run gets a child cgroup of this process's cgroup, and the value is
that cgroup's `cpu.stat` usage, which counts every process of the run, killed or not. A child
cgroup stays inside its parent, so every memory limit of the caller's scope still applies. Elsewhere
(e.g. a container with /sys/fs/cgroup read-only) it is os.wait4's figure for a run that ended by
itself, and None for a killed run: on a kill, `lake` dies before reaping `lean`, so wait4 would give
`lake`'s own CPU, about 1 s, for a run that worked for minutes (ADR 0060 §11ay).

`wait_for_memory(what)` (lead, 2026-11-18): the memory wait, the twin of
scripts/ci_local/mem_wait.sh (same settings, same messages). `gate_lock` calls it once the lock is
taken, and in correctness mode (`--no-lock`) after its message, so no long run starts into a
squeeze; it is skipped where gate_lock skips the lock (inside CI, and under a holder,
RISCH_GATE_LOCK_HELD: the holder has waited), and after the probe (RISCH_GATE_LOCK_PROBE exits
first). Threshold: RISCH_MEM_WAIT_GB if set (0 turns it off), else min(40 GB, MemTotal/3); gives
up after RISCH_MEM_WAIT_MAX seconds (default 14400) with exit status 1, nothing started; a
malformed setting exits 2; an unreadable or malformed meminfo is a warning and no wait.
RISCH_MEMINFO and RISCH_MEM_WAIT_POLL (default 30 s) are for the self-test.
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


def _probe(what, decision):
    """RISCH_GATE_LOCK_PROBE=1 (scripts/test_gate_lock.py): report the decision and stop here."""
    if os.environ.get("RISCH_GATE_LOCK_PROBE") == "1":
        print(f"{what}: gate lock {decision} (probe)", flush=True)
        sys.exit(0)


def pop_no_lock(argv=None):
    """Remove `--no-lock` from argv (default sys.argv) and return whether it was there; for the
    runners without argparse."""
    argv = sys.argv if argv is None else argv
    found = "--no-lock" in argv[1:]
    argv[1:] = [a for a in argv[1:] if a != "--no-lock"]
    return found


def _meminfo_kb(path):
    """(MemTotal, MemAvailable) in kB from `path`, or None if unreadable or malformed."""
    try:
        vals = {}
        with open(path) as fh:
            for line in fh:
                k, _, rest = line.partition(":")
                if k in ("MemTotal", "MemAvailable"):
                    vals[k] = int(rest.split()[0])
        t, a = vals["MemTotal"], vals["MemAvailable"]
        return (t, a) if t > 0 and a >= 0 else None
    except (OSError, KeyError, ValueError, IndexError):
        return None


def mem_wait_threshold_kb(total_kb, gb=None):
    """RISCH_MEM_WAIT_GB (`gb`) in kB if given, else min(40 GB, MemTotal/3)."""
    if gb is not None:
        return int(gb * 1048576)
    return int(min(40 * 1048576, total_kb / 3))


def wait_for_memory(what):
    """Wait while MemAvailable is below the threshold (see the module docstring)."""
    def num(name, default):
        v = os.environ.get(name)
        if v is None or v == "":
            return default
        try:
            x = float(v)
        except ValueError:
            x = -1
        if x < 0:
            print(f"{what}: bad {name}={v}", file=sys.stderr, flush=True)
            sys.exit(2)
        return x
    gb = num("RISCH_MEM_WAIT_GB", None)
    mx = num("RISCH_MEM_WAIT_MAX", 14400)
    poll = num("RISCH_MEM_WAIT_POLL", 30)
    path = os.environ.get("RISCH_MEMINFO") or "/proc/meminfo"
    t0, said = time.monotonic(), None
    while True:
        m = _meminfo_kb(path)
        if m is None:
            print(f"{what}: WARNING: cannot read MemTotal/MemAvailable from {path}; not waiting "
                  f"for memory", file=sys.stderr, flush=True)
            return
        thr = mem_wait_threshold_kb(m[0], gb)
        if thr == 0 or m[1] >= thr:
            if said is not None:
                print(f"{what}: MemAvailable {m[1] / 1048576:.1f} GB after "
                      f"{time.monotonic() - t0:.0f} s of waiting; starting", file=sys.stderr,
                      flush=True)
            return
        if time.monotonic() - t0 >= mx:
            print(f"{what}: MemAvailable still below the threshold after "
                  f"{time.monotonic() - t0:.0f} s (RISCH_MEM_WAIT_MAX={mx:g}); giving up, nothing "
                  f"started", file=sys.stderr, flush=True)
            sys.exit(1)
        if said is None or time.monotonic() - said >= 300:
            print(f"{what}: waiting: MemAvailable {m[1] / 1048576:.1f} GB < {thr / 1048576:.1f} GB "
                  f"(another workload?); checking every {poll:g} s, giving up after {mx:g} s",
                  file=sys.stderr, flush=True)
            said = time.monotonic()
        time.sleep(poll)


def gate_lock(what, take=True):
    """Wait for, then hold until exit, scripts/ci_local.sh's lock (see the module docstring).
    Returns the lock path, or None when skipped. take=False: correctness mode (`--no-lock`), the
    lock is not taken."""
    global _gate_lock_fh
    base = os.environ.get("CI_LOCAL_DIR") or os.path.expanduser("~/scratch/ci-local")
    path = os.path.join(base, "lock")
    if not take:
        print(f"{what}: --no-lock (correctness mode): not taking {path}; the times in this run are "
              f"not measurements (CLAUDE.md rule 12)", file=sys.stderr, flush=True)
        _probe(what, "not taken")
        if not any(os.environ.get(v) for v in ("CI_LOCAL_OUT", "GITHUB_ACTIONS", GATE_LOCK_HELD)):
            wait_for_memory(what)
        return None
    if any(os.environ.get(v) for v in ("CI_LOCAL_OUT", "GITHUB_ACTIONS", GATE_LOCK_HELD)):
        _probe(what, "skipped")
        return None
    os.makedirs(base, exist_ok=True)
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
    _probe(what, "taken")
    wait_for_memory(what)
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


class _RusagePopen(subprocess.Popen):
    """Popen that reaps with os.wait4 and keeps the child's resource usage (`rusage`): user and
    system CPU of the child and of the descendants it waited for (`lake` waits for `lean`)."""
    rusage = None

    def _try_wait(self, wait_flags):  # subprocess.Popen's reaping hook (os.waitpid there)
        try:
            pid, sts, ru = os.wait4(self.pid, wait_flags)
        except ChildProcessError:
            return (self.pid, 0)
        if pid == self.pid:
            self.rusage = ru
        return (pid, sts)

    def poll(self):
        """poll() that also reaps through `_try_wait` (os.wait4). CPython's poll()
        (`_internal_poll`) calls os.waitpid directly, not `_try_wait`, so a child that exited
        between run_limited_rusage's `communicate` slices was reaped by the loop's poll() with its
        rusage lost: CPU time None for a normal run (gate record f2cd96a9, 2026-11-29). Same
        locking and ECHILD handling as `wait` (`_try_wait` returns status 0 on ECHILD)."""
        if self.returncode is None and self._waitpid_lock.acquire(False):
            try:
                if self.returncode is None:
                    pid, sts = self._try_wait(os.WNOHANG)
                    if pid == self.pid:
                        self._handle_exitstatus(sts)
            finally:
                self._waitpid_lock.release()
        return self.returncode


_cg_seq = 0
_cg_ok = None   # None: not probed yet


def _own_cgroup():
    """This process's cgroup v2 directory, or None (not cgroup v2 only)."""
    try:
        with open("/proc/self/cgroup") as fh:
            lines = fh.read().split("\n")
    except OSError:
        return None
    for line in lines:
        if line.startswith("0::"):
            d = "/sys/fs/cgroup" + line[3:]
            return d if os.path.isfile(os.path.join(d, "cpu.stat")) else None
    return None


def _cg_wrap(cg, cmd):
    """cmd, moved into cgroup `cg` before it starts (exec: same pid, same session)."""
    return ["sh", "-c", 'echo $$ > "$0/cgroup.procs" || exit 125; exec "$@"', cg, *cmd]


def _cg_usage(cg):
    try:
        with open(os.path.join(cg, "cpu.stat")) as fh:
            for line in fh:
                if line.startswith("usage_usec "):
                    return int(line.split()[1]) / 1e6
    except (OSError, ValueError):
        pass
    return None


def _cg_remove(cg, wait_secs=2.0):
    deadline = time.monotonic() + wait_secs
    while True:
        try:
            os.rmdir(cg)
            return
        except FileNotFoundError:
            return
        except OSError:
            if time.monotonic() > deadline:
                return  # an empty directory left behind; harmless
            time.sleep(0.05)


def _cg_new():
    """A fresh child cgroup for one run, or None where cgroup accounting is unavailable. The first
    call probes once: create a child, move a `true` into it; any failure turns accounting off."""
    global _cg_seq, _cg_ok
    if _cg_ok is False or os.environ.get("RISCH_CPU_CGROUP") == "0":
        return None
    own = _own_cgroup()
    if own is None:
        _cg_ok = False
        return None
    _cg_seq += 1
    cg = os.path.join(own, f"proclimit-{os.getpid()}-{_cg_seq}")
    try:
        os.mkdir(cg)
    except OSError:
        _cg_ok = False
        return None
    if _cg_ok is None:
        try:
            ok = subprocess.run(_cg_wrap(cg, ["true"]), stdout=subprocess.DEVNULL,
                                stderr=subprocess.DEVNULL).returncode == 0
        except OSError:
            ok = False
        _cg_ok = ok
        if not ok:
            _cg_remove(cg)
            return None
    return cg


def run_limited(cmd, secs, rss_mb=None, cwd=None, sys_mb=None, capture=True):
    """Run cmd. Returns (status, secs, peak_rss_mb, returncode, stdout, stderr);
    status is "ok", "timeout", "memory" or "system-memory". Raises
    SurvivorError if a process of the session cannot be killed."""
    return run_limited_rusage(cmd, secs, rss_mb, cwd, sys_mb, capture)[:6]


def run_limited_rusage(cmd, secs, rss_mb=None, cwd=None, sys_mb=None, capture=True):
    """As run_limited, plus a 7th value: the CPU seconds (user + system) of the run. With cgroup
    accounting (module docstring), every process of the run, killed or not; otherwise os.wait4's
    figure (cmd and the descendants it waited for) for a run that ended by itself, and None for a
    killed one. Recorded only; no limit uses it (lead, 2026-11-15: CPU-time limits step 1,
    measurement)."""
    shown = " ".join(map(str, cmd))
    cg = _cg_new()
    if cg is not None:
        cmd = _cg_wrap(cg, cmd)
    p = _RusagePopen(cmd, cwd=cwd, stdout=subprocess.PIPE if capture else None,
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
    if status in ("memory", "system-memory"):  # loud (lead, 2026-12-07): never just empty output
        what = (f"memory cap {rss_mb} MB reached (peak {peak} MB)" if status == "memory"
                else f"system memory limit {sys_mb} MB reached (session peak {peak} MB)")
        print(f"KILLED: {what}: {shown}",
              file=sys.stderr, flush=True)
    if cg is not None:
        cpu = _cg_usage(cg)
        _cg_remove(cg)
    elif status != "ok":
        cpu = None  # wait4 lost the CPU of every process the killed `lake` had not reaped
    else:
        cpu = p.rusage.ru_utime + p.rusage.ru_stime if p.rusage is not None else None
    return (status, time.monotonic() - t0, peak, p.returncode, out or "", err or "", cpu)


LEAN_RSS_MB = 16384      # every Lean compile's memory cap (CLAUDE.md rule 18; lead, 2026-11-21)
LEAN_SECS = 4 * 3600     # run_lean's time limit when the caller sets none


# The exit status of a script stopped by an uncaught LeanCapError (the lead, 2026-12-21): not 1, which drivers of
# negative controls read as "rejected", and not 2 (usage and harness errors).
LEAN_CAP_EXIT = 3


def killed_by_signal(rc):
    """The signal that ended a run, from its exit status, or None (the lead, 2026-12-21). A process killed by a
    signal shows as a negative return code (Popen), and as 128 + n through a shell or `lake env lean` (lake reports
    its killed child as 137 for SIGKILL). Lean exits 0 or 1 by itself, so neither form is a compile result."""
    if rc is None:
        return None
    if rc < 0:
        return -rc
    if 128 < rc <= 128 + 64:
        return rc - 128
    return None


class LeanCapError(SystemExit):
    """A capped Lean run stopped at its memory cap (or the system-memory limit, or the time limit
    when the caller set none), or was killed by a signal from outside (a cgroup's OOM killer, as the
    CI container's memory cap; the lead, 2026-12-21). It is never a result: callers do not catch it,
    so the run stops. A SystemExit with status LEAN_CAP_EXIT (3), so `except Exception` does not
    swallow it and an uncaught one cannot exit 1, which negative-control drivers read as "rejected";
    the message goes to stderr when it is raised."""

    def __init__(self, msg):
        self.msg = msg
        print(f"LeanCapError: {msg}", file=sys.stderr, flush=True)
        super().__init__(LEAN_CAP_EXIT)

    def __str__(self):
        return self.msg


def run_lean(cmd, cwd=None, timeout=None, rss_mb=LEAN_RSS_MB, capture=True):
    """`subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=timeout)` for a command
    that runs Lean (`lake env lean F`, `lake exe ...`), under a memory cap (lead, 2026-11-21: no path
    runs Lean uncapped). Returns a `subprocess.CompletedProcess` (stdout and stderr are "" when
    `capture` is False). Over `rss_mb` (the session's summed RSS) or the system-memory limit it
    raises LeanCapError, so a memory stop is never read as a compile error (a negative control's
    expected failure, a caught mutant); so does a run killed by a signal from outside (exit status
    negative or 128 + n, `killed_by_signal`: a cgroup's OOM killer; the lead, 2026-12-21). With `timeout`, a timeout raises subprocess.TimeoutExpired as
    subprocess.run does; without one, LEAN_SECS applies and its timeout is a LeanCapError.
    The command runs in its own session: a caller killed with SIGTERM/SIGINT/SIGHUP kills it too
    (the handlers below); after SIGKILL it would outlive the caller, so supervisors send SIGTERM
    first (run_selftests.py)."""
    secs = timeout if timeout is not None else LEAN_SECS
    status, took, peak, rc, out, err = run_limited(cmd, secs, rss_mb, cwd=cwd,
                                                   sys_mb=default_sys_mb(), capture=capture)
    if status == "timeout" and timeout is not None:
        raise subprocess.TimeoutExpired(cmd, timeout, out, err)
    if status != "ok":
        raise LeanCapError(f"{' '.join(map(str, cmd))}: stopped, status {status} "
                           f"(cap {rss_mb} MB, peak {peak} MB, {took:.0f} s)")
    sig = killed_by_signal(rc)
    if sig is not None:  # killed from outside (an OOM killer): never a compile result (the lead, 2026-12-21)
        raise LeanCapError(f"{' '.join(map(str, cmd))}: killed by signal {sig} (exit {rc}; peak {peak} MB, "
                           f"{took:.0f} s): not a compile result")
    return subprocess.CompletedProcess(cmd, rc, out, err)


# `lake build` runs many lean processes that map the same oleans, so a summed-RSS cap would
# over-count; it runs in a systemd user scope instead, whose cgroup limit counts each page once
# (CLAUDE.md rule 18: a full build peaked at 7.3 GB; OOMPolicy=continue, so a lean over the cap is
# killed and lake reports the failed file). Host only: inside the CI container, the container's
# own memory cap (scripts/ci_local.sh, CI_LOCAL_MEM) is the build's cap.
# The scope is scripts/capped.sh's (the same systemd-run flags), which prints "KILLED: memory cap ..."
# when the cap kills a process (lead, 2026-12-07).
CAPPED_SH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "capped.sh")


def lake_build_scope(mem_mb=LEAN_RSS_MB):
    return [CAPPED_SH, str(mem_mb), "--"]


LAKE_BUILD_SCOPE = lake_build_scope()


def run_lake_build(args, cwd=None, timeout=None, mem_mb=LEAN_RSS_MB):
    """`subprocess.run(["lake", "build", *args], cwd=cwd, capture_output=True, text=True)` inside
    `lake_build_scope(mem_mb)`, under `timeout` seconds (LEAN_SECS when None; a timeout is exit 124,
    as with timeout(1)). A lean killed at the cap makes the build fail (exit status nonzero)."""
    secs = timeout if timeout is not None else LEAN_SECS
    cmd = lake_build_scope(mem_mb) + ["timeout", str(int(secs)), "lake", "build", *args]
    return subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)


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
