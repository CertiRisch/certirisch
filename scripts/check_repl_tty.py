#!/usr/bin/env python3
"""ADR 0070 U2r: the REPL restores the terminal on every exit path.

Runs `certirisch` (path given as the argument) under a pseudo-terminal, with the pty as its controlling terminal,
standard input and output, exits it in each way, and checks that the terminal's settings (termios: every flag and
control character) afterwards equal those before. Exit paths: `:quit`, `:q`, Ctrl-D at an empty prompt, Ctrl-C at
the prompt and then Ctrl-D, Ctrl-C during a computation (SIGINT from the terminal), Ctrl-D after an answer. (A closed
terminal has no settings left to restore. A signal that kills the process while a line is being edited, such as
SIGTERM or SIGKILL from outside, cannot be handled by the REPL; `stty sane` repairs the terminal then.)

Negative control: a child that turns echo off and exits (`stty -echo`) is detected as leaving the terminal changed.

Usage: check_repl_tty.py BINARY   (exit 0 if every path restores the settings; 3 if no pty can be opened)
"""
import os
import pty
import select
import signal
import sys
import termios
import time


def run_case(argv, keys, sigint_after=None, close_after=False, timeout=20.0):
    """Spawn argv on a fresh pty, send keys (a list of (delay, bytes)), and return (before, after, output)."""
    master, slave = pty.openpty()
    before = termios.tcgetattr(slave)
    pid = os.fork()
    if pid == 0:
        os.setsid()
        import fcntl
        fcntl.ioctl(slave, termios.TIOCSCTTY, 0)
        os.dup2(slave, 0); os.dup2(slave, 1); os.dup2(slave, 2)
        os.close(master)
        if slave > 2:
            os.close(slave)
        env = dict(os.environ, LANG="C.UTF-8", TERM="xterm-256color", HOME=os.environ.get("TMPDIR", "/tmp"))
        os.execvpe(argv[0], argv, env)
    out = b""

    def drain(t):
        nonlocal out
        end = time.time() + t
        while time.time() < end:
            r, _, _ = select.select([master], [], [], 0.05)
            if r:
                try:
                    out += os.read(master, 65536)
                except OSError:
                    return

    drain(1.0)
    for delay, data in keys:
        os.write(master, data)
        drain(delay)
    if sigint_after is not None:
        drain(sigint_after)
    if close_after:
        os.close(master)
        master = None
    deadline = time.time() + timeout
    status = None
    while time.time() < deadline:
        wpid, st = os.waitpid(pid, os.WNOHANG)
        if wpid:
            status = st
            break
        if master is not None:
            drain(0.1)
        else:
            time.sleep(0.1)
    if status is None:
        os.kill(pid, signal.SIGKILL)
        os.waitpid(pid, 0)
        status = "timeout"
    try:
        after = termios.tcgetattr(slave)
    except termios.error as e:
        after = f"unreadable: {e}"
    os.close(slave)
    if master is not None:
        os.close(master)
    return before, after, out, status


def main():
    if len(sys.argv) != 2:
        print(__doc__)
        return 2
    b = os.path.abspath(sys.argv[1])
    try:
        m, sl = pty.openpty()
        os.close(m); os.close(sl)
    except OSError as e:
        print(f"SKIPPED: no pseudo-terminal available here ({e})")
        return 3
    base = [b, "--no-banner", "--no-history"]
    cases = [
        (":quit", base, [(0.5, b":quit\r")], {}),
        (":q", base, [(0.5, b":q\r")], {}),
        ("Ctrl-D at an empty prompt", base, [(0.5, b"\x04")], {}),
        ("Ctrl-C at the prompt, then Ctrl-D", base, [(0.3, b"x*ex"), (0.3, b"\x03"), (0.5, b"\x04")], {}),
        ("an answer, then :q", base, [(1.0, b"x*exp(x)\r"), (0.5, b":q\r")], {}),
        # an integral that takes several seconds; Ctrl-C arrives while it runs (the terminal is in its normal mode
        # then, so the terminal sends SIGINT and the process ends)
        ("Ctrl-C during a computation", base, [(1.0, b"1/(x^20+x+1)\r"), (0.3, b"\x03")], {"timeout": 20.0}),
        ("Ctrl-D after a computation", base, [(1.0, b"1/(x^2-1)\r"), (0.5, b"\x04")], {}),
    ]
    bad = 0
    for name, argv, keys, kw in cases:
        before, after, out, status = run_case(argv, keys, **kw)
        ok = before == after
        print(f"{'ok  ' if ok else 'FAIL'} {name} (exit status {status})")
        if not ok:
            bad += 1
            for i, (x, y) in enumerate(zip(before, after)):
                if x != y:
                    print(f"     termios field {i}: before {x!r}, after {y!r}")
    # negative control: a program that leaves echo off must be caught
    before, after, _, _ = run_case(["/bin/sh", "-c", "stty -echo"], [])
    if before == after:
        print("FAIL negative control: 'stty -echo' was not detected")
        bad += 1
    else:
        print("ok   negative control: 'stty -echo' detected")
    print("terminal restored on every exit path" if bad == 0 else f"{bad} failure(s)")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
