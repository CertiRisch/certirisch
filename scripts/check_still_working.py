#!/usr/bin/env python3
"""ADR 0070 UR: the "Still working…" notice, Ctrl-C and the time limit of a one-shot run.

The lead (2026-12-17): on a terminal, a quiet "Still working… (Ctrl-C to stop)" after about 3 s, cleared when the
answer prints; Ctrl-C stops the child cleanly and leaves the terminal as it was; the time-limit answer for runs that
reach the limit; **the notice never appears in --json or non-terminal output**.

Cases (BINARY is the built certirisch):
  pipe-text, pipe-json   output captured (not a terminal), a slow input under --time-limit 5: no notice; the
                         time-limit answer; exit 2
  tty-text               on a pseudo-terminal, the same: the notice appears, is cleared ("\\r\\x1b[2K") before the
                         answer, and the terminal settings are unchanged
  tty-json               on a pseudo-terminal with --json: no notice
  tty-fast               on a pseudo-terminal, a fast input: no notice
  tty-ctrl-c             Ctrl-C after 4 s: "Stopped.", exit 130, no child left running, terminal settings unchanged
Negative control: a command that prints the notice to captured output is reported as a failure.

Usage: check_still_working.py BINARY   (exit 0: all pass; 1: a failure; 3: no pseudo-terminal)
"""
import os
import pty
import select
import subprocess
import sys
import termios
import time

NOTICE = "Still working"
SLOW = ("((-39)*x^0 + (-38)*x^1 + (96)*x^2 + (40)*x^3 + (-53)*x^4 + (-38)*x^5 + (7)*x^6 + (6)*x^7)/((-5)*x^0 + "
        "(-10)*x^1 + (11)*x^2 + (42)*x^3 + (23)*x^4 + (-8)*x^5 + (-10)*x^6 + (1)*x^8)")
FAST = "x^2"


def pipe_case(argv):
    p = subprocess.run(argv, capture_output=True, text=True, timeout=60)
    return p.returncode, p.stdout + p.stderr


def check_pipe(name, argv, want_rc=2, want=("Not answered (time limit)", '"time limit"')):
    rc, out = pipe_case(argv)
    errs = []
    if NOTICE in out:
        errs.append("the notice appears in non-terminal output")
    if rc != want_rc:
        errs.append(f"exit {rc}, expected {want_rc}")
    if not any(w in out for w in want):
        errs.append("no time-limit answer")
    return name, errs, out


def pty_case(argv, ctrl_c_after=None, timeout=40.0):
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
        env = dict(os.environ, LANG="C.UTF-8", TERM="xterm-256color")
        env.pop("NO_COLOR", None)
        os.execvpe(argv[0], argv, env)
    out = b""
    t0 = time.time()
    sent = False
    status = None
    while time.time() - t0 < timeout:
        if ctrl_c_after is not None and not sent and time.time() - t0 >= ctrl_c_after:
            os.write(master, b"\x03")
            sent = True
        r, _, _ = select.select([master], [], [], 0.1)
        if r:
            try:
                chunk = os.read(master, 65536)
            except OSError:
                chunk = b""
            out += chunk
        done, st = os.waitpid(pid, os.WNOHANG)
        if done:
            status = st
            break
    if status is None:
        os.kill(pid, 9)
        os.waitpid(pid, 0)
    # drain
    while True:
        r, _, _ = select.select([master], [], [], 0.2)
        if not r:
            break
        try:
            chunk = os.read(master, 65536)
        except OSError:
            break
        if not chunk:
            break
        out += chunk
    after = termios.tcgetattr(slave)
    os.close(master); os.close(slave)
    rc = None if status is None else (os.waitstatus_to_exitcode(status))
    return rc, out.decode("utf-8", "replace"), before == after


def children_left(marker):
    """Processes whose command line contains `marker` and --internal-child (a child left running)."""
    left = []
    for d in os.listdir("/proc"):
        if not d.isdigit():
            continue
        try:
            with open(f"/proc/{d}/cmdline", "rb") as f:
                cl = f.read().replace(b"\0", b" ").decode("utf-8", "replace")
        except OSError:
            continue
        if marker in cl and "--internal-child" in cl:
            left.append(d)
    return left


def main():
    if len(sys.argv) != 2:
        print(__doc__); return 64
    b = sys.argv[1]
    results = []
    results.append(check_pipe("pipe-text", [b, "--time-limit", "5", SLOW]))
    results.append(check_pipe("pipe-json", [b, "--time-limit", "5", "--json", SLOW]))
    hp = subprocess.run([b, "--help"], capture_output=True, text=True, timeout=30)
    results.append(("help-default", [] if "default 60" in hp.stdout else ["--help does not state the 60 s default"],
                    hp.stdout[-300:]))
    try:
        pty.openpty()
    except OSError:
        for name, errs, out in results:
            print(("FAIL " + name + ": " + "; ".join(errs)) if errs else ("ok   " + name))
        if any(errs for _, errs, _ in results):
            return 1
        print("SKIPPED: no pseudo-terminal (the captured-output cases passed)"); return 3

    rc, out, same = pty_case([b, "--time-limit", "6", SLOW])
    errs = []
    i, j, k = out.find(NOTICE), out.find("\r\x1b[2K"), out.find("Not answered (time limit)")
    if i < 0: errs.append("no notice on the terminal")
    if not (0 <= i < j < k): errs.append("the notice is not cleared before the answer")
    if rc != 2: errs.append(f"exit {rc}, expected 2")
    if not same: errs.append("terminal settings changed")
    results.append(("tty-text", errs, out))

    rc, out, same = pty_case([b, "--time-limit", "5", "--json", SLOW])
    errs = (["the notice appears with --json"] if NOTICE in out else []) + ([] if rc == 2 else [f"exit {rc}"])
    results.append(("tty-json", errs, out))

    rc, out, same = pty_case([b, FAST])
    errs = (["the notice appears on a fast input"] if NOTICE in out else []) + ([] if rc == 0 else [f"exit {rc}"])
    results.append(("tty-fast", errs, out))

    marker = SLOW + " " * 7  # a command line no other run has
    rc, out, same = pty_case([b, "--time-limit", "30", marker], ctrl_c_after=4.0)
    time.sleep(0.5)
    errs = []
    if "Stopped." not in out: errs.append("no 'Stopped.' line")
    if rc != 130: errs.append(f"exit {rc}, expected 130")
    if not same: errs.append("terminal settings changed")
    left = children_left(marker)
    if left: errs.append(f"child process left running: {left}")
    results.append(("tty-ctrl-c", errs, out))

    # negative control: a command that prints the notice to captured output must fail check_pipe
    name, cerrs, _ = check_pipe("control", ["sh", "-c", "printf 'Still working… (Ctrl-C to stop)\\nNot answered (time limit)\\n'; exit 2"])
    control_ok = any("non-terminal" in e for e in cerrs)

    bad = 0
    for name, errs, out in results:
        if errs:
            bad += 1
            print(f"FAIL {name}: {'; '.join(errs)}\n  output: {out[:400]!r}")
        else:
            print(f"ok   {name}")
    print(("ok   negative control caught" if control_ok else "FAIL negative control not caught"))
    return 0 if bad == 0 and control_ok else 1


if __name__ == "__main__":
    sys.exit(main())
