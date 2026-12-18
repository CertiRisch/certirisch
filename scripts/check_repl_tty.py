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


import tempfile

# a home whose config directory already records the first launch (so the default banner is the avatar)
SEEN_HOME = tempfile.mkdtemp(prefix="certirisch-tty-")
os.makedirs(os.path.join(SEEN_HOME, ".config", "certirisch"), exist_ok=True)
open(os.path.join(SEEN_HOME, ".config", "certirisch", "launched"), "w").close()


def banner_case(binary, answer, delay=0.0, full=False, cell=(20, 10), chunks=False, pixels=False, home=None,
                variant=None, cols=160):
    """Start the REPL as foot would see it (TERM=foot, 160 columns), answer its cell-size query with a 20x10
    pixel cell if `answer`, quit, and return (output, settings unchanged?)."""
    import fcntl, struct
    master, slave = pty.openpty()
    # the window size; with `pixels`, the pixel fields too (as foot fills them: 160 columns x 10 px, 47 rows x 20 px)
    fcntl.ioctl(slave, termios.TIOCSWINSZ,
                struct.pack("HHHH", 47, cols, cols * cell[1] if pixels else 0, 47 * cell[0] if pixels else 0))
    before = termios.tcgetattr(slave)
    pid = os.fork()
    if pid == 0:
        os.setsid()
        fcntl.ioctl(slave, termios.TIOCSCTTY, 0)
        os.dup2(slave, 0); os.dup2(slave, 1); os.dup2(slave, 2)
        os.close(master)
        env = dict(os.environ, LANG="C.UTF-8", TERM="foot", HOME=home or SEEN_HOME)
        env.pop("XDG_CONFIG_HOME", None)
        env.pop("TMUX", None); env.pop("COLORTERM", None)
        if full:
            env["CERTIRISCH_BANNER"] = "full"
        elif variant:
            env["CERTIRISCH_BANNER"] = variant
        else:
            env.pop("CERTIRISCH_BANNER", None)
        os.execvpe(binary, [binary, "--no-history"], env)
    out = b""
    answered = False
    end = time.time() + 6
    sent_quit = False
    while time.time() < end:
        r, _, _ = select.select([master], [], [], 0.05)
        if r:
            try:
                out += os.read(master, 65536)
            except OSError:
                break
        if answer and not answered and b"\x1b[16t" in out:
            if delay:
                time.sleep(delay)
            reply = f"\x1b[6;{cell[0]};{cell[1]}t".encode()
            if chunks:
                # the reply in three pieces, as a terminal may send it
                for part in (reply[:3], reply[3:7], reply[7:]):
                    os.write(master, part)
                    time.sleep(0.05)
            else:
                os.write(master, reply)
            answered = True
        if not sent_quit and out.rstrip().endswith("∫".encode()):
            os.write(master, b":q\r")
            sent_quit = True
        wpid, _ = os.waitpid(pid, os.WNOHANG)
        if wpid:
            break
    else:
        os.kill(pid, signal.SIGKILL)
        os.waitpid(pid, 0)
    try:
        after = termios.tcgetattr(slave)
    except termios.error:
        after = None
    os.close(slave); os.close(master)
    return out, before == after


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
        # then, so the terminal sends SIGINT). Since UR the entry runs in a child process: Ctrl-C stops the entry,
        # "Stopped." is printed and the loop goes on, so Ctrl-D then leaves (the lead, 2026-12-17)
        ("Ctrl-C during a computation", base, [(1.0, b"1/(x^20+x+1)\r"), (0.3, b"\x03"), (1.0, b"\x04")],
         {"timeout": 20.0, "expect": b"Stopped."}),
        ("Ctrl-D after a computation", base, [(1.0, b"1/(x^2-1)\r"), (0.5, b"\x04")], {}),
    ]
    bad = 0
    for name, argv, keys, kw in cases:
        expect = kw.pop("expect", None)
        before, after, out, status = run_case(argv, keys, **kw)
        ok = before == after and (expect is None or expect in out)
        print(f"{'ok  ' if ok else 'FAIL'} {name} (exit status {status})" +
              ("" if expect is None or expect in out else f": {expect!r} not printed"))
        if not ok:
            bad += 1
            for i, (x, y) in enumerate(zip(before, after)):
                if x != y:
                    print(f"     termios field {i}: before {x!r}, after {y!r}")
    # the banner beside a sixel image (foot): reserved rows, cursor saved, image, cursor restored, text at the
    # column right of the image (2-column margin + 160 px / 10 px = 16 columns + 2-column gap); and stacked when the terminal does not answer
    out, same = banner_case(b, True)
    side = b"\x1b7" in out and b"\x1b8" in out and b"\x1b[28C" in out and b"\x1bP" in out
    print(f"{'ok  ' if side and same else 'FAIL'} sixel banner beside the image with a cell-size reply (settings unchanged: {same})")
    bad += 0 if side and same else 1
    # the full logo (CERTIRISCH_BANNER=full): beside the text too, and its own image
    out_full, same = banner_case(b, True, full=True)
    side = b"\x1b7" in out_full and b"\x1b8" in out_full and b"\x1b[28C" in out_full and b"\x1bP" in out_full
    differs = out_full.split(b"\x1bP")[1][:2000] != out.split(b"\x1bP")[1][:2000]
    print(f"{'ok  ' if side and same and differs else 'FAIL'} full-logo sixel banner beside the image (its own image: {differs})")
    bad += 0 if side and same and differs else 1
    # a slow reply (300 ms, a busy machine) still gives the side-by-side banner
    out, same = banner_case(b, True, delay=0.3)
    side = b"\x1b[28C" in out and b"\x1bP" in out
    print(f"{'ok  ' if side and same else 'FAIL'} sixel banner beside the image with a 300 ms reply")
    bad += 0 if side and same else 1
    # HiDPI: the sixel's height follows the cell height
    # exactly 12 rows: the image is scaled and encoded at 12 x the cell height (the lead, 2026-12-16)
    for cell, px in [((36, 18), 432), ((40, 20), 480), ((60, 30), 720), ((80, 40), 960), ((14, 7), 168)]:
        o, same = banner_case(b, True, cell=cell)
        hdr = f'"1;1;{px};{px}'.encode()
        rows = -(-px // cell[0]); cols = -(-px // cell[1])
        ok = hdr in o and f"\x1b[{2 + cols + 2}C".encode() in o and same
        print(f"{'ok  ' if ok else 'FAIL'} sixel {px} px for a {cell[0]}x{cell[1]} cell ({rows} rows, text at column {2 + cols + 2})")
        bad += 0 if ok else 1
    # the reply in chunks (the lead's report: foot's reply was cut to its last byte), and the window's pixel fields
    # without any reply
    o, same = banner_case(b, True, chunks=True)
    ok = b"\x1b[28C" in o and same
    print(f"{'ok  ' if ok else 'FAIL'} sixel banner beside the image with the reply in three chunks")
    bad += 0 if ok else 1
    o, same = banner_case(b, False, pixels=True)
    ok = b"\x1b[28C" in o and b"\x1b[16t" not in o and same
    print(f"{'ok  ' if ok else 'FAIL'} sixel banner beside the image from the window's pixel size (no query sent)")
    bad += 0 if ok else 1
    # the full logo on the very first launch only (recorded in the config directory); CERTIRISCH_BANNER overrides
    def sixel_of(o):
        i = o.find(b"\x1bP"); j = o.find(b"\x1b\\", i)
        return o[i:j]
    avatar_img = sixel_of(banner_case(b, True)[0])
    full_img = sixel_of(banner_case(b, True, full=True)[0])
    fresh = tempfile.mkdtemp(prefix="certirisch-tty-")
    first = sixel_of(banner_case(b, True, home=fresh)[0])
    second = sixel_of(banner_case(b, True, home=fresh)[0])
    marker = os.path.exists(os.path.join(fresh, ".config", "certirisch", "launched"))
    ok = first == full_img and second == avatar_img and marker and full_img != avatar_img
    print(f"{'ok  ' if ok else 'FAIL'} the full logo on the first launch, then the avatar (marker written: {marker})")
    bad += 0 if ok else 1
    fresh2 = tempfile.mkdtemp(prefix="certirisch-tty-")
    ok = sixel_of(banner_case(b, True, home=fresh2, variant="avatar")[0]) == avatar_img
    print(f"{'ok  ' if ok else 'FAIL'} CERTIRISCH_BANNER=avatar overrides the first launch")
    bad += 0 if ok else 1
    # never wrapped (the lead, 2026-12-16): the actual width decides; the image shrinks to fit, else the banner stacks
    o, same = banner_case(b, True, cell=(36, 16), cols=102)
    whole = b"CertiRisch" in o and b"Mathlib v4.35.0" in o and b"proves none is elementary," in o
    ok = whole and b"\x1b[31C" in o and b'"1;1;432;432' in o and same
    print(f"{'ok  ' if ok else 'FAIL'} 102 columns, 36x16 cells: 12 rows beside the text, lines unbroken")
    bad += 0 if ok else 1
    o, same = banner_case(b, True, cell=(20, 10), cols=72)
    # the longest line is 52 columns: 2 + image + 2 + 52 <= 72 allows 16 image columns = 8 rows of 20 px (160 px)
    ok = b'"1;1;160;160' in o and b"\x1b[20C" in o and same
    print(f"{'ok  ' if ok else 'FAIL'} 72 columns: the image shrinks to 8 rows to fit beside the text")
    bad += 0 if ok else 1
    o, same = banner_case(b, True, cell=(20, 10), cols=60)
    ok = b"\x1b7" not in o and b"\x1bP" in o and same
    print(f"{'ok  ' if ok else 'FAIL'} 60 columns: stacked (nothing fits beside)")
    bad += 0 if ok else 1
    out, same = banner_case(b, False)
    stacked = b"\x1bP" in out and b"\x1b[28C" not in out
    print(f"{'ok  ' if stacked and same else 'FAIL'} sixel banner stacked without a reply (settings unchanged: {same})")
    bad += 0 if stacked and same else 1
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
