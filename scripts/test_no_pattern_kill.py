"""Self-test of scripts/hooks/no_pattern_kill.py (run: python3 scripts/test_no_pattern_kill.py).

Feeds the hook the JSON Claude Code sends for a Bash call and checks its exit code: 2 (blocked,
with rule 11 cited on stderr) for every pattern kill below, 0 for kills by PID and for commands
that only mention the words. Malformed input must also give 2 (the hook fails closed).
R5 (rule 13; lead, 2026-11-15): 2 with rule 13 cited for each git checkout/switch to another
commit in BLOCK_R5, 0 for the new-branch and restore forms and the alternatives in ALLOW_R5.
R6 (rule 11's waiters; the lead, 2026-12-03): 2 with R6 cited for each loop on `pgrep -f` in BLOCK_R6,
0 for rule 11's PID waiter and the other loops in ALLOW_R6.
The refusal names the copy that ran (lead, 2026-11-15): the repository's script says
"project-level hook" and its path; a copy under a `.claude/hooks/` directory says "user-level hook"
and its path (for R1, R5 and the fail-closed message).
"""

import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HOOK = Path(__file__).resolve().parent / "hooks" / "no_pattern_kill.py"

BLOCK = [
    "pkill -f run_tests",
    "pkill python3",
    "killall lean",
    "sudo pkill -f lake",
    "/usr/bin/pkill -f foo",
    "timeout 5 killall -9 lean",
    "env FOO=1 pkill foo",
    "pgrep -f foo | xargs kill",
    "pgrep -f foo | xargs -r kill -9",
    "kill $(pgrep -f foo)",
    "kill -9 `pgrep lake`",
    # the 2026-11-11 slip, verbatim in shape: PIDs from pgrep -f in a loop, then kill
    'for p in $(pgrep -f "rcheck/time_selftests.sh"); do kill $p; done',
    'pgrep -f x | while read p; do kill "$p"; done',
    "ps aux | grep lean | awk '{print $2}' | xargs kill",
    "kill $(ps -eo pid,args | grep run_tests | awk '{print $1}')",
    "kill $(pidof lean)",
    'bash -c "pkill -f foo"',
    "sh -c 'killall lean'",
    "eval 'pkill -f foo'",
    "cd /tmp && pkill -f foo",
    "echo start; pkill -f foo; echo done",
    "bash <<'EOF'\npkill -f foo\nEOF",
    "(pkill -f foo)",
    "x=$(pkill -f foo)",
    # PIDs found by pgrep, then a real signal
    'pid=$(pgrep -f foo); kill "$pid"',
    'pid=$(pgrep -f foo); while kill -0 "$pid"; do sleep 1; done; kill -9 "$pid"',
]

ALLOW = [
    "kill 12345",
    "kill -TERM 123 456",
    'kill "$MON" 2>/dev/null; wait "$MON"',
    'kill -0 "$p" 2>/dev/null || echo gone',
    "kill %1",
    "pgrep -fa lean",
    "ps -o pid,args -p 3652016",
    "grep -n pkill scripts/x.sh",
    "grep -rn 'killall' scripts/",
    'git commit -m "rule 11: never pkill or killall by pattern" -- scripts/x.sh',
    "cat <<'EOF' > out/x.txt\nNever run pkill -f or killall; for p in $(pgrep -f x); do kill $p; done is forbidden.\nEOF",
    "echo 'pgrep then kill is forbidden'",
    "python3 scripts/test_no_pattern_kill.py",
    "lake build",
    "scripts/ci_local/gate_merge.sh routecheck",
    'ps -eo pid,args | grep "[f]lock"',
    # rule 11's waiter: pgrep run once, then `kill -0` (no signal) on that PID
    'pid=$(pgrep -f run_tests); [ -n "$pid" ] && while kill -0 "$pid" 2>/dev/null; do sleep 15; done',
]


BLOCK_R5 = [
    "git checkout origin/main",
    "git checkout 1a2b3c4",
    "git checkout v1.0",
    "git checkout main",
    "git checkout -",
    "git checkout --detach origin/main",
    "git checkout -q origin/main",
    "git checkout origin/main -- scripts/x.py",  # overwrites and stages (rule 7's 2026-11-07 slip)
    "git checkout HEAD~3 -- scripts/a.py",
    "git checkout scripts/x.py",  # git cannot tell a path from a branch without --
    "git -C ~/scratch/wt-x checkout origin/main",
    "git -c advice.detachedHead=false checkout origin/main",
    "cd ~/scratch/wt-x && git checkout HEAD~3",
    "git switch main",
    "git switch --detach origin/main",
    "bash -c 'git checkout origin/main'",
    "git fetch -q origin; git checkout origin/main",
]

ALLOW_R5 = [
    "git checkout -b wip origin/main",
    "git checkout -B wip",
    "git checkout --orphan gh-pages",
    "git switch -c wip origin/main",
    "git switch -C wip",
    "git checkout -- scripts/x.py",
    "git checkout HEAD -- scripts/x.py",
    "git checkout",
    "git show origin/main:scripts/x.py",
    "git diff origin/main -- scripts/x.py",
    "git worktree add --detach ~/scratch/wt-merge origin/main",
    'git commit -m "never git checkout origin/main" -- scripts/x.py',
    "git log --oneline origin/main",
    "git restore --staged scripts/x.py",
]


BLOCK_R6 = [
    # the 2026-11-11 waiters' shape, and the 2026-12-03 slip's
    "while pgrep -f run_tests >/dev/null; do sleep 15; done",
    "until ! pgrep -af lake; do sleep 5; done",
    'while [ -n "$(pgrep -f foo)" ]; do sleep 1; done; echo finished',
    "while true; do pgrep -f foo >/dev/null || break; sleep 10; done",
    "while pgrep --full 'lake build' >/dev/null; do sleep 30; done &",
    "cd ~/scratch && while pgrep -f x; do sleep 1; done",
    'bash -c "while pgrep -f x >/dev/null; do sleep 1; done"',
    "nohup sh -c 'until ! pgrep -f gate_merge; do sleep 60; done' &",
    "for i in 1 2; do echo $i; done; while pgrep -f y; do sleep 1; done",
    # moved from ALLOW (2026-12-03): `kill -0` sends no signal, but `pgrep -f` runs on every
    # iteration and can match the waiter itself (the 2026-11-11 waiters' shape)
    'while kill -0 $(pgrep -f run_tests | head -1) 2>/dev/null; do sleep 15; done',
]

ALLOW_R6 = [
    # rule 11's waiter: pgrep once, checked, before the loop; the loop on kill -0
    'pid=$(pgrep -f foo); [ -n "$pid" ] && while kill -0 "$pid"; do sleep 15; done',
    'cmd & pid=$!; while kill -0 "$pid"; do sleep 15; done',
    "pgrep -fa lean",
    "while read l; do echo \"$l\"; done < notes.txt",
    "while pgrep lean >/dev/null; do sleep 1; done",
    "for p in a b; do echo $p; done; pgrep -f lake",
    'git commit -m "never loop: while pgrep -f x; do sleep 1; done"',
    "cat <<'EOF' > waiter.txt\nwhile pgrep -f x; do sleep 1; done\nEOF",
]


def run(payload, hook=HOOK):
    p = subprocess.run([sys.executable, str(hook)], input=payload, text=True, capture_output=True,
                       timeout=30)
    return p.returncode, p.stderr


def bash_call(cmd):
    return json.dumps({"session_id": "test", "cwd": "/tmp", "hook_event_name": "PreToolUse",
                       "tool_name": "Bash", "tool_input": {"command": cmd, "description": "x"}})


def main():
    fails = 0
    for cmd in BLOCK:
        rc, err = run(bash_call(cmd))
        ok = rc == 2 and "rule 11" in err
        fails += not ok
        print(f"{'ok  ' if ok else 'FAIL'} blocks  {cmd!r}" + ("" if ok else f" (exit {rc})"))
    for cmd in ALLOW:
        rc, err = run(bash_call(cmd))
        ok = rc == 0
        fails += not ok
        print(f"{'ok  ' if ok else 'FAIL'} allows  {cmd!r}" + ("" if ok else f" (exit {rc}: {err.strip()[:120]})"))
    for cmd in BLOCK_R5:
        rc, err = run(bash_call(cmd))
        ok = rc == 2 and "rule 13" in err and "rule 11" not in err
        fails += not ok
        print(f"{'ok  ' if ok else 'FAIL'} blocks  {cmd!r} (R5)" + ("" if ok else f" (exit {rc})"))
    for cmd in ALLOW_R5:
        rc, err = run(bash_call(cmd))
        ok = rc == 0
        fails += not ok
        print(f"{'ok  ' if ok else 'FAIL'} allows  {cmd!r} (R5)" + ("" if ok else f" (exit {rc}: {err.strip()[:120]})"))
    for cmd in BLOCK_R6:
        rc, err = run(bash_call(cmd))
        ok = rc == 2 and "(R6)" in err and "rule 11" in err
        fails += not ok
        print(f"{'ok  ' if ok else 'FAIL'} blocks  {cmd!r} (R6)" + ("" if ok else f" (exit {rc})"))
    for cmd in ALLOW_R6:
        rc, err = run(bash_call(cmd))
        ok = rc == 0
        fails += not ok
        print(f"{'ok  ' if ok else 'FAIL'} allows  {cmd!r} (R6)" + ("" if ok else f" (exit {rc}: {err.strip()[:120]})"))
    # fails closed
    for name, payload in [("not JSON", "pkill"), ("command not a string",
                          json.dumps({"tool_input": {"command": ["pkill"]}}))]:
        rc, err = run(payload)
        ok = rc == 2
        fails += not ok
        print(f"{'ok  ' if ok else 'FAIL'} fails closed on {name}" + ("" if ok else f" (exit {rc})"))
    # the message names the copy that ran: the repository's script, and a user-level copy
    (Path.home() / "scratch").mkdir(exist_ok=True)
    tmp = Path(tempfile.mkdtemp(prefix="test_no_pattern_kill-", dir=Path.home() / "scratch"))
    try:
        copy = tmp / ".claude" / "hooks" / "no_pattern_kill.py"
        copy.parent.mkdir(parents=True)
        shutil.copy(HOOK, copy)
        source_cases = [(HOOK, "project-level hook", "user-level"), (copy, "user-level hook", "project-level")]
        for hook, want, not_want in source_cases:
            for name, payload in [("R1", bash_call("pkill -f zz")), ("R5", bash_call("git checkout origin/main")),
                                  ("fail-closed", "not json")]:
                rc, err = run(payload, hook)
                ok = rc == 2 and f"{want} {hook.resolve()}" in err and not_want not in err
                fails += not ok
                print(f"{'ok  ' if ok else 'FAIL'} {name} message names the {want} that ran"
                      + ("" if ok else f" (exit {rc}: {err.strip()[:160]})"))
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    n = len(BLOCK) + len(ALLOW) + len(BLOCK_R5) + len(ALLOW_R5) + len(BLOCK_R6) + len(ALLOW_R6) + 2 + 6
    print(f"test_no_pattern_kill: {n - fails} of {n} cases ok" if fails == 0
          else f"test_no_pattern_kill: {fails} of {n} cases FAILED")
    sys.exit(1 if fails else 0)


if __name__ == "__main__":
    main()
