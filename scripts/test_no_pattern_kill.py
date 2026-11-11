"""Self-test of scripts/hooks/no_pattern_kill.py (run: python3 scripts/test_no_pattern_kill.py).

Feeds the hook the JSON Claude Code sends for a Bash call and checks its exit code: 2 (blocked,
with rule 11 cited on stderr) for every pattern kill below, 0 for kills by PID and for commands
that only mention the words. Malformed input must also give 2 (the hook fails closed).
"""

import json
import subprocess
import sys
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
    'while kill -0 $(pgrep -f run_tests | head -1) 2>/dev/null; do sleep 15; done',
]


def run(payload):
    p = subprocess.run([sys.executable, str(HOOK)], input=payload, text=True, capture_output=True,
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
    # fails closed
    for name, payload in [("not JSON", "pkill"), ("command not a string",
                          json.dumps({"tool_input": {"command": ["pkill"]}}))]:
        rc, err = run(payload)
        ok = rc == 2
        fails += not ok
        print(f"{'ok  ' if ok else 'FAIL'} fails closed on {name}" + ("" if ok else f" (exit {rc})"))
    n = len(BLOCK) + len(ALLOW) + 2
    print(f"test_no_pattern_kill: {n - fails} of {n} cases ok" if fails == 0
          else f"test_no_pattern_kill: {fails} of {n} cases FAILED")
    sys.exit(1 if fails else 0)


if __name__ == "__main__":
    main()
