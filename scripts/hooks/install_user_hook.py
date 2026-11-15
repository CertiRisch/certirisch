#!/usr/bin/env python3
"""Install, or check, the user-level copy of the kill-guard hook (lead, 2026-11-15, option A).

The hook `scripts/hooks/no_pattern_kill.py` (CLAUDE.md rules 11 and 13) is installed project-level by
`.claude/settings.json`, which only sessions started in a checkout that has that file get: worktrees
of branches older than the hook do not, nor their sub-agents (2026-11-14: an ADR 0024 sub-agent in
`wt-adr8` ran `pkill -0 x` unblocked). This script installs it user-level, for every Claude Code
session of this account:

    python3 scripts/hooks/install_user_hook.py           # the refresh step: run after every merge
                                                          # that changes the hook (CLAUDE.md rule 11)
    python3 scripts/hooks/install_user_hook.py --check   # pre-flight (scripts/ci_local/preflight.sh)

Install: fetches origin, writes `git show origin/main:scripts/hooks/no_pattern_kill.py` to
`~/.claude/hooks/no_pattern_kill.py`, and adds to `~/.claude/settings.json` (other keys kept; the
old file saved as `settings.json.bak-<UTC time>`) one PreToolUse hook on Bash running that copy,
with `onFailure: block` as the project-level entry. Idempotent: the entry is never duplicated.

Check: exit 0 iff the copy exists and equals main's script byte for byte, and settings.json has
exactly that entry; exit 1 naming what is wrong and the command that fixes it. Main's script is
read from `origin/main` of this checkout (no fetch: the gate fetched it; an author's stale
origin/main can give a stale verdict).

`--home DIR` (instead of $HOME) and `--ref-file FILE` (instead of origin/main's script) exist for
the self-tests (`scripts/test_install_user_hook.py`, `scripts/test_preflight.sh`).
"""

import argparse
import datetime
import json
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
REL = "scripts/hooks/no_pattern_kill.py"


def paths(home):
    claude = Path(home) / ".claude"
    copy = claude / "hooks" / "no_pattern_kill.py"
    return claude / "settings.json", copy, f'python3 "{copy}"'


def entry(command):
    return {"matcher": "Bash",
            "hooks": [{"type": "command", "command": command, "timeout": 10, "onFailure": "block"}]}


def reference(ref_file, fetch):
    if ref_file:
        return Path(ref_file).read_bytes()
    if fetch:
        subprocess.run(["git", "fetch", "-q", "origin", "main"], cwd=ROOT, check=True)
    r = subprocess.run(["git", "show", f"origin/main:{REL}"], cwd=ROOT, capture_output=True)
    if r.returncode:
        raise SystemExit(f"install_user_hook: cannot read origin/main:{REL}: "
                         f"{r.stderr.decode().strip()}")
    return r.stdout


def our_entries(settings, command):
    pre = settings.get("hooks", {}).get("PreToolUse", [])
    return [e for e in pre if any(h.get("command") == command for h in e.get("hooks", []))]


def check(home, ref):
    settings_path, copy, command = paths(home)
    problems = []
    if not copy.exists():
        problems.append(f"{copy} is missing")
    elif copy.read_bytes() != ref:
        problems.append(f"{copy} differs from origin/main's {REL} (refresh it)")
    try:
        settings = json.loads(settings_path.read_text()) if settings_path.exists() else {}
    except ValueError as e:
        settings = {}
        problems.append(f"{settings_path} is not JSON ({e})")
    ours = our_entries(settings, command)
    if ours != [entry(command)]:
        problems.append(f"{settings_path} lacks exactly one PreToolUse entry running {command} "
                        f"(found {len(ours)}{', not the expected form' if len(ours) == 1 else ''})")
    if problems:
        print("user-level hook: " + "; ".join(problems) +
              ". Fix: python3 scripts/hooks/install_user_hook.py (CLAUDE.md rule 11)")
        return 1
    print(f"user-level hook: {copy} is origin/main's {REL}, and settings.json runs it")
    return 0


def install(home, ref):
    settings_path, copy, command = paths(home)
    copy.parent.mkdir(parents=True, exist_ok=True)
    tmp = copy.with_suffix(".tmp")
    tmp.write_bytes(ref)
    os.chmod(tmp, 0o644)
    os.replace(tmp, copy)
    settings = {}
    if settings_path.exists():
        text = settings_path.read_text()
        settings = json.loads(text)
        stamp = datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%SZ")
        settings_path.with_name(f"settings.json.bak-{stamp}").write_text(text)
    pre = settings.setdefault("hooks", {}).setdefault("PreToolUse", [])
    pre[:] = [e for e in pre if e not in our_entries(settings, command)] + [entry(command)]
    settings_path.write_text(json.dumps(settings, indent=2) + "\n")
    print(f"installed {copy} ({len(ref)} bytes) and its PreToolUse entry in {settings_path}")
    return check(home, ref)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--home", default=os.path.expanduser("~"))
    ap.add_argument("--ref-file", default=None)
    a = ap.parse_args()
    ref = reference(a.ref_file, fetch=not a.check)
    return check(a.home, ref) if a.check else install(a.home, ref)


if __name__ == "__main__":
    sys.exit(main())
