#!/usr/bin/env python3
"""Claude Code PreToolUse hook: refuse Bash commands that kill processes by pattern (CLAUDE.md
rule 11, R1-R4; signed off 2026-11-11), loop on `pgrep -f` (rule 11's waiters, R6; the lead,
2026-12-03) or check out another commit in a worktree (rule 13, R5; approved by the lead 2026-11-15). Installed user-level by scripts/hooks/install_user_hook.py (a
copy of main's version in ~/.claude/hooks/), as well as project-level (.claude/settings.json).

Reads the hook's JSON on stdin and inspects `tool_input.command`. Exit 0 lets the command through;
exit 2 blocks it, with the reason on stderr, which Claude Code shows to the session. Any error in
this script (unreadable input, an exception) also exits 2: the hook fails closed.

A command is refused when, in **command position** (the start of the command or after `;`, `&`,
`|`, `(`, `` ` ``, `$(` or a newline, and after shell keywords such as `do`, `then`, `!`; past wrappers such as `sudo`, `timeout N`, `env X=1`,
`nohup`, `nice`, `xargs ...`, and any path such as `/usr/bin/`):
  R1  `pkill` or `killall` appears (both select processes by name pattern);
  R2  `pgrep` or `pidof` appears together with `kill` (PIDs found by pattern, then killed);
  R3  `xargs ... kill` appears (PIDs from a pipeline, e.g. `ps | grep | awk | xargs kill`);
  R4  `kill` has a command substitution (`$(...)` or backticks) among its arguments (computed
      PIDs, e.g. `kill $(ps ... | grep ...)`).
  R5  `git checkout` or `git switch` (also after git's global options, e.g. `git -C DIR`) that moves
      HEAD or overwrites files from another commit: any target other than a new branch
      (`checkout -b/-B/--orphan`, `switch -c/-C`) or the restore forms `git checkout -- PATHS` and
      `git checkout HEAD -- PATHS`. A bare `git checkout PATH` is refused too (git cannot tell it
      from a branch name; write `git checkout -- PATH`). Use `git show REV:PATH`, `git diff`, or a
      separate detached worktree (`git worktree add --detach ...`).
  R6  a `while` or `until` loop in command position whose condition or body (up to its `done`) runs
      `pgrep` with `-f` (or `--full`): a waiter looping on a pattern matches its own command line and
      never exits (2026-11-11: three such waiters ran for up to 22 hours; 2026-12-03: one more slip).
      `pgrep -f` run once before the loop, with the loop on `kill -0 "$pid"`, is rule 11's waiter and
      is allowed.
`kill` with literal PIDs or variables (`kill 1234`, `kill -TERM "$PID"`) is allowed, and `kill -0`
(no signal; it only tests a PID) never counts for R2 or R4, so rule 11's waiter is allowed.

Text that is not run as code is not scanned: quoted strings (e.g. a commit message mentioning
pkill) and heredoc bodies (e.g. `cat <<EOF > notes.md`). Code that is run indirectly is scanned:
the string argument of `bash -c`, `sh -c`, `zsh -c` and `eval`, and heredocs fed to `bash`, `sh`
or `zsh`. Known gap: other indirections (`python3 -c "os.system(...)"`, a script file) are not
followed; the hook guards against slips, not against deliberate evasion.
"""

import json
import re
import sys
from pathlib import Path

# which copy is running (lead, 2026-11-15: the message names it): the user-level copy that
# scripts/hooks/install_user_hook.py installs in ~/.claude/hooks/, or the project-level script
_HERE = Path(__file__).resolve()
SOURCE = (f"the user-level hook {_HERE} (a copy of main's scripts/hooks/no_pattern_kill.py)"
          if _HERE.parent.name == "hooks" and _HERE.parent.parent.name == ".claude"
          else f"the project-level hook {_HERE}")

MESSAGE = (
    "Blocked by " + SOURCE + ": CLAUDE.md rule 11 forbids "
    "killing processes by pattern ({rule}). Kill only by PID, and only processes this session "
    "started: take the PID from the tool that started the process (a background task's own PID, "
    "`$!`), check it with `ps -o pid,args -p <PID>`, then run `kill <PID>` as its own command. "
    "Why: on this shared machine, pattern kills have matched this session's own shell and other "
    "sessions' work (four times in two days, 2026-11-10/11)."
)

MESSAGE_R5 = (
    "Blocked by " + SOURCE + " (R5): CLAUDE.md rule 13 forbids `git checkout` or "
    "`git switch` to another commit in a branch's worktree (it moves the branch's HEAD or "
    "overwrites and stages files; three sessions slipped on this on 2026-11-14). To inspect "
    "another commit use `git show <rev>:<path>`, `git diff <rev> -- <path>`, or a separate "
    "detached worktree (`git worktree add --detach ~/scratch/wt-<name> <rev>`). Allowed: "
    "`git checkout -b/-B <new>`, `git switch -c/-C <new>`, `git checkout [HEAD] -- <paths>`."
)

MESSAGE_R6 = (
    "Blocked by " + SOURCE + " (R6): CLAUDE.md rule 11 forbids waiters that loop on `pgrep -f "
    "PATTERN`: the waiter's own command line contains the pattern, so it matches itself and never "
    "exits (2026-11-11: three such waiters ran for up to 22 hours). Wait on a specific PID captured "
    "when the process starts (`cmd & pid=$!`, or `pgrep` run once and checked before the loop): "
    "`while kill -0 \"$pid\"; do sleep 15; done`."
)

SEP = r"(?:^|[;&|(`\n]|\$\()"
WRAP = (r"(?:(?:sudo|nohup|exec|command|builtin|time|nice(?:\s+-n\s*\S+|\s+-\d+)?|setsid|"
        r"timeout(?:\s+-\S+)*\s+\S+|env(?:\s+-\S+)*(?:\s+\w+=\S*)*|"
        r"xargs(?:\s+-\S+(?:\s+(?![\w./-]*kill\b)\S+)?)*|\w+=\S*)\s+)*")
# shell keywords that start a command: `for p in ...; do kill $p`, `if ...; then kill`, `! kill`
KW = r"(?:(?:do|then|else|elif|while|until|if|time|!|\{)\s+)*"
CMD = SEP + r"\s*" + KW + WRAP + r"(?:[\w./-]*/)?"
R1 = re.compile(CMD + r"(pkill|killall)\b")
R2_FIND = re.compile(CMD + r"(pgrep|pidof)\b")
# `kill -0` sends no signal (it only tests that a PID exists): rule 11's own waiter,
# `pid=$(pgrep ...)` checked once, then `while kill -0 "$pid"`, is allowed
NOSIG = r"(?!\s+-0\b)"
R2_KILL = re.compile(CMD + r"kill\b" + NOSIG)
R3 = re.compile(r"\bxargs\b(?:\s+-\S+(?:\s+(?![\w./-]*kill\b)\S+)?)*\s+(?:[\w./-]*/)?kill\b")
R4 = re.compile(CMD + r"kill\b" + NOSIG + r"[^;&|\n]*?(?:\$\(|`)")
SUBST = re.compile(r"\$\([^()]*(?:\([^()]*\)[^()]*)*\)")
# R6: a while/until loop in command position, and `pgrep` with `-f`/`--full` inside it (to its `done`)
R6_LOOP = re.compile(SEP + r"\s*(?:(?:do|then|else|!|\{)\s+)*(?:while|until)\b")
R6_DONE = re.compile(r"(?:^|[;&|\s])done\b")
R6_PGREP = re.compile(r"\bpgrep\b[^;&|\n]*?\s(?:-\w*f\w*|--full)\b")


def r6(code):
    """A while/until loop whose condition or body runs `pgrep -f`."""
    for m in R6_LOOP.finditer(code):
        d = R6_DONE.search(code, m.end())
        if R6_PGREP.search(code[m.end():d.start() if d else len(code)]):
            return True
    return False


SHELL_C = re.compile(r"\b(?:bash|sh|zsh)\b(?:\s+-\w+)*\s+-\w*c\w*\s+(['\"])(.*?)(?<!\\)\1", re.S)
EVAL = re.compile(r"\beval\s+(['\"])(.*?)(?<!\\)\1", re.S)
HEREDOC = re.compile(r"<<-?\s*(['\"]?)(\w+)\1")
QUOTED = re.compile(r"'[^']*'|\"(?:[^\"\\]|\\.)*\"")
# R5: git's global options before the subcommand (`-C DIR`, `-c K=V`, `--git-dir=X`, `--no-pager`)
GIT = re.compile(CMD + r"git((?:\s+(?:-[Cc]\s+\S+|--[\w-]+(?:=\S+)?))*)\s+(checkout|switch)\b"
                 r"([^;&|\n)`]*)")
CREATE = {"checkout": {"-b", "-B", "--orphan"}, "switch": {"-c", "-C", "--create", "--force-create"}}


def r5(code):
    """True when `code` has a git checkout/switch to another commit (rule 13)."""
    for m in GIT.finditer(code):
        sub, args = m.group(2), m.group(3).split()
        if CREATE[sub] & {a.split("=")[0] for a in args}:
            continue  # a new branch
        if sub == "switch":
            if args:
                return True
            continue
        revs, paths, dashdash = [], [], False
        for a in args:
            if a == "--" and not dashdash:
                dashdash = True
            elif dashdash:
                paths.append(a)
            elif not a.startswith("-") or a == "-":
                revs.append(a)
        if dashdash and revs in ([], ["HEAD"]):
            continue  # restore from the index or HEAD
        if revs:
            return True
    return False


def strip_heredocs(cmd):
    """(text without heredoc bodies, bodies fed to a shell)."""
    lines, out, shell_bodies, i = cmd.split("\n"), [], [], 0
    while i < len(lines):
        line = lines[i]
        out.append(line)
        i += 1
        for m in HEREDOC.finditer(line):
            word, body = m.group(2), []
            while i < len(lines) and lines[i].strip() != word:
                body.append(lines[i])
                i += 1
            i += 1  # the terminator
            if re.search(r"(?:^|[\s;&|(])(?:[\w./-]*/)?(?:bash|sh|zsh)\b[^<]*$", line[:m.start()]):
                shell_bodies.append("\n".join(body))
    return "\n".join(out), shell_bodies


def violations(cmd, depth=0):
    """The rules `cmd` breaks (empty if none)."""
    if depth > 4:
        return []
    found = []
    text, bodies = strip_heredocs(cmd)
    for b in bodies:
        found += violations(b, depth + 1)
    for rx in (SHELL_C, EVAL):
        for m in rx.finditer(text):
            found += violations(m.group(2), depth + 1)
    code = QUOTED.sub("''", text)
    # R6 also reads command substitutions inside double quotes (`[ -n "$(pgrep -f x)" ]` runs them)
    code6 = QUOTED.sub(lambda m: " ".join(SUBST.findall(m.group(0))) if m.group(0).startswith('"') else "''",
                       text)
    if R1.search(code):
        found.append("R1: pkill/killall")
    if R2_FIND.search(code) and R2_KILL.search(code):
        found.append("R2: pgrep/pidof with kill")
    if R3.search(code):
        found.append("R3: xargs kill")
    if R4.search(code):
        found.append("R4: kill with computed PIDs")
    if r5(code):
        found.append("R5: git checkout/switch to another commit")
    if r6(code6):
        found.append("R6: a loop on pgrep -f")
    return found


def main():
    try:
        data = json.load(sys.stdin)
        cmd = (data.get("tool_input") or {}).get("command", "")
        if not isinstance(cmd, str):
            raise ValueError("tool_input.command is not a string")
        found = violations(cmd)
    except Exception as e:  # fail closed
        print(f"Blocked by {SOURCE}: could not check the command ({e}).",
              file=sys.stderr)
        sys.exit(2)
    if found:
        kills = sorted({f for f in found if not f.startswith(("R5", "R6"))})
        if kills:
            print(MESSAGE.format(rule="; ".join(kills)), file=sys.stderr)
        if any(f.startswith("R5") for f in found):
            print(MESSAGE_R5, file=sys.stderr)
        if any(f.startswith("R6") for f in found):
            print(MESSAGE_R6, file=sys.stderr)
        sys.exit(2)
    sys.exit(0)


if __name__ == "__main__":
    main()
