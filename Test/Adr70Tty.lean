/-!
# ADR 0070 U2r: the REPL restores the terminal on every exit path

Runs `scripts/check_repl_tty.py` on the built `certirisch` (a default Lake target, so the gate's build has it):
the REPL under a pseudo-terminal, exited by `:quit`, `:q`, Ctrl-D at an empty prompt, Ctrl-C at the prompt then
Ctrl-D, an answer then `:q`, Ctrl-C during a computation, and Ctrl-D after one; each time the terminal's settings
afterwards must equal those before. The script's negative control (`stty -echo`) must be detected.

Found by the lead, 2026-12-16: `stty -g`'s output could not be read back by this machine's `stty` (uutils
coreutils 0.2.2), so every exit path left echo off. If the environment has no pseudo-terminal, the script says
SKIPPED and this file reports it (it does not pass silently).

The banner-layout widths are measured from the banner's own longest line, which carries the version, never fixed:
a fixed 72 columns failed every run once the version became `3.0.0-preview.1` (ADR 0070 §28.7).
-/

#eval show IO Unit from do
  let out ← IO.Process.output
    { cmd := "python3", args := #["scripts/check_repl_tty.py", ".lake/build/bin/certirisch"] }
  IO.println out.stdout
  match out.exitCode with
  | 0 => pure ()
  | 3 => IO.println "WARNING: the terminal test was SKIPPED (no pseudo-terminal in this environment)"
  | c => throw (IO.userError s!"the REPL left the terminal changed (exit {c}):\n{out.stdout}{out.stderr}")
