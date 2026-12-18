/-!
# ADR 0070 UR: the "Still working…" notice, Ctrl-C and the time limit of a one-shot run

Runs `scripts/check_still_working.py` on the built `certirisch` (a default Lake target, so the gate's build has it).
The lead (2026-12-17): the default time limit is 60 s; on a terminal a quiet "Still working… (Ctrl-C to stop)" after
about 3 s, cleared when the answer prints; Ctrl-C stops the child cleanly; **the notice never appears in --json or
non-terminal output**. Cases: captured output (plain and --json), a pseudo-terminal (plain, --json, a fast input,
Ctrl-C), and a negative control (a command that prints the notice to captured output is caught). If the environment
has no pseudo-terminal, the terminal cases are reported SKIPPED (not passed silently); the captured-output cases
still run.
-/

#eval show IO Unit from do
  let out ← IO.Process.output
    { cmd := "python3", args := #["scripts/check_still_working.py", ".lake/build/bin/certirisch"] }
  IO.println out.stdout
  match out.exitCode with
  | 0 => pure ()
  | 3 => IO.println "WARNING: the terminal cases were SKIPPED (no pseudo-terminal in this environment)"
  | c => throw (IO.userError s!"the notice / Ctrl-C / time-limit check failed (exit {c}):\n{out.stdout}{out.stderr}")
