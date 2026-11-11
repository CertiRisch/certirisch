"""Run the steps of .github/workflows/ci.yml, plus the kernel examples, in the current checkout.

Runs inside the container started by scripts/ci_local.sh, from the root of a fresh clone. The
steps are read from the clone's own ci.yml, so the run checks what that commit's CI would check:

- `actions/checkout@...`: already done by ci_local.sh (a depth-1 fetch of the commit, like
  checkout@v4's default); recorded as a step that passed.
- `leanprover/lean-action@...` with `build: true` and `test`/`lint` false (what ci.yml uses):
  emulated as lean-action does for a Mathlib dependent: `lake exe cache get`, then `lake build`.
  Any other `with:` setting, or any other `uses:`, is an error: an unsupported step must not pass
  silently.
- `run:` steps: run with GitHub's default Linux shell, `bash --noprofile --norc -eo pipefail`.

Then one extra step, "Kernel examples": every `Test/Kernel/*.lean` through scripts/run_tests.py
(`--jobs 1`: one file at a time), which applies each file's own TIMED and RSS_MB limits (e.g.
`ExitExamples.lean` 600 s, 20 GB; `QLogSemantic.lean` 300 s, 20 GB). `Test/Kernel/ExitExamples.lean`
must exist (a missing one fails the step). (Until 2026-11-09 the step ran only `ExitExamples.lean`;
widened when ADR 0007 K3's semantic control moved to `Test/Kernel/`, signed off by the lead.)

Then the last step, the compiled routed check (ADR 0017 T3; lead, 2026-11-11), named
ROUTECHECK_NAME. Whether it runs is decided on the host by scripts/ci_local.sh, which passes the
decision in CI_LOCAL_ROUTECHECK_DECISION (`run` or `skip`) and its reason in
CI_LOCAL_ROUTECHECK_WHY (the clone is depth 1, so the container cannot see what changed):
- `run`: `scripts/ci_local/routecheck.sh` (build, the negative control, the full check) under
  `timeout` ROUTECHECK_SECS (30 min);
- `skip`: no command; the row's status is `skipped (no relevant change; ...)`, naming the paths
  checked. ci_local.sh accepts that status as not failing, and requires exactly one routecheck row
  that agrees with its decision.
A missing or other decision is an error (the run must not silently omit the step).

As on GitHub, the first failing step skips the rest (status `skipped`). Writes one log per
step, and `steps.tsv` (n, name, status, exit code, seconds) to OUT_DIR. Rows are kept in memory and
`steps.tsv` is written only after the last step, so no step can overwrite it (a step sees OUT_DIR
as $CI_LOCAL_OUT); `steps.partial.tsv` gets each row as it finishes, for runs that are killed.
Exits 1 if a step failed; the exit code, not the table, decides the result.

Usage: python3 run_steps.py OUT_DIR
"""

import os
import subprocess
import sys
import time
from pathlib import Path

import yaml

LEAN_ACTION_OK = {"auto-config": False, "build": True, "test": False, "lint": False,
                  "use-github-cache": False}
KERNEL_FILE = "Test/Kernel/ExitExamples.lean"
ROUTECHECK_NAME = "routecheck (compiled routed check, ADR 0017; local only)"
ROUTECHECK_SECS = 1800
ROUTECHECK_SCRIPT = "scripts/ci_local/routecheck.sh"


def lean_action_cmds(with_):
    bad = {k: v for k, v in (with_ or {}).items() if LEAN_ACTION_OK.get(k, object()) != v}
    if bad:
        raise SystemExit(f"run_steps: unsupported lean-action settings {bad}")
    # as lean-action@v1's "get mathlib cache" and "build" steps (action.yml, scripts/lake_build.sh)
    return ['export MATHLIB_CACHE_GET_URL="https://cache.mathlib.org/mathlib4"',
            "lake exe cache get", "lake build"]


def plan(workflow):
    jobs = workflow["jobs"]
    if list(jobs) != ["build"]:
        raise SystemExit(f"run_steps: expected one job 'build', got {list(jobs)}")
    steps = []
    for s in jobs["build"]["steps"]:
        name = s.get("name") or s.get("uses") or s.get("run", "").splitlines()[0]
        if "uses" in s:
            u = s["uses"]
            if u.startswith("actions/checkout@"):
                steps.append((name, None))
            elif u.startswith("leanprover/lean-action@"):
                steps.append((name, "\n".join(lean_action_cmds(s.get("with")))))
            else:
                raise SystemExit(f"run_steps: unsupported action {u}")
        elif "run" in s:
            if set(s) - {"name", "run"}:
                raise SystemExit(f"run_steps: unsupported keys in step {name!r}: {set(s)}")
            steps.append((name, s["run"]))
        else:
            raise SystemExit(f"run_steps: step without uses/run: {s}")
    kernel = (f"test -f {KERNEL_FILE} || {{ echo 'error: {KERNEL_FILE} missing' >&2; exit 1; }}\n"
              f"python3 scripts/run_tests.py --only Test/Kernel/*.lean --jobs 1 "
              f"--log \"$CI_LOCAL_OUT/kernel_examples.tsv\"")
    steps.append(("Kernel examples (local only; every Test/Kernel/*.lean, one at a time, "
                  "with run_tests.py's limits)", kernel))
    decision = os.environ.get("CI_LOCAL_ROUTECHECK_DECISION")
    why = os.environ.get("CI_LOCAL_ROUTECHECK_WHY", "")
    if decision == "run":
        steps.append((ROUTECHECK_NAME,
                      f"test -f {ROUTECHECK_SCRIPT} || {{ echo 'error: {ROUTECHECK_SCRIPT} missing' >&2; "
                      f"exit 1; }}\necho 'routecheck: runs ({why})'\n"
                      f"timeout --kill-after=60 {ROUTECHECK_SECS} bash {ROUTECHECK_SCRIPT}"))
    elif decision == "skip":
        steps.append((ROUTECHECK_NAME, ("skip", why)))
    else:
        raise SystemExit(f"run_steps: CI_LOCAL_ROUTECHECK_DECISION is {decision!r}, not run or skip")
    return steps


def main():
    out = Path(sys.argv[1])
    (out / "steps").mkdir(parents=True, exist_ok=True)
    os.environ["CI_LOCAL_OUT"] = str(out)
    workflow = yaml.safe_load(Path(".github/workflows/ci.yml").read_text())
    steps = plan(workflow)
    failed = False
    header = "n\tname\tstatus\trc\tsecs\n"
    rows = []
    with open(out / "steps.partial.tsv", "w") as partial:
        partial.write(header)
        for i, (name, script) in enumerate(steps, 1):
            log = out / "steps" / f"{i:02d}.log"
            if failed:
                status, rc, secs = "skipped", "", 0.0
            elif script is None:
                status, rc, secs = "passed", 0, 0.0
                log.write_text("checkout done by scripts/ci_local.sh before the container started\n")
            elif isinstance(script, tuple):
                # the routed check, not needed for this commit (decided by scripts/ci_local.sh)
                status, rc, secs = f"skipped (no relevant change; {script[1]})", "", 0.0
                log.write_text(f"routecheck: {status}\n")
                print(f"== [{i}] {name}: {status}", flush=True)
            else:
                print(f"== [{i}] {name}", flush=True)
                t0 = time.monotonic()
                with open(log, "w") as fh:
                    fh.write(f"$ bash --noprofile --norc -eo pipefail <<'EOF'\n{script}\nEOF\n")
                    fh.flush()
                    p = subprocess.Popen(["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c",
                                          script], stdout=subprocess.PIPE,
                                         stderr=subprocess.STDOUT, text=True, errors="replace")
                    for line in p.stdout:
                        fh.write(line)
                        sys.stdout.write(line)
                    rc = p.wait()
                secs = time.monotonic() - t0
                status = "passed" if rc == 0 else "FAILED"
                failed = rc != 0
                print(f"== [{i}] {status} (exit {rc}, {secs:.0f} s)", flush=True)
            rows.append(f"{i}\t{name}\t{status}\t{rc}\t{secs:.1f}\n")
            partial.write(rows[-1])
            partial.flush()
    (out / "steps.tsv").write_text(header + "".join(rows))
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
