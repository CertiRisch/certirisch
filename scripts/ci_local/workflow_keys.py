"""Workflow keys shared by scripts/ci_local/check_workflows.py (pre-flight tier 0) and
scripts/ci_local/run_steps.py (the gate's step emulation), so that the two never disagree on what a
step may contain (lead, 2026-12-21).

GitHub's own keys (from GitHub's workflow syntax reference) bound every workflow file. The gate emulates
ci.yml with run_steps.py, which supports less: its subsets below are what ci.yml may use."""

# GitHub Actions' workflow syntax: the keys allowed at each level.
TOP_KEYS = frozenset({"name", "run-name", "on", "permissions", "env", "defaults", "concurrency", "jobs"})
JOB_KEYS = frozenset({"name", "permissions", "needs", "if", "runs-on", "environment", "concurrency", "outputs",
                      "env", "defaults", "steps", "timeout-minutes", "strategy", "continue-on-error",
                      "container", "services", "uses", "with", "secrets"})
STEP_KEYS = frozenset({"id", "if", "name", "uses", "run", "working-directory", "shell", "with", "env",
                       "continue-on-error", "timeout-minutes"})

# What run_steps.py supports in ci.yml's steps: a `run:` step has a name and a script; a `uses:` step
# a name, the action and its `with:` settings (lean_action_cmds checks those).
RUN_STEP_KEYS = frozenset({"name", "run"})
USES_STEP_KEYS = frozenset({"name", "uses", "with"})
assert RUN_STEP_KEYS <= STEP_KEYS and USES_STEP_KEYS <= STEP_KEYS
