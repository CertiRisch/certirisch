#!/bin/bash
# Pre-flight, tier 0: the gate's cheapest checks, run before it (ADR 0007 follow-ups, proposal B,
# tier 0 only; signed off by the lead, 2026-11-08). They need no build and take seconds, and
# catch what would otherwise fail an hour-long scripts/ci_local.sh run. They do not replace it:
# the gate runs them again, and more. scripts/ci_local/gate_merge.sh runs this before the gate;
# authors can run it themselves.
#
#   scripts/ci_local/preflight.sh
#
# Runs on the checkout this script lives in, working tree included (uncommitted files count):
#   - the sorry/admit check: the `run:` command of ci.yml's step "Reject sorry and admit", read
#     from ci.yml so the two cannot drift apart;
#   - scripts/check_imports.py;
#   - scripts/hooks/install_user_hook.py --check: the user-level copy of the kill-guard hook is
#     origin/main's scripts/hooks/no_pattern_kill.py and ~/.claude/settings.json runs it (lead,
#     2026-11-15; after a merge changing the hook, run the refresh step: CLAUDE.md rule 11).
#     RISCH_HOOK_HOME and RISCH_HOOK_REF replace $HOME and origin/main's script (self-test only);
#   - scripts/check_lemma_map.py --text-only (headlines, signed-off statements' lemmas, superseded
#     rows, and check 1t: every `Risch.` name a `proved` row cites has its final component in the code
#     under Risch/, comments stripped (signed off by the lead, 2026-12-10; the gate of
#     81f886b3 failed on six deleted names this check passed). No full existence or axiom checks: they
#     need the build, and the gate's full check does them).
#   - scripts/check_t8_scope.py: every module under Risch/G5/K/ and Risch/AlgC/M2/ (the T8 binder
#     scan's scope, read from Test/Adr57K03Binders.lean's inScope) is imported by the scan file, directly
#     or transitively, so the gate's scan sees its theorems (P1; lead, 2026-12-02: B4/B5's 41 RB/
#     modules were unscanned). The scan itself needs a build: scripts/ci_local/pregate_t8.sh (P2).
#   - scripts/check_known_debt.py: notes/known-debt.md's entry headings are legacy numbers (<= 55) or
#     dated IDs `YYYY-MM-DD-slug`, none twice (lead, 2026-12-17: numbered entries collided three times
#     in a day). scripts/ci_local/docs_only.sh runs it too when a documentation-only change touches
#     the file.
#   - scripts/check_no_implemented_by.py: no `@[implemented_by]` or `@[extern]` in Risch/ (ADR 0052
#     rule R2, re-review M-1 (a); signed off by the lead, 2026-11-21): either makes the compiled code
#     differ from the logical definition, so a `#guard` on a run would test other code than the
#     theorems are about. Speed-ups go through `@[csimp]`. A fast text tier only: the check of record
#     reads the environment after the build (check_no_implemented_by_lean.py, in ci.yml's step
#     "Trust-base self-tests"; lead, 2026-11-21).
#   - scripts/test_docs_only.sh, when the branch changes anything under scripts/ (PROPOSED for the lead's
#     sign-off, 2026-12-07): its tripwire follows the scripts CI runs, transitively, so a script edit can pull
#     in files that mention documentation paths. The gate runs it as a host self-test; here it is caught
#     before the gate (gate of 050ce8e5: test_run_tests.py's new mention of ci_local.sh failed it, 90 hits).
#     The tripwire follows file names in string constants (and shell code lines), not in comments: a
#     comment naming a script does not pull it in; a string such as "ci_local.sh" does.
#     "Changes" are the files that differ from the merge-base with origin/main (committed, staged, working
#     tree, and untracked files). When that cannot be determined (no git, no origin/main), it runs anyway.
#     RISCH_PREFLIGHT_CHANGED (a file listing changed paths, one per line) replaces the git query (self-test
#     only).
#   - scripts/ci_local/check_workflows.py (the lead, 2026-12-21): every workflow parses, uses only known
#     top-level, job and step keys, and every step has exactly one of uses/run; ci.yml is held to what
#     run_steps.py supports (scripts/ci_local/workflow_keys.py, shared with it). Why: a86d25d made a ci.yml
#     comment line a step key, which only the gate's step emulation refused.
#   - scripts/check_lint_baseline.py (the lead, 2026-12-19): Risch.Lint.DroppedHyp's baseline
#     (Risch/Lint/DroppedHypBaseline.lean) gains no entry against the merge-base with origin/main (in a
#     gate, the merge's first parent): it can only shrink. RISCH_PREFLIGHT_LINT_BASE replaces the base and
#     RISCH_PREFLIGHT_LINT_SKIP=1 skips it, saying so (self-test only: its copies have no git).
#   - free disk space (signed off by the lead, 2026-12-16, after the disk reached 96 %): the
#     filesystems of this checkout and of ~/scratch (worktrees, build copies, gate runs) must each have at
#     least RISCH_PREFLIGHT_MIN_FREE_GIB GiB free (default 100), read with `df -Pk`. An unreadable or
#     non-numeric value fails the check. RISCH_PREFLIGHT_AVAIL_KIB replaces df's answer and
#     RISCH_PREFLIGHT_SCRATCH the scratch path (self-test only).
#   - warnings, never failures (lead, 2026-12-20, standing cleanup rules 1 and 4): either filesystem above
#     85 % full (RISCH_PREFLIGHT_USE_PCT replaces df's percentage, self-test only), and more than
#     RISCH_PREFLIGHT_STALE_MAX (default 3) stale merged worktrees, as scripts/scratch_report.py counts them.
#
# Runs every check even after a failure; exits 1 if any failed, 0 if all passed, 2 on a usage or
# setup error. Self-test: scripts/test_preflight.sh.
set -u
cd "$(dirname "$(readlink -f "$0")")/../.."
[ $# -eq 0 ] || { echo "usage: $0" >&2; exit 2; }

fails=()
check() {  # check NAME CMD...: run, report, remember a failure
  local name=$1; shift
  if "$@"; then echo "preflight: ok   $name"
  else echo "preflight: FAIL $name"; fails+=("$name"); fi
}

# ci.yml's sorry/admit step, verbatim (a missing or renamed step is a setup error, not a pass)
sorry_cmd=$(python3 - <<'EOF'
import sys, yaml
from pathlib import Path
wf = yaml.safe_load(Path(".github/workflows/ci.yml").read_text())
steps = [s for job in wf["jobs"].values() for s in job.get("steps", [])
         if s.get("name") == "Reject sorry and admit"]
if len(steps) != 1 or "run" not in steps[0]:
    sys.exit("preflight: ci.yml has no single step 'Reject sorry and admit' with a run: command")
print(steps[0]["run"])
EOF
) || exit 2

echo "preflight: tier 0 in $PWD"
check "sorry/admit (ci.yml's step)" bash --noprofile --norc -eo pipefail -c "$sorry_cmd"
check "check_imports.py" python3 scripts/check_imports.py
check "check_lemma_map.py --text-only" python3 scripts/check_lemma_map.py --text-only
check "no implemented_by/extern" python3 scripts/check_no_implemented_by.py
check "T8 binder scan scope" python3 scripts/check_t8_scope.py
check "workflow keys" python3 scripts/ci_local/check_workflows.py
# known-debt entry IDs (lead, 2026-12-17): new entries 'YYYY-MM-DD-slug', legacy numbers <= 55, none twice
check "known-debt entry IDs" python3 scripts/check_known_debt.py
check "user-level hook" python3 scripts/hooks/install_user_hook.py --check \
  ${RISCH_HOOK_HOME:+--home "$RISCH_HOOK_HOME"} ${RISCH_HOOK_REF:+--ref-file "$RISCH_HOOK_REF"}

# the linter's baseline only shrinks (lead, 2026-12-19)
if [ -n "${RISCH_PREFLIGHT_LINT_SKIP:-}" ]; then echo "preflight: skip lint baseline (RISCH_PREFLIGHT_LINT_SKIP, self-test)"
else check "lint baseline only shrinks" python3 scripts/check_lint_baseline.py \
  ${RISCH_PREFLIGHT_LINT_BASE:+--base "$RISCH_PREFLIGHT_LINT_BASE"}
fi

# free disk space on the checkout's and ~/scratch's filesystems
disk_ok() {
  local min=${RISCH_PREFLIGHT_MIN_FREE_GIB:-100} p kib
  case "$min" in ''|*[!0-9]*) echo "preflight: RISCH_PREFLIGHT_MIN_FREE_GIB is not a number: '$min'"; return 1;; esac
  for p in "$PWD" "${RISCH_PREFLIGHT_SCRATCH:-$HOME/scratch}"; do
    [ -e "$p" ] || continue
    if [ -n "${RISCH_PREFLIGHT_AVAIL_KIB:-}" ]; then kib=$RISCH_PREFLIGHT_AVAIL_KIB
    else kib=$(df -Pk "$p" 2>/dev/null | awk 'NR == 2 {print $4}')
    fi
    case "$kib" in ''|*[!0-9]*) echo "preflight: cannot read the free space of $p: '$kib'"; return 1;; esac
    echo "preflight: $p: $((kib / 1048576)) GiB free (minimum $min GiB)"
    if [ "$kib" -lt $((min * 1048576)) ]; then
      echo "preflight: $p is below the minimum: free disk space before the gate"; return 1
    fi
  done
}
check "disk space" disk_ok

# warnings, never failures (lead, 2026-12-20, standing cleanup rules 1 and 4): a filesystem above 85 % full,
# and more than RISCH_PREFLIGHT_STALE_MAX (default 3) stale merged worktrees (scripts/scratch_report.py)
for p in "$PWD" "${RISCH_PREFLIGHT_SCRATCH:-$HOME/scratch}"; do
  [ -e "$p" ] || continue
  if [ -n "${RISCH_PREFLIGHT_USE_PCT:-}" ]; then u=$RISCH_PREFLIGHT_USE_PCT
  else u=$(df -Pk "$p" 2>/dev/null | awk 'NR == 2 {sub(/%/, "", $5); print $5}'); fi
  case "$u" in ''|*[!0-9]*) echo "preflight: note: cannot read how full $p is: '$u'";;
    *) if [ "$u" -gt 85 ]; then echo "preflight: WARN $p's filesystem is $u % full (above 85 %): see scripts/scratch_report.py"; fi;; esac
done
if stale=$(python3 scripts/scratch_report.py --repo "$PWD" --stale-only --warn-above "${RISCH_PREFLIGHT_STALE_MAX:-3}" 2>/dev/null); then
  w=$(printf '%s\n' "$stale" | sed -n 's/^WARNING: //p')
  [ -n "$w" ] && echo "preflight: WARN $w"
else
  echo "preflight: note: stale merged worktrees not counted (scripts/scratch_report.py failed)"
fi

# test_docs_only.sh when scripts/ changed (or when the changes cannot be determined)
if [ -n "${RISCH_PREFLIGHT_CHANGED:-}" ]; then
  changed=$(cat "$RISCH_PREFLIGHT_CHANGED") || exit 2
  how="the list in RISCH_PREFLIGHT_CHANGED"
elif base=$(git merge-base HEAD origin/main 2>/dev/null); then
  changed=$( { git diff --name-only "$base"; git ls-files --others --exclude-standard; } 2>/dev/null)
  how="changes since the merge-base ${base:0:12} with origin/main"
else
  changed="(unknown)"
  how="changes unknown (no git or no origin/main)"
fi
nscripts=$(printf '%s\n' "$changed" | grep -c '^scripts/')
if [ "$changed" = "(unknown)" ] || [ "$nscripts" -gt 0 ]; then
  echo "preflight: running test_docs_only.sh ($how: $nscripts file(s) under scripts/)"
  check "test_docs_only.sh (scripts/ changed)" bash scripts/test_docs_only.sh
else
  echo "preflight: skip test_docs_only.sh ($how: nothing under scripts/)"
fi

if [ ${#fails[@]} -eq 0 ]; then echo "preflight: passed"; exit 0; fi
echo "preflight: FAILED: ${fails[*]}"
exit 1
