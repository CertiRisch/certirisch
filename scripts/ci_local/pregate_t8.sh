#!/bin/bash
# Pre-gate: the T8 binder scan on the built branch (P2; lead, 2026-12-02). Run it yourself, with
# scripts/ci_local/preflight.sh, before scripts/ci_local/gate_merge.sh (CLAUDE.md rule 12).
#
#   scripts/ci_local/pregate_t8.sh [BASE]        (BASE: default origin/main)
#
# Why: the binder scan (Test/Adr57K03Binders.lean, ADR 0057 amendment D) needs the branch's .oleans,
# so preflight (tier 0, no build; run by gate_merge.sh on a fresh, unbuilt merge worktree) cannot run
# it, and a branch adding unclassified binder theorems failed the gate after 38 minutes (2026-12-02,
# B4+B5) on a check that takes about 30 s. Preflight's check_t8_scope.py (P1) makes the scan's scope
# exact; this runs the scan.
#
# Runs on the checkout this script lives in. If any file changed since the merge base with BASE
# (committed or not) is a .lean file under Risch/G5/K/, Risch/AlgC/M2/, Risch/AlgC/M3/ (ADR 0060; lead,
# 2026-12-03) or Risch/AlgC/M4/ (ADR 0062; lead, 2026-12-08), or the same four under Risch/Algebraic/Generic/
# (the generic move; lead, 2026-12-24), or the scan file itself, it
# compiles the scan file (the branch must be built first) under proclimit: 900 s, 16,384 MB.
# Otherwise it prints `skipped` and exits 0.
# Exit: 0 passed or skipped, 1 the scan failed, 2 usage or setup error (BASE unknown).
# Test hooks (self-test only): RISCH_PREGATE_T8_CHANGED, a file listing the changed paths in place of
# git's; RISCH_PREGATE_T8_SCAN, a scan file in place of Test/Adr57K03Binders.lean.
# Self-test: scripts/test_pregate_t8.sh.
set -u
cd "$(dirname "$(readlink -f "$0")")/../.."
[ $# -le 1 ] || { echo "usage: $0 [BASE]" >&2; exit 2; }
base=${1:-origin/main}
scan=${RISCH_PREGATE_T8_SCAN:-Test/Adr57K03Binders.lean}
[ -f "$scan" ] || { echo "pregate_t8: setup error: no scan file $scan" >&2; exit 2; }

if [ -n "${RISCH_PREGATE_T8_CHANGED:-}" ]; then
  changed=$(cat "$RISCH_PREGATE_T8_CHANGED") || exit 2
else
  mb=$(git merge-base "$base" HEAD 2>/dev/null) || { echo "pregate_t8: setup error: no merge base with $base" >&2; exit 2; }
  changed=$( { git diff --name-only "$mb"; git ls-files --others --exclude-standard; } ) || exit 2
fi
rel=$(printf '%s\n' "$changed" | grep -E '^(Risch/(Algebraic/Generic/)?(G5/K|AlgC/M2|AlgC/M3|AlgC/M4)/.*\.lean|Test/Adr57K03Binders\.lean)$')
if [ -z "$rel" ]; then
  echo "pregate_t8: skipped (no change under Risch/G5/K/, Risch/AlgC/M2/, Risch/AlgC/M3/, Risch/AlgC/M4/ (or the same under Risch/Algebraic/Generic/) or the scan file since $base)"
  exit 0
fi
echo "pregate_t8: $(printf '%s\n' "$rel" | wc -l) relevant change(s), e.g. $(printf '%s\n' "$rel" | head -1); running the binder scan"
# under Lean's memory cap (proclimit, as check_axioms.sh): a stop at the cap or the time limit is
# proclimit's exit 124 with its status line, so it fails like a compile error
out=$(python3 scripts/proclimit.py --secs 900 --rss-mb 16384 -- lake env lean "$scan" 2>&1); rc=$?
printf '%s\n' "$out" | grep -E 'binder scan|reuse scan|error|proclimit: status=(memory|time)' | cut -c1-2000
if [ "$rc" -eq 0 ]; then echo "pregate_t8: passed"; exit 0; fi
echo "pregate_t8: FAILED (the scan's compile exited $rc)"
exit 1
