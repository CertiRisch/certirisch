#!/bin/bash
# Self-test of scripts/fullsuite.sh's pass/fail logic, on stub steps
# (FULLSUITE_STEPS): run: scripts/test_fullsuite.sh
#   positive control: all steps pass -> exit 0, "suite passed";
#   negative control: a step that prints a success line but exits 3 -> the suite
#   exits non-zero, names that step, and still runs the step after it.
# The end-to-end control on the real steps is FULLSUITE_INJECT=false.
set -u
here="$(dirname "$(readlink -f "$0")")"
logs="$HOME/scratch/test_fullsuite"
# a private lock (fullsuite.sh takes ci_local.sh's): the stub runs must not wait for a gate;
# scripts/test_gate_lock.py tests the lock itself
export CI_LOCAL_DIR="$logs/lockdir"
fail=0

out=$(FULLSUITE_STEPS=selftest-pass FULLSUITE_LOGDIR="$logs" "$here/fullsuite.sh" 2>&1)
rc=$?
if [ "$rc" -eq 0 ] && grep -qx "suite passed" <<<"$out"; then
  echo "ok   all-pass stubs: exit 0"
else
  echo "FAIL all-pass stubs: expected exit 0, got $rc"; printf '%s\n' "$out"; fail=1
fi

out=$(FULLSUITE_STEPS=selftest-fail FULLSUITE_LOGDIR="$logs" "$here/fullsuite.sh" 2>&1)
rc=$?
if [ "$rc" -ne 0 ] && grep -q "STEP FAILED: stub failing (exit 3" <<<"$out" \
   && grep -q "SUITE FAILED: 1 step(s): stub failing" <<<"$out" \
   && grep -q "stub after ran" <<<"$out"; then
  echo "ok   failing stub: exit $rc, step named, later steps still run"
else
  echo "FAIL failing stub: expected nonzero exit naming the step, got $rc"; printf '%s\n' "$out"; fail=1
fi

if [ "$fail" -ne 0 ]; then exit 1; fi
echo "fullsuite.sh self-test passed (1 positive, 1 negative control)"
