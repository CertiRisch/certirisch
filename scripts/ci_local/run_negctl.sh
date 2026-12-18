#!/bin/bash
# Run the real-Lean negative controls of local CI and check that each fails at its intended step
# (lead, 2026-11-11): the type error at "Build with Mathlib cache", `sorry` at the host self-test
# test_preflight.sh (see make_negctl.sh). For each KIND of scripts/ci_local/make_negctl.sh:
#   1. make the broken commit on BASE (make_negctl.sh BASE KIND);
#   2. run scripts/ci_local.sh on it, with the record in a scratch directory (not notes/ci-runs/);
#   3. read the record: the run must be FAILED, and its first non-passing row (host self-tests
#      first, then the container's steps) must be the step `make_negctl.sh --expect KIND` names.
# Prints, per control, the step it failed at. A control that fails at another step, passes, or ends
# in ERROR is an error, not a pass: exit 1. Exit 0 only when both failed where intended.
#
#   scripts/ci_local/run_negctl.sh BASE        # about 10 min (a build each; one gate run at a time)
#   scripts/ci_local/run_negctl.sh --selftest  # the verdict logic on synthetic records (no Lean)
set -u
cd "$(dirname "$(readlink -f "$0")")/../.."
KINDS=${NEGCTL_KINDS:-type-error sorry deleted-module}  # NEGCTL_KINDS: a subset, named explicitly
# (e.g. before the first seed exists, deleted-module cannot run warm; the run then says which ran)
# deleted-module runs warm (T1): with CI_LOCAL_SEED=use, and its record must say "warm from seed"
# (a cold run of it would test nothing about seeds: an error, not a pass)

# verdict RECORD KIND: print "ok <step>" or "error <reason>"; exit 0 / 1
verdict() {
  local rec=$1 kind=$2 want head first
  want=$(scripts/ci_local/make_negctl.sh --expect "$kind") || { echo "error: no intended step for $kind"; return 1; }
  [ -s "$rec" ] || { echo "error: no record"; return 1; }
  head=$(grep -m1 '^## Run ' "$rec")
  case "$head" in
    *": FAILED") ;;
    *) echo "error: the run is not FAILED (${head#*: }); intended to fail at \"$want\""; return 1 ;;
  esac
  # the first row of the record's table (| n | step | status | ...) whose status is not passed
  first=$(awk -F' [|] ' '/^\| / && $3 != "passed" && $3 != "Status" && $3 !~ /^-/ && $3 !~ /^skipped \(no relevant change/ { print $2 "\t" $3; exit }' "$rec")
  if [ -z "$first" ]; then echo "error: FAILED, but no failing row; intended \"$want\""; return 1; fi
  if [ "${first%%$'\t'*}" = "$want" ] && [ "${first#*$'\t'}" = FAILED ]; then
    echo "ok failed at \"$want\" (intended)"; return 0
  fi
  echo "error: failed at \"${first%%$'\t'*}\" (${first#*$'\t'}), intended \"$want\""; return 1
}

if [ "${1:-}" = --selftest ]; then
  T=$(mktemp -d "$HOME/scratch/run_negctl_selftest.XXXXXX")
  fails=0
  rec() {  # rec FILE RESULT ROW...: a record with that result line and those table rows
    local f=$1 r=$2; shift 2
    { printf '# Local CI runs of x\n\n## Run 2026-01-01T00:00:00Z: %s\n\n- Commit: `x`\n\n' "$r"
      printf '| # | Step | Status | Exit | Time (s) |\n|---|------|--------|------|----------|\n'
      printf '%s\n' "$@"; } >"$f"
  }
  check() {  # check NAME WANT(ok|error) KIND FILE
    local out; out=$(verdict "$4" "$3"); local rc=$?
    if { [ "$2" = ok ] && [ $rc -eq 0 ]; } || { [ "$2" = error ] && [ $rc -ne 0 ]; }; then echo "ok   $1 ($out)"
    else echo "FAIL $1: got '$out'"; fails=$((fails + 1)); fi
  }
  H='| H1 | Host self-test: scripts/test_preflight.sh | passed | 0 | 0.8 |'
  rec "$T/a" FAILED "$H" '| 1 | actions/checkout@v4 | passed | 0 | 0.0 |' '| 2 | Build with Mathlib cache | FAILED | 1 | 300.0 |' '| 3 | Reject sorry and admit | skipped |  | 0.0 |'
  check build-intended ok type-error "$T/a"
  check build-not-sorry error sorry "$T/a"
  # sorry: intended at the host self-test test_preflight.sh (lead, 2026-11-11, option 1)
  rec "$T/c" FAILED '| H1 | Host self-test: scripts/test_preflight.sh | FAILED | 1 | 0.8 |' '| H2 | Host self-test: scripts/test_docs_only.sh | skipped |  | 0.0 |'
  check sorry-intended ok sorry "$T/c"
  check host-not-build error type-error "$T/c"
  rec "$T/b" FAILED "$H" '| 2 | Build with Mathlib cache | passed | 0 | 300.0 |' '| 3 | Reject sorry and admit | FAILED | 1 | 0.0 |'
  check sorry-in-container-instead error sorry "$T/b"
  rec "$T/d" passed "$H" '| 2 | Build with Mathlib cache | passed | 0 | 300.0 |'
  check passed-run error type-error "$T/d"
  rec "$T/e" "ERROR (container exit 137: killed, e.g. by the memory cap)" "$H" '| 2 | Build with Mathlib cache | FAILED | 137 | 10.0 |'
  check error-run error type-error "$T/e"
  rec "$T/f" FAILED "$H" '| 2 | Build with Mathlib cache | passed | 0 | 300.0 |' '| 3 | Reject sorry and admit | passed | 0 | 0.0 |' '| 4 | Every Risch/*.lean imported from Risch.lean | FAILED | 1 | 0.1 |'
  check later-step error sorry "$T/f"
  check no-record error sorry "$T/none"
  # the routed check's skip row is not a failure: the first failing row is still the build
  rec "$T/g" FAILED "$H" '| 2 | Build with Mathlib cache | FAILED | 1 | 300.0 |' '| 20 | routecheck (compiled routed check, ADR 0017; local only) | skipped (no relevant change; paths checked against first parent x: Risch/Route/) |  | 0.0 |'
  check routecheck-skip-row ok type-error "$T/g"
  if [ "$fails" -eq 0 ]; then echo "run_negctl selftest: all cases ok"; rm -rf "$T"; exit 0; fi
  echo "run_negctl selftest: $fails case(s) failed; files in $T"; exit 1
fi

[ $# -eq 1 ] || { echo "usage: $0 BASE | --selftest" >&2; exit 2; }
base=$(git rev-parse --verify "$1^{commit}") || exit 2
RD=$(mktemp -d "$HOME/scratch/run_negctl.XXXXXX")
bad=0
for kind in $KINDS; do
  sha=$(scripts/ci_local/make_negctl.sh "$base" "$kind") || { echo "negctl $kind: error: cannot make the commit"; bad=1; continue; }
  if [ "$kind" = deleted-module ]; then
    CI_LOCAL_SEED=use CI_LOCAL_RECORD_DIR="$RD" scripts/ci_local.sh "$sha" >"$RD/$kind.out" 2>&1
  else
    CI_LOCAL_RECORD_DIR="$RD" scripts/ci_local.sh "$sha" >"$RD/$kind.out" 2>&1
  fi
  v=$(verdict "$RD/$sha.md" "$kind"); rc=$?
  if [ "$kind" = deleted-module ] && ! grep -q '^- Build: warm from seed' "$RD/$sha.md" 2>/dev/null; then
    v="error: not warm ($(sed -n 's/^- Build: //p' "$RD/$sha.md" 2>/dev/null)): the control needs a seed"; rc=1
  fi
  echo "negctl $kind ($sha): ${v#ok }"
  [ $rc -eq 0 ] || bad=1
done
echo "records and output: $RD"
echo "controls run: $KINDS"
if [ "$bad" -eq 0 ]; then echo "run_negctl: all controls failed at their intended steps"; exit 0; fi
echo "run_negctl: a control did not fail where intended (an error, not a pass)"; exit 1
