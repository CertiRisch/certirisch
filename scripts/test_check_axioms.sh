#!/usr/bin/env bash
# Self-test for scripts/check_axioms.sh: feeds it saved audit output and
# checks the exit status and error message. One positive control (clean
# input passes) and three negative controls (sorryAx, the native_decide
# auxiliary axiom, a missing "audited N declarations" line), each of which
# the audit must reject.
set -euo pipefail

cd "$(dirname "$0")/.."

# Fixtures go in ~/scratch, not /tmp (CLAUDE.md rule 8).
mkdir -p "$HOME/scratch"
tmp="$(mktemp -d "$HOME/scratch/check_axioms.XXXXXX")"
trap 'rm -rf "$tmp"' EXIT

bridge="'CompPoly.CPolynomial.toPoly_add' depends on axioms: [propext]
audited 1 CompPoly bridge declarations"

cat >"$tmp/clean.txt" <<EOF
'Risch.ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.noAxioms' depends on axioms: []
audited 2 declarations
$bridge
EOF

cat >"$tmp/sorry.txt" <<EOF
'Risch.ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.bogus' depends on axioms: [propext, sorryAx]
audited 2 declarations
$bridge
EOF

# Lean 4.35 names native_decide's axiom `<decl>._native.native_decide.ax_…`.
cat >"$tmp/native.txt" <<EOF
'Risch.ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.nd' depends on axioms: [Risch.nd._native.native_decide.ax_1_1]
audited 2 declarations
$bridge
EOF

cat >"$tmp/nocount.txt" <<EOF
'Risch.ok' depends on axioms: [propext, Classical.choice, Quot.sound]
$bridge
EOF

fail=0

# expect NAME FILE STATUS [MESSAGE]: STATUS is pass or fail; MESSAGE must
# appear in the script's output.
expect() {
  local name="$1" file="$2" want="$3" msg="${4:-}" out status
  set +e
  out="$(scripts/check_axioms.sh "$file" 2>&1)"
  status=$?
  set -e
  if [[ "$want" == pass && $status -ne 0 ]]; then
    echo "FAIL $name: expected exit 0, got $status"; printf '%s\n' "$out"; fail=1; return
  fi
  if [[ "$want" == fail && $status -eq 0 ]]; then
    echo "FAIL $name: expected nonzero exit, got 0"; printf '%s\n' "$out"; fail=1; return
  fi
  if [[ -n "$msg" ]] && ! grep -qF -- "$msg" <<<"$out"; then
    echo "FAIL $name: output lacks '$msg'"; printf '%s\n' "$out"; fail=1; return
  fi
  echo "ok   $name (exit $status)"
}

expect "clean input passes" "$tmp/clean.txt" pass "axiom audit passed (2 declarations, 1 CompPoly bridge declarations)"
expect "sorryAx rejected" "$tmp/sorry.txt" fail "Risch.bogus depends on disallowed axiom sorryAx"
expect "native_decide axiom rejected" "$tmp/native.txt" fail \
  "Risch.nd depends on disallowed axiom Risch.nd._native.native_decide.ax_1_1"
expect "missing count line rejected" "$tmp/nocount.txt" fail "no declarations were audited"

if [[ $fail -ne 0 ]]; then
  echo "check_axioms.sh self-test FAILED" >&2
  exit 1
fi
echo "check_axioms.sh self-test passed (1 positive, 3 negative controls)"
