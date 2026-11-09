#!/bin/bash
# Self-test of scripts/ci_local/preflight.sh (tier 0) and check_lemma_map.py --text-only
# (run: scripts/test_preflight.sh; no Lean, a few seconds).
#
# Each case runs preflight.sh in a fresh scratch copy of the files tier 0 reads (Risch/,
# Risch.lean, Test/, scripts/, .github/, notes/lemma-map.md; working-tree versions, so uncommitted
# edits are tested), with one change, and checks the exit code and the reason printed:
#   1 (negative) an uncommitted `sorry` in a Risch/ file;
#   2 (negative) a Risch/ file that Risch.lean does not import;
#   3 (negative) a signed-off statement whose lemma has no `proved` row: bf12fef's error, replayed
#     with bf12fef's statements file and lemma map (and, as its positive counterpart, passing with
#     the fixed map of 7ad4843);
#   4 (negative) the rows naming the headline `Risch.risch_sound` removed;
#   5 (negative) a `superseded` row pointing to an ID that is not a row;
#   6 (positive) the honest copy passes;
#   7 (positive, scope) a `proved` row naming a `Risch.` declaration that does not exist passes
#     --text-only: the mode skips existence checks, so nobody mistakes it for the full check.
set -u
cd "$(dirname "$(readlink -f "$0")")/.."
ROOT=$PWD
mkdir -p "$HOME/scratch"
T=$(mktemp -d "$HOME/scratch/test_preflight.XXXXXX")
fails=0

fresh() {  # fresh NAME: a copy of what tier 0 reads, in $T/NAME
  local d="$T/$1"
  mkdir -p "$d/notes"
  cp -r Risch Risch.lean Test scripts .github "$d/"
  cp notes/lemma-map.md "$d/notes/"
  echo "$d"
}

# expect NAME WANT_RC PATTERN CMD...: run CMD in the copy $D; exit code and output must match
expect() {
  local name=$1 want=$2 pat=$3 out rc
  shift 3
  out=$(cd "$D" && "$@" 2>&1); rc=$?
  if [ "$rc" -ne "$want" ]; then
    echo "FAIL $name: exit $rc, wanted $want"; printf '%s\n' "$out" | tail -5 | sed 's/^/    | /'
    fails=$((fails + 1))
  elif ! printf '%s\n' "$out" | grep -Eq "$pat"; then
    echo "FAIL $name: output lacks /$pat/"; printf '%s\n' "$out" | tail -5 | sed 's/^/    | /'
    fails=$((fails + 1))
  else echo "ok   $name (exit $rc)"; fi
}
PF=scripts/ci_local/preflight.sh
LM="python3 scripts/check_lemma_map.py --text-only"

# 1. uncommitted sorry
D=$(fresh sorry)
printf '\ntheorem preflightSelftest : (1 : Nat) = 2 := by sorry\n' >>"$D/Risch/Examples/Positive.lean"
expect sorry 1 'FAIL sorry/admit' $PF

# 2. a Risch/ file not imported from Risch.lean
D=$(fresh unimported)
printf 'theorem preflightOrphan : True := trivial\n' >"$D/Risch/PreflightOrphan.lean"
expect unimported 1 'FAIL check_imports.py' $PF

# 3. bf12fef replayed: its Test/Adr7Statements.lean with its lemma map (the RAT-6c row before the
#    fix) fails; the same statements with the fixed map (7ad4843) pass, so the row is the cause
D=$(fresh bf12fef)
git show bf12fef:Test/Adr7Statements.lean >"$D/Test/Adr7Statements.lean"
git show bf12fef:notes/lemma-map.md >"$D/notes/lemma-map.md"
expect bf12fef-text-only 1 'Adr7Statements.lean: signed-off statement .*has no `proved` row' $LM
expect bf12fef-preflight 1 'FAIL check_lemma_map.py --text-only' $PF
git show 7ad4843:notes/lemma-map.md >"$D/notes/lemma-map.md"
expect bf12fef-fixed 0 'text-only check passed' $LM

# 4. a headline's rows removed
D=$(fresh headline)
grep -v '`Risch.risch_sound`' notes/lemma-map.md >"$D/notes/lemma-map.md"
expect headline 1 'headline `Risch.risch_sound` has no `proved` row' $LM

# 5. a superseded row pointing to an ID that is not a row
D=$(fresh superseded)
printf '| ZZ-1 | x | y | an old name, replaced | `superseded` → NOPE-99 |\n' >>"$D/notes/lemma-map.md"
expect superseded-bad-id 1 'superseded by `NOPE-99`, which is not a row' $LM

# 6. the honest copy passes
D=$(fresh honest)
expect honest 0 'preflight: passed' $PF

# 7. --text-only does not check existence
D=$(fresh unknown-name)
printf '| ZZ-2 | x | y | `Risch.preflightNoSuchDeclaration_xyz` | `proved` |\n' >>"$D/notes/lemma-map.md"
expect text-only-skips-existence 0 'existence, axioms and external names NOT checked' $LM

if [ "$fails" -eq 0 ]; then
  echo "test_preflight: all cases ok"
  rm -rf "$T"
else
  echo "test_preflight: $fails case(s) failed; work files in $T"
  exit 1
fi
