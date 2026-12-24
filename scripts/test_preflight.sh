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
#     from e20a78d (the branch tip bf12fef merged; bf12fef, an unpushed gate merge, was pruned by gc on
#     2026-11-29, lead) with e20a78d's statements file and RAT-6c row in today's lemma map, so every error
#     must be that file's (and, as its positive counterpart, passing with 7ad4843's fixed RAT-6c
#     row). Only the row changes: until 2026-11-11 the case used 7ad4843's whole map, which broke
#     when later statements files reached main (5608786, ADR 0014 R3, added Adr8/Adr14Statements);
#   4 (negative) the rows naming the headline `Risch.risch_sound` removed;
#   5 (negative) a `superseded` row pointing to an ID that is not a row;
#   6 (positive) the honest copy passes;
#   7 (positive, scope) a `proved` row naming a `Risch.` declaration that does not exist, but whose
#     final component occurs in the code, passes --text-only: the mode checks existence only through
#     check 1t, a necessary condition, so nobody mistakes it for the full check;
#   7b (negative) check 1t (signed off 2026-12-10): a name whose final component occurs nowhere in the
#     code under Risch/ fails --text-only and pre-flight;
#   8-9 (negative) the user-level hook copy stale, or not run by settings.json;
#   10 (negative) the re-review's bypass `runIB` (ADR 0052 re-review M-1: a classical body behind
#     `@[implemented_by fakeImpl]`, whose `#guard` tests `fakeImpl`) in a Risch/ file: the
#     permanent control of check_no_implemented_by.py;
#   11 (negative) `@[extern]`, inside a multi-attribute list, and `attribute [implemented_by …]`;
#   12 (positive) the names only in comments, docstrings and strings (as Risch/FF/Poly.lean's
#     docstring) pass;
#   13-15 (negative) the ADR 0052 targeted check's cases D (a char literal '"') and E (a raw string
#     with an inner quote) before the attribute, and variants (a `##` raw string, '\'', a '"' in an
#     s! interpolant): each attribute reported at its line;
#   16 (positive) its case G (the attribute text only inside a raw string), primes, bar"x": pass.
#   16b (negative) the scan's prefilter: for each word of its WORDS, a file whose only occurrence of the
#     word is the attribute is still caught (and WORDS is exactly implemented_by, extern);
#   17-18 (negative) check_t8_scope.py: a module under Risch/AlgC/M2/, one under Risch/AlgC/M3/ (ADR 0060),
#     one under Risch/AlgC/M4/ (ADR 0062; the directory need not exist yet), and one under Risch/G5/K/,
#     imported by Risch.lean but not by the T8 binder scan;
#   19 (positive) a module outside the scan's scope (Risch/AlgC/M1/), not imported by the scan: passes;
#   20 (negative, setup) the scan's inScope prefixes changed: exit 2, so preflight fails;
#   21 (negative, the incident) 43bcdf6c's scan file (main before t8-scope-b45): the 41 RB/ modules
#     reported, and check_t8_scope.py exits 1 on that tree alone. Since ADR 0060 the old file fails the
#     prefix check as it stands (exit 2); with the M3 and M4 clauses added, the RB/, M3 and M4 modules
#     are reported.
#   22-26 test_docs_only.sh when scripts/ changed (PROPOSED, 2026-12-07), on a stub test_docs_only.sh:
#     22 (negative) scripts/ changed, the stub fails: preflight fails; 23 (positive) scripts/ changed, the
#     stub passes; 24 (positive, skip) only notes/ changed: the failing stub is not run; 25 (negative)
#     changes unknown (no git, no list): it runs anyway; 26 (negative, the incident, real git and the real
#     test_docs_only.sh) a detached worktree of HEAD with test_run_tests.py mentioning scripts/ci_local.sh
#     (gate of 050ce8e5): preflight finds the change since origin/main and fails on the tripwire.
#     The replay adds a string constant, not a comment: the tripwire follows names in string constants
#     and shell code lines only, so a comment naming ci_local.sh would not reproduce the incident.
#   27 (negative, the incident; then positive) 5c42b846's RISCH-0051-18 row (six deleted declarations;
#     the gate of 81f886b3 failed on them) in today's map: exactly those six errors, pre-flight fails;
#     3f400d4a's fixed row passes.
#   28-33 free disk space (signed off by the lead, 2026-12-16): 28 (negative) 99 GiB free: fails; 29 (positive, boundary)
#     exactly 100 GiB: passes; 30 (positive) the real df, minimum 0: passes and prints a size; 31 (negative)
#     the real df, minimum 1,000,000 GiB: fails (so the real path is read, not skipped); 32 (negative) an
#     unreadable size ('12a'): fails; 33 (negative) a minimum that is not a number: fails. Every other case
#     gets a fake 10 TiB free (RISCH_PREFLIGHT_AVAIL_KIB), so a nearly full host does not fail them.
#   Cases 1-21 and 27 get an empty change list (RISCH_PREFLIGHT_CHANGED), so only 22-26 run the check.
set -u
cd "$(dirname "$(readlink -f "$0")")/.."
ROOT=$PWD
mkdir -p "$HOME/scratch"
T=$(mktemp -d "$HOME/scratch/test_preflight.XXXXXX")
# standing cleanup rule 2 (lead, 2026-12-20): the work dir goes on every exit, an interrupt included,
# unless the run ends with failures (T_KEEP=1), which keep it for diagnosis (scripts/scratch_sweep.sh
# removes it after 3 days)
T_KEEP=0
t_cleanup() { if [ "${T_KEEP:-0}" = 1 ]; then echo "$(basename "$0") failed, $(date -Is)" >"$T/.selftest-failed" 2>/dev/null; else rm -rf "$T"; fi; }
trap t_cleanup EXIT
trap 'exit 143' TERM
trap 'exit 130' INT
trap 'exit 129' HUP
fails=0

fresh() {  # fresh NAME: a copy of what tier 0 reads, in $T/NAME
  local d="$T/$1"
  mkdir -p "$d/notes"
  cp -r Risch Risch.lean Test scripts .github "$d/"
  cp notes/lemma-map.md notes/known-debt.md "$d/notes/"
  cp -r notes/decisions "$d/notes/"  # check 7 reads the ADR file names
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
# the user-level hook check: every case gets a valid fake install (home and reference under $T),
# so only cases 8-9 test it
export RISCH_HOOK_HOME="$T/home" RISCH_HOOK_REF="$T/hook-ref.py"
cp scripts/hooks/no_pattern_kill.py "$RISCH_HOOK_REF"
python3 scripts/hooks/install_user_hook.py --home "$RISCH_HOOK_HOME" --ref-file "$RISCH_HOOK_REF" >/dev/null \
  || { echo "FAIL setup: fake user-level hook install"; exit 1; }
LM="python3 scripts/check_lemma_map.py --text-only"
: >"$T/nochange.txt"
export RISCH_PREFLIGHT_CHANGED="$T/nochange.txt"
export RISCH_PREFLIGHT_AVAIL_KIB=$((10 * 1024 * 1048576))
# the copies have no git: the lint-baseline check is skipped except in its own cases (lint-baseline-*)
export RISCH_PREFLIGHT_LINT_SKIP=1

# 1. uncommitted sorry
D=$(fresh sorry)
printf '\ntheorem preflightSelftest : (1 : Nat) = 2 := by sorry\n' >>"$D/Risch/Examples/Positive.lean"
expect sorry 1 'FAIL sorry/admit' $PF

# known-debt entry IDs (lead, 2026-12-17): a numbered entry above 55 fails tier 0; a dated ID passes
D=$(fresh known-debt-56)
printf '\n## 56. The next number\n\n- **What:** x.\n' >>"$D/notes/known-debt.md"
expect known-debt-56 1 'FAIL known-debt entry IDs' $PF
D=$(fresh known-debt-id)
printf '\n## 2026-12-17-preflight-selftest. A dated entry\n\n- **What:** x.\n' >>"$D/notes/known-debt.md"
expect known-debt-id 0 'ok   known-debt entry IDs' $PF

# 2. a Risch/ file not imported from Risch.lean
D=$(fresh unimported)
printf 'theorem preflightOrphan : True := trivial\n' >"$D/Risch/PreflightOrphan.lean"
expect unimported 1 'FAIL check_imports.py' $PF

# 3. bf12fef replayed through e20a78d, the branch tip it merged (bf12fef itself was pruned by gc on
#    2026-11-29; e20a78d and 7ad4843 are kept referenced by refs/keep/test_preflight-rat6c-{before,fixed}, rule 12):
#    its Test/Adr7Statements.lean with its RAT-6c row (before the fix) in today's
#    lemma map fails, and only on that file; the same statements with 7ad4843's fixed RAT-6c row
#    pass, so the row is the cause. Only the row is swapped, so later statements files (and their
#    rows in today's map) do not affect the case.
# rat6c COMMIT: today's map in $D with its RAT-6c row replaced by COMMIT's (exactly one such row in each)
rat6c() {
  python3 - "$D/notes/lemma-map.md" "$(git show "$1:notes/lemma-map.md" | grep '^| RAT-6c |')" <<'PY' || exit 2
import sys
path, row = sys.argv[1], sys.argv[2]
lines = open(path, encoding="utf-8").read().split("\n")
hits = [i for i, l in enumerate(lines) if l.startswith("| RAT-6c |")]
if len(hits) != 1 or "\n" in row or not row.startswith("| RAT-6c |"):
    sys.exit(f"rat6c: expected one RAT-6c row in each map, got {len(hits)}")
lines[hits[0]] = row
open(path, "w", encoding="utf-8").write("\n".join(lines))
PY
}
D=$(fresh e20a78d)
git show e20a78d:Test/Adr7Statements.lean >"$D/Test/Adr7Statements.lean"
rat6c e20a78d
if cmp -s notes/lemma-map.md "$D/notes/lemma-map.md"; then
  echo "FAIL e20a78d: swapping in e20a78d's RAT-6c row changed nothing"; fails=$((fails + 1)); fi
expect e20a78d-text-only 1 'Adr7Statements.lean: signed-off statement .*has no `proved` row' $LM
# every error is e20a78d's (Test/Adr7Statements.lean): no unrelated failure satisfies this case
others=$(cd "$D" && $LM 2>&1 | grep '^error' | grep -vc 'Adr7Statements.lean: signed-off statement')
if [ "$others" -eq 0 ]; then echo "ok   e20a78d-only-its-errors"
else echo "FAIL e20a78d-only-its-errors: $others error(s) not about Adr7Statements.lean"; fails=$((fails + 1)); fi
expect e20a78d-preflight 1 'FAIL check_lemma_map.py --text-only' $PF
rat6c 7ad4843
expect e20a78d-fixed 0 'text-only check passed' $LM

# 4. a headline's rows removed
D=$(fresh headline)
grep -v '`Risch.risch_sound`' notes/lemma-map.md >"$D/notes/lemma-map.md"
expect headline 1 'headline `Risch.risch_sound` has no `proved` row' $LM

# 5. a superseded row pointing to an ID that is not a row
D=$(fresh superseded)
printf '| INF-ZZ1 | x | y | an old name, replaced | `superseded` → NOPE-99 |\n' >>"$D/notes/lemma-map.md"
expect superseded-bad-id 1 'superseded by `NOPE-99`, which is not a row' $LM

# 6. the honest copy passes
D=$(fresh honest)
expect honest 0 'preflight: passed' $PF

# 7. --text-only's existence check is only check 1t (a necessary condition): a name that does not
#    exist, but whose final component (`mul`) occurs in the code, passes; the gate's full check
#    rejects it
D=$(fresh unknown-name)
printf '| RISCH-0030-999 | x | y | `Risch.PreflightNoSuchNs.mul` | `proved` |\n' >>"$D/notes/lemma-map.md"
expect text-only-skips-existence 0 'full existence, axioms and external names NOT checked' $LM

# 7b. check 1t (signed off 2026-12-10): a name whose final component occurs nowhere in the code
D=$(fresh unknown-final)
printf '| RISCH-0030-999 | x | y | `Risch.preflightNoSuchDeclaration_xyz` | `proved` |\n' >>"$D/notes/lemma-map.md"
expect check1t-unknown-final 1 '`preflightNoSuchDeclaration_xyz` occurs nowhere in the code' $LM
expect check1t-unknown-final-preflight 1 'FAIL check_lemma_map.py --text-only' $PF

# 8. the user-level hook copy is stale (main's hook changed, no refresh): pre-flight fails
D=$(fresh hook-stale)
printf '\n# changed on main\n' >>"$RISCH_HOOK_REF"
expect hook-stale 1 'FAIL user-level hook' $PF
cp scripts/hooks/no_pattern_kill.py "$RISCH_HOOK_REF"

# 9. settings.json without the hook's entry: pre-flight fails
D=$(fresh hook-no-entry)
cp "$RISCH_HOOK_HOME/.claude/settings.json" "$T/settings.keep"
printf '{"theme": "dark"}\n' >"$RISCH_HOOK_HOME/.claude/settings.json"
expect hook-no-entry 1 'FAIL user-level hook' $PF
cp "$T/settings.keep" "$RISCH_HOOK_HOME/.claude/settings.json"

# 10. the re-review's runIB (ADR 0052 re-review M-1) in a Risch/ file, imported: pre-flight fails
D=$(fresh implemented-by)
cat >"$D/Risch/PreflightIB.lean" <<'LEAN'
import Mathlib
noncomputable def choiceBody (n : Nat) : Bool :=
  haveI := Classical.propDecidable
  if ∃ m, m * m = n then true else false
def fakeImpl (_ : Nat) : Bool := false
@[implemented_by fakeImpl] def runIB (n : Nat) : Bool := choiceBody n
LEAN
printf 'import Risch.PreflightIB\n' >>"$D/Risch.lean"
expect implemented-by 1 'FAIL no implemented_by/extern' $PF
expect implemented-by-names 1 'Risch/PreflightIB.lean:6: @\[implemented_by\]' python3 scripts/check_no_implemented_by.py

# 11. @[extern] in a multi-attribute list, and the `attribute [...]` form, each reported
D=$(fresh extern)
cat >"$D/Risch/PreflightExt.lean" <<'LEAN'
def g (n : Nat) : Nat := n
@[inline, extern "lean_g"] def f (n : Nat) : Nat := n
attribute [implemented_by g] Nat.succ
LEAN
printf 'import Risch.PreflightExt\n' >>"$D/Risch.lean"
expect extern-list 1 'PreflightExt.lean:2: @\[extern\]' python3 scripts/check_no_implemented_by.py
expect attribute-form 1 'PreflightExt.lean:3: @\[implemented_by\]' python3 scripts/check_no_implemented_by.py

# 12. the names in comments, docstrings and strings only: passes
D=$(fresh implemented-by-comments)
cat >"$D/Risch/PreflightCmt.lean" <<'LEAN'
/-- no `@[implemented_by f]` here /- nor @[extern "x"] -/ -/
def h (n : Nat) : String := "@[implemented_by f]" -- @[extern "y"]
LEAN
printf 'import Risch.PreflightCmt\n' >>"$D/Risch.lean"
expect implemented-by-comments 0 'no implemented_by/extern in Risch/' python3 scripts/check_no_implemented_by.py

# 13-16: the ADR 0052 targeted check's text-scan cases (~/scratch/review-adr52v3/a/case{D,E}.lean;
# lead, 2026-11-21). Case F (an attribute macro) is beyond any text scan: the Lean check catches it
# (scripts/test_no_implemented_by_lean.py, which also runs D, E and G against the environment).
D=$(fresh scan-cases)
CASE="$D/Risch/PreflightCase.lean"
scan() { expect "$1" "$2" "$3" python3 scripts/check_no_implemented_by.py; }
# 13. D: a char literal '"' before the attribute (evaded the scan at 21296ecc)
cat >"$CASE" <<'LEAN'
def fakeImpl (_ : Nat) : Bool := false
def q : Char := '"'
@[implemented_by fakeImpl] def runD (n : Nat) : Bool := n == 4
def s1 := "x"
LEAN
scan case-D-char-literal 1 'PreflightCase.lean:3: @\[implemented_by\]'
# 14. E: a raw string with an inner quote before the attribute (evaded the scan at 21296ecc)
cat >"$CASE" <<'LEAN'
def fakeImpl (_ : Nat) : Bool := false
def s2 := r#"a"b"#
@[implemented_by fakeImpl] def runE (n : Nat) : Bool := n == 4
def s3 := "c"
LEAN
scan case-E-raw-string 1 'PreflightCase.lean:3: @\[implemented_by\]'
# 15. variants: a `##` raw string, the char literal '\'', a '"' inside an s! interpolant
cat >"$CASE" <<'LEAN'
def s := r##"a"#b"##
@[implemented_by g] def f1 := 1
def c : Char := '\''
@[extern "x"] def f2 := 1
def t := s!"{'"'}"
@[implemented_by g] def f3 := 1
def u := "v"
LEAN
scan raw-hash2 1 'PreflightCase.lean:2: @\[implemented_by\]'
scan char-escaped-quote 1 'PreflightCase.lean:4: @\[extern\]'
scan interpolant-char 1 'PreflightCase.lean:6: @\[implemented_by\]'
# 16. G: the attribute text only inside a raw string passes (the scan's false positive at
#     21296ecc); primes (x') and a string after an identifier ending in r (bar"x") do not lex as
#     char literals or raw strings
cat >"$CASE" <<'LEAN'
def s := r#"x" @[implemented_by g] "y"#
def x' := 1
def bar := x' + 1
def w := (bar"x", "@[extern \"q\"]")
LEAN
scan case-G-raw-string-text 0 'no implemented_by/extern in Risch/'
# 16b. the prefilter (the lead, 2026-12-21): for each word of the scan's WORDS, read from the script, a file whose
#      only occurrence of that word is the attribute itself is still caught (the copy's other files contain none,
#      so a prefilter that missed the word would skip this file and pass). Removing a word from the prefilter alone
#      fails this case for that word.
WORDS=$(cd "$D" && python3 -c 'import sys; sys.path.insert(0, "scripts"); import check_no_implemented_by as c; print(" ".join(c.WORDS))')
if [ "$WORDS" != "implemented_by extern" ]; then
  echo "FAIL prefilter-words: WORDS is '$WORDS', wanted 'implemented_by extern'"; fails=$((fails + 1))
fi
for w in $WORDS; do
  printf 'def g (n : Nat) : Nat := n\n@[%s g] def f (n : Nat) : Nat := n\n' "$w" >"$CASE"
  scan "prefilter-$w" 1 "PreflightCase.lean:2: @\\[$w\\]"
done

# 17-18. an in-scope module the T8 binder scan does not import (Risch.lean does, so only P1 fails)
for sub in AlgC/M2/RB AlgC/M3 AlgC/M4 G5/K Algebraic/Generic/AlgC/M2 Algebraic/Generic/AlgC/M3 Algebraic/Generic/AlgC/M4 Algebraic/Generic/G5/K; do
  D=$(fresh "t8-scope-${sub//\//-}")
  mod="Risch.${sub//\//.}.PreflightT8Orphan"
  mkdir -p "$D/Risch/$sub"  # Risch/AlgC/M4/ has no module on main yet
  printf 'import Risch.Lint.DroppedHyp\ntheorem preflightT8Orphan : True := trivial\n' >"$D/Risch/$sub/PreflightT8Orphan.lean"
  printf 'import %s\n' "$mod" >>"$D/Risch.lean"
  expect "t8-scope-${sub//\//-}" 1 'FAIL T8 binder scan scope' $PF
  expect "t8-scope-${sub//\//-}-names-it" 1 "Risch/$sub/PreflightT8Orphan.lean" python3 scripts/check_t8_scope.py
done

# 19. outside the scope: not the scan's business
D=$(fresh t8-scope-outside)
printf 'import Risch.Lint.DroppedHyp\ntheorem preflightT8Outside : True := trivial\n' >"$D/Risch/AlgC/M1/PreflightT8Outside.lean"
printf 'import Risch.AlgC.M1.PreflightT8Outside\n' >>"$D/Risch.lean"
expect t8-scope-outside 0 'preflight: passed' $PF

# 20. the scan's scope changed without this check: a setup error, and preflight fails
D=$(fresh t8-scope-drift)
sed -i 's/(`Risch.AlgC.M2).isPrefixOf/(`Risch.AlgC).isPrefixOf/' "$D/Test/Adr57K03Binders.lean"
expect t8-scope-drift 2 'setup error: the scan.s inScope prefixes' python3 scripts/check_t8_scope.py
expect t8-scope-drift-preflight 1 'FAIL T8 binder scan scope' $PF

# 21. the incident: 43bcdf6c's scan file (kept: it is on main's history) misses B4/B5's 41 RB/ modules
D=$(fresh t8-scope-43bcdf6c)
git show 43bcdf6c:Test/Adr57K03Binders.lean >"$D/Test/Adr57K03Binders.lean"
# as it stood, the old file now fails the prefix check; with only the M3 and M4 clauses added (ADR 0060,
# ADR 0062) it misses the 41 RB/ modules, M3's and M4's, and names an RB/ one
expect t8-scope-43bcdf6c-prefixes 2 'setup error: the scan.s inScope prefixes' python3 scripts/check_t8_scope.py
sed -i 's/^      (`Risch.AlgC.M2).isPrefixOf env.header.moduleNames\[i.toNat\]!$/& ||\n      (`Risch.AlgC.M3).isPrefixOf env.header.moduleNames[i.toNat]! ||\n      (`Risch.AlgC.M4).isPrefixOf env.header.moduleNames[i.toNat]!/' "$D/Test/Adr57K03Binders.lean"
# and the four Risch.Algebraic.Generic clauses (the generic move; lead, 2026-12-24)
sed -i 's/^      (`Risch.AlgC.M4).isPrefixOf env.header.moduleNames\[i.toNat\]!$/& ||\n      (`Risch.Algebraic.Generic.G5.K).isPrefixOf env.header.moduleNames[i.toNat]! ||\n      (`Risch.Algebraic.Generic.AlgC.M2).isPrefixOf env.header.moduleNames[i.toNat]! ||\n      (`Risch.Algebraic.Generic.AlgC.M3).isPrefixOf env.header.moduleNames[i.toNat]! ||\n      (`Risch.Algebraic.Generic.AlgC.M4).isPrefixOf env.header.moduleNames[i.toNat]!/' "$D/Test/Adr57K03Binders.lean"
nm34=$(find Risch/AlgC/M3 Risch/AlgC/M4 -name '*.lean' 2>/dev/null | wc -l)
# an RB/ module added after 43bcdf6c can never be imported by its scan file: each adds one missing module
# (lead, 2026-12-20, after record 30ee78d1: c7a-speed's two new RB/ modules made the count 493, not 491)
nrbnew=$(comm -13 <(git ls-tree -r --name-only 43bcdf6c -- Risch/AlgC/M2/RB | grep '\.lean$' | sort) \
                  <(find Risch/AlgC/M2/RB -name '*.lean' | sort) | wc -l)
# an RB/ module the old scan file now reaches only through Risch.GK (which postdates it) is no longer
# missing: each removes one (lead, 2026-12-23, ADR 0065 §28.54: adr65-gk6's M2.Descent imports
# GK.BC.Descent, which imports RB/DivBCK and through it RB/BCK)
nrbgk=$(cd "$D" && python3 - <<'PYGK'
import collections, sys
from pathlib import Path
sys.path.insert(0, "scripts")
import check_t8_scope as c
def reach(skip_gk):
    seen, todo = set(), list(c.imports(Path("Test/Adr57K03Binders.lean")))
    while todo:
        m = todo.pop()
        if m in seen or not m.startswith("Risch") or (skip_gk and m.startswith("Risch.GK")):
            continue
        seen.add(m)
        p = Path(m.replace(".", "/") + ".lean")
        if p.exists():
            todo.extend(c.imports(p))
    return seen
rb = lambda s: {m for m in s if m.startswith("Risch.AlgC.M2.RB.")}
print(len(rb(reach(False)) - rb(reach(True))))
PYGK
)
# an in-scope module under Risch/Algebraic/Generic (the generic move) that the old scan file does not reach is
# missing: each adds one
ngen=$(cd "$D" && python3 - <<'PYGEN'
import sys
from pathlib import Path
sys.path.insert(0, "scripts")
import check_t8_scope as c
seen, todo = set(), list(c.imports(Path("Test/Adr57K03Binders.lean")))
while todo:
    m = todo.pop()
    if m in seen or not m.startswith("Risch"):
        continue
    seen.add(m)
    p = Path(m.replace(".", "/") + ".lean")
    if p.exists():
        todo.extend(c.imports(p))
gen = {str(p)[:-5].replace("/", ".") for d in ("G5/K", "AlgC/M2", "AlgC/M3", "AlgC/M4")
       for p in Path("Risch/Algebraic/Generic", d).rglob("*.lean")}
print(len(gen - seen))
PYGEN
)
expect t8-scope-43bcdf6c 1 "^check_t8_scope: $((41 - nrbgk + nrbnew + nm34 + ngen)) module\\(s\\)" python3 scripts/check_t8_scope.py
# control: the count that ignores the modules reached through Risch.GK must not match when there are some
if [ "$nrbgk" -gt 0 ]; then
  out=$(cd "$D" && python3 scripts/check_t8_scope.py 2>&1)
  if printf '%s\n' "$out" | grep -Eq "^check_t8_scope: $((41 + nrbnew + nm34 + ngen)) module\\(s\\)"; then
    echo "FAIL t8-scope-43bcdf6c-gk: the count without the $nrbgk RB/ module(s) reached through Risch.GK matched"; fails=$((fails + 1))
  else echo "ok   t8-scope-43bcdf6c-gk ($nrbgk RB/ module(s) reached through Risch.GK; $((41 + nrbnew + nm34 + ngen)) rejected)"; fi
fi
# control: when RB/ has new modules, the count without them (nrbnew forced to 0) must not match
if [ "$nrbnew" -gt 0 ]; then
  out=$(cd "$D" && python3 scripts/check_t8_scope.py 2>&1)
  if printf '%s\n' "$out" | grep -Eq "^check_t8_scope: $((41 - nrbgk + nm34 + ngen)) module\\(s\\)"; then
    echo "FAIL t8-scope-43bcdf6c-nonew: the count without the $nrbnew new RB/ module(s) matched"; fails=$((fails + 1))
  else echo "ok   t8-scope-43bcdf6c-nonew ($nrbnew new RB/ module(s); $((41 - nrbgk + nm34 + ngen)) rejected)"; fi
fi
# control: when generic in-scope modules are missed, the count without them (ngen forced to 0) must not match
if [ "$ngen" -gt 0 ]; then
  out=$(cd "$D" && python3 scripts/check_t8_scope.py 2>&1)
  if printf '%s\n' "$out" | grep -Eq "^check_t8_scope: $((41 - nrbgk + nrbnew + nm34)) module\\(s\\)"; then
    echo "FAIL t8-scope-43bcdf6c-nogen: the count without the $ngen generic module(s) matched"; fails=$((fails + 1))
  else echo "ok   t8-scope-43bcdf6c-nogen ($ngen generic module(s) missed; $((41 - nrbgk + nrbnew + nm34)) rejected)"; fi
fi
expect t8-scope-43bcdf6c-rb 1 'Risch/AlgC/M2/RB/Run2.lean' python3 scripts/check_t8_scope.py

# 22-25. test_docs_only.sh when scripts/ changed, with a stub test_docs_only.sh
printf 'scripts/run_tests.py\nnotes/x.md\n' >"$T/scripts_changed.txt"
printf 'notes/x.md\nRisch/Foo.lean\n' >"$T/notes_changed.txt"
D=$(fresh docsonly-fails); printf 'echo "stub test_docs_only: FAIL"; exit 1\n' >"$D/scripts/test_docs_only.sh"
RISCH_PREFLIGHT_CHANGED="$T/scripts_changed.txt" expect docsonly-scripts-changed-fails 1 \
  'preflight: FAIL test_docs_only.sh \(scripts/ changed\)' bash $PF
D=$(fresh docsonly-passes); printf 'echo "stub test_docs_only: ok"\n' >"$D/scripts/test_docs_only.sh"
RISCH_PREFLIGHT_CHANGED="$T/scripts_changed.txt" expect docsonly-scripts-changed-passes 0 \
  'preflight: ok   test_docs_only.sh \(scripts/ changed\)' bash $PF
D=$(fresh docsonly-skip); printf 'echo "stub test_docs_only: FAIL"; exit 1\n' >"$D/scripts/test_docs_only.sh"
RISCH_PREFLIGHT_CHANGED="$T/notes_changed.txt" expect docsonly-skip 0 \
  'preflight: skip test_docs_only.sh \(the list in RISCH_PREFLIGHT_CHANGED: nothing under scripts/\)' bash $PF
D=$(fresh docsonly-unknown); printf 'echo "stub test_docs_only: FAIL"; exit 1\n' >"$D/scripts/test_docs_only.sh"
RISCH_PREFLIGHT_CHANGED= expect docsonly-unknown-runs 1 \
  'preflight: running test_docs_only.sh \(changes unknown \(no git or no origin/main\)' bash $PF

# lint baseline (lead, 2026-12-19): in a detached worktree of HEAD, against HEAD's baseline, unchanged passes
# and an added entry fails
WT="$T/lintbase-wt"
if git -C "$ROOT" worktree add -q --detach "$WT" HEAD 2>/dev/null; then
  cp "$ROOT/scripts/check_lint_baseline.py" "$WT/scripts/"
  cp "$ROOT/scripts/ci_local/preflight.sh" "$WT/scripts/ci_local/preflight.sh"
  D="$WT"
  RISCH_PREFLIGHT_LINT_SKIP= RISCH_PREFLIGHT_LINT_BASE=HEAD expect lint-baseline-unchanged 0 \
    'preflight: ok   lint baseline only shrinks' bash $PF
  sed -i 's/^\]$/  (`Risch.PreflightSelftest.t, [`h]),\n]/' "$WT/Risch/Lint/DroppedHypBaseline.lean"
  RISCH_PREFLIGHT_LINT_SKIP= RISCH_PREFLIGHT_LINT_BASE=HEAD expect lint-baseline-grows 1 \
    'preflight: FAIL lint baseline only shrinks' bash $PF
  git -C "$ROOT" worktree remove --force "$WT"
else
  echo "FAIL lint-baseline: cannot create a worktree of HEAD"; fails=$((fails + 1))
fi

# 26. the incident (gate of 050ce8e5), with git and the real test_docs_only.sh: a detached worktree of HEAD
WT="$T/incident-wt"
if git -C "$ROOT" worktree add -q --detach "$WT" HEAD 2>/dev/null; then
  # the incident's code: a string constant naming the local-CI script (comments are not read by the tripwire)
  printf '\n_INCIDENT_050CE8E5 = ("scripts", "ci_local.sh")\n' >>"$WT/scripts/test_run_tests.py"
  cp "$ROOT/scripts/ci_local/preflight.sh" "$WT/scripts/ci_local/preflight.sh"
  D="$WT"
  RISCH_PREFLIGHT_CHANGED= expect docsonly-incident-050ce8e5 1 \
    'running test_docs_only.sh \(changes since the merge-base [0-9a-f]+ with origin/main: [0-9]+ file\(s\) under scripts/\)' bash $PF
  RISCH_PREFLIGHT_CHANGED= expect docsonly-incident-050ce8e5-fails 1 \
    'preflight: FAIL test_docs_only.sh \(scripts/ changed\)' bash $PF
  git -C "$ROOT" worktree remove --force "$WT"
else
  echo "FAIL docsonly-incident-050ce8e5: setup (git worktree add)"; fails=$((fails + 1))
fi

# stale merged worktrees (lead, 2026-12-20; standing cleanup rule 1): with git, in a detached worktree of HEAD
# (this checkout's pre-flight and scratch_report.py copied in): a threshold below any count warns and passes;
# a huge one gives no warning
WT="$T/stale-wt"
if git -C "$ROOT" worktree add -q --detach "$WT" HEAD 2>/dev/null; then
  cp "$ROOT/scripts/ci_local/preflight.sh" "$WT/scripts/ci_local/preflight.sh"
  cp "$ROOT/scripts/scratch_report.py" "$WT/scripts/scratch_report.py"
  D="$WT"
  RISCH_PREFLIGHT_STALE_MAX=-1 expect stale-warn 0 'preflight: WARN [0-9]+ stale merged worktrees \(more than -1\)' bash $PF
  RISCH_PREFLIGHT_STALE_MAX=1000000 expect stale-nowarn 0 'preflight: passed' bash $PF
  o=$(cd "$D" && RISCH_PREFLIGHT_STALE_MAX=1000000 bash $PF 2>&1)
  if ! grep -q 'stale merged worktrees' <<<"$o"; then echo "ok   stale-nowarn-line"
  else echo "FAIL stale-nowarn-line: a stale-worktree warning under a huge threshold"; fails=$((fails + 1)); fi
  git -C "$ROOT" worktree remove --force "$WT"
else
  echo "FAIL stale-warn: setup (git worktree add)"; fails=$((fails + 1))
fi

# 27. check 1t, the incident (gate of 81f886b3, 2026-12-10): 5c42b846's RISCH-0051-18 row, citing six
#     declarations its branch had deleted, in today's map with today's Risch/: --text-only reports
#     exactly those six, and pre-flight fails; with 3f400d4a's fixed row it passes. 5c42b846 and
#     3f400d4a are on main (the merge of tb-debt27-s34).
row0051() {
  python3 - "$D/notes/lemma-map.md" "$(git show "$1:notes/lemma-map.md" | grep '^| RISCH-0051-18 |')" <<'PY' || exit 2
import sys
path, row = sys.argv[1], sys.argv[2]
lines = open(path, encoding="utf-8").read().split("\n")
hits = [i for i, l in enumerate(lines) if l.startswith("| RISCH-0051-18 |")]
if len(hits) != 1 or "\n" in row or not row.startswith("| RISCH-0051-18 |"):
    sys.exit(f"row0051: expected one RISCH-0051-18 row in each map, got {len(hits)}")
lines[hits[0]] = row
open(path, "w", encoding="utf-8").write("\n".join(lines))
PY
}
D=$(fresh d27-lemma-names)
row0051 5c42b846
n6=$(cd "$D" && $LM 2>&1 | grep -c '^error: line [0-9]* (RISCH-0051-18): `Risch\.S2b\.\(buildFQ_FrInv\|reached_IntInv\|bstep_go_EV\|bstep_rescaleE_int\|expConst_same\|exp_args_noEL\)`: .* occurs nowhere in the code')
nall=$(cd "$D" && $LM 2>&1 | grep -c '^error')
if [ "$n6" -eq 6 ] && [ "$nall" -eq 6 ]; then echo "ok   d27-lemma-names-six (6 errors, all the incident's)"
else echo "FAIL d27-lemma-names-six: $n6 of the six names reported, $nall errors in all"; fails=$((fails + 1)); fi
expect d27-lemma-names-preflight 1 'FAIL check_lemma_map.py --text-only' $PF
row0051 3f400d4a
expect d27-lemma-names-fixed 0 'text-only check passed' $LM

# 28-33. free disk space
D=$(fresh disk)
RISCH_PREFLIGHT_AVAIL_KIB=$((99 * 1048576)) expect disk-low 1 'FAIL disk space' $PF
RISCH_PREFLIGHT_AVAIL_KIB=$((100 * 1048576)) expect disk-boundary 0 'ok   disk space' $PF
RISCH_PREFLIGHT_AVAIL_KIB= RISCH_PREFLIGHT_MIN_FREE_GIB=0 expect disk-real 0 'GiB free \(minimum 0 GiB\)' $PF
RISCH_PREFLIGHT_AVAIL_KIB= RISCH_PREFLIGHT_MIN_FREE_GIB=1000000 expect disk-real-low 1 'FAIL disk space' $PF
RISCH_PREFLIGHT_AVAIL_KIB=12a expect disk-unreadable 1 "cannot read the free space of .*'12a'" $PF
RISCH_PREFLIGHT_MIN_FREE_GIB=lots expect disk-bad-min 1 'is not a number' $PF
# warnings (lead, 2026-12-20): above 85 % full warns but passes; at 85 % no warning
RISCH_PREFLIGHT_USE_PCT=86 expect disk-warn-86 0 "WARN .*filesystem is 86 % full \\(above 85 %\\)" $PF
RISCH_PREFLIGHT_USE_PCT=85 expect disk-nowarn-85 0 'preflight: passed' $PF
o=$(cd "$D" && RISCH_PREFLIGHT_USE_PCT=85 bash $PF 2>&1)
if ! grep -q 'WARN .*full' <<<"$o"; then echo "ok   disk-nowarn-85-line"
else echo "FAIL disk-nowarn-85-line: a warning at 85 %"; fails=$((fails + 1)); fi

if [ "$fails" -eq 0 ]; then
  echo "test_preflight: all cases ok"
  rm -rf "$T"
else
  T_KEEP=1; echo "test_preflight: $fails case(s) failed; work files in $T"
  exit 1
fi
