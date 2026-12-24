#!/bin/bash
# Self-test of scripts/ci_local/pregate_t8.sh (P2). Needs a built checkout (Lean; about a minute).
#   1 (positive) no relevant change: skipped, exit 0, and no Lean run;
#   2 (positive) a change under Risch/AlgC/M2/, the honest scan: passed, exit 0;
#   2b (positive) a change under Risch/AlgC/M3/ (ADR 0060): the scan runs and passes, exit 0;
#   2c (positive) a change under Risch/AlgC/M4/ (ADR 0062): the scan runs and passes, exit 0;
#   2d (positive, the generic move, lead 2026-12-24) a change under Risch/Algebraic/Generic/AlgC/M4/: the scan runs
#     and passes, exit 0;
#   3 (negative) the same, with an unlisted binder theorem planted in a copy of the scan file
#     (scanThisFile := true, as scripts/test_adr57k03_scans_binders.py does): FAILED, exit 1, naming it;
#   4 (negative) a change under Risch/G5/K/ and a scan copy with a listed row removed: FAILED, exit 1;
#   4b (negative) a change under Risch/AlgC/M3/ and a scan copy with an M3 row (primeOfRB_spec3) removed:
#     FAILED, exit 1, naming it;
#   4c (negative, ADR 0062: the M4 clause has teeth) a probe module Risch.AlgC.M4.T8Probe with an unlisted
#     RingHom-binder theorem, compiled into this checkout's build directory for the case (removed on exit), and a
#     scan copy importing it: FAILED, exit 1, naming Risch.AlgC.M4.t8Probe;
#   4d (positive, control of 4c) the same, with the scan copy's M4 clauses (and the generic one) and its `Risch.AlgC.M4.*` rows removed
#     (out of scope, they would be "listed but not found"): passed, exit 0, so 4c's failure comes from the M4 clause;
#   4e (negative, ADR 0062 milestone 4's rows, 2026-12-09) a change under Risch/AlgC/M4/ and a scan copy with an M4
#     row (pkPrime) removed: FAILED, exit 1, naming it;
#   4f (negative, the generic move: the Risch.Algebraic.Generic clauses have teeth) a scan copy with the row of
#     Risch.AlgC.M4.P6.aeval_eq_eval₂_map (a theorem in Risch.Algebraic.Generic.AlgC.M4.P6) removed: FAILED, exit 1,
#     naming it (without those clauses it is out of scope, and the copy would pass);
#   5 (negative, setup) an unknown BASE: exit 2;
#   6 (negative, usage) two arguments: exit 2.
set -u
cd "$(dirname "$(readlink -f "$0")")/.."
mkdir -p "$HOME/scratch"
T=$(mktemp -d "$HOME/scratch/test_pregate_t8.XXXXXX")
# standing cleanup rule 2 (lead, 2026-12-20): the work dir goes on every exit, an interrupt included,
# unless the run ends with failures (T_KEEP=1), which keep it for diagnosis (scripts/scratch_sweep.sh
# removes it after 3 days)
T_KEEP=0
t_cleanup() { if [ "${T_KEEP:-0}" = 1 ]; then echo "$(basename "$0") failed, $(date -Is)" >"$T/.selftest-failed" 2>/dev/null; else rm -rf "$T"; fi; }
trap t_cleanup EXIT
trap 'exit 143' TERM
trap 'exit 130' INT
trap 'exit 129' HUP
PG=scripts/ci_local/pregate_t8.sh
fails=0
expect() {  # expect NAME WANT_RC PATTERN CMD...
  local name=$1 want=$2 pat=$3 out rc
  shift 3
  out=$("$@" 2>&1); rc=$?
  if [ "$rc" -ne "$want" ]; then
    echo "FAIL $name: exit $rc, wanted $want"; printf '%s\n' "$out" | tail -5 | sed 's/^/    | /'; fails=$((fails + 1))
  elif ! printf '%s\n' "$out" | grep -Eq "$pat"; then
    echo "FAIL $name: output lacks /$pat/"; printf '%s\n' "$out" | tail -5 | sed 's/^/    | /'; fails=$((fails + 1))
  else echo "ok   $name (exit $rc)"; fi
}

printf 'Risch/AlgC/M1/Run.lean\nlakefile.toml\n' >"$T/none.txt"
printf 'Risch/AlgC/M2/RB/Run2.lean\n' >"$T/m2.txt"
printf 'Risch/G5/K/Ord.lean\n' >"$T/g5k.txt"
printf 'Risch/AlgC/M3/Real.lean\n' >"$T/m3.txt"
printf 'Risch/AlgC/M4/L6.lean\n' >"$T/m4.txt"
printf 'Risch/Algebraic/Generic/AlgC/M4/P6/RamPlace.lean\n' >"$T/gen.txt"

# 1. skipped
expect skipped 0 'pregate_t8: skipped' env RISCH_PREGATE_T8_CHANGED="$T/none.txt" $PG

# 2. honest
expect honest 0 'pregate_t8: passed' env RISCH_PREGATE_T8_CHANGED="$T/m2.txt" $PG
# 2b. a change under Risch/AlgC/M3/ runs the scan too (ADR 0060)
expect honest-m3 0 'relevant change.*Risch/AlgC/M3/Real.lean; running the binder scan' env RISCH_PREGATE_T8_CHANGED="$T/m3.txt" $PG
# 2c. and under Risch/AlgC/M4/ (ADR 0062)
expect honest-m4 0 'relevant change.*Risch/AlgC/M4/L6.lean; running the binder scan' env RISCH_PREGATE_T8_CHANGED="$T/m4.txt" $PG
# 2d. and under Risch/Algebraic/Generic/ (the generic move)
expect honest-generic 0 'relevant change.*Risch/Algebraic/Generic/AlgC/M4/P6/RamPlace.lean; running the binder scan' env RISCH_PREGATE_T8_CHANGED="$T/gen.txt" $PG

# 3. a planted unlisted binder theorem (the scan file scans itself)
sed 's/^def scanThisFile : Bool := false$/def scanThisFile : Bool := true/' Test/Adr57K03Binders.lean >"$T/planted.lean"
grep -q '^def scanThisFile : Bool := true$' "$T/planted.lean" || { echo "FAIL setup: scanThisFile not found"; exit 1; }
python3 - "$T/planted.lean" <<'PY'
import sys
p = sys.argv[1]; s = open(p).read()
anchor = "open Adr57K03Binders in\n#k03_binder_scan"
assert s.count(anchor) == 1
s = s.replace(anchor, "theorem pregateT8Planted (f : ℚ →+* ℚ) : f 1 = 1 := map_one f\n\n" + anchor)
open(p, "w").write(s)
PY
expect planted 1 "not in D-4's list: \[pregateT8Planted\]" \
  env RISCH_PREGATE_T8_CHANGED="$T/m2.txt" RISCH_PREGATE_T8_SCAN="$T/planted.lean" $PG

# 4. a listed row removed (the list must stay exact)
grep -v '^  (`Risch.AlgC.M2.b3_fin_sets, "σ"),' Test/Adr57K03Binders.lean >"$T/norow.lean"
if cmp -s Test/Adr57K03Binders.lean "$T/norow.lean"; then echo "FAIL setup: row not removed"; exit 1; fi
expect row-removed 1 "not in D-4's list: \[Risch.AlgC.M2.b3_fin_sets\]" \
  env RISCH_PREGATE_T8_CHANGED="$T/g5k.txt" RISCH_PREGATE_T8_SCAN="$T/norow.lean" $PG

# 4b. an M3 row removed (ADR 0060): the M3 theorems are scanned
grep -v '^  (`Risch.AlgC.M2.primeOfRB_spec3, "σ"),' Test/Adr57K03Binders.lean >"$T/norow3.lean"
if cmp -s Test/Adr57K03Binders.lean "$T/norow3.lean"; then echo "FAIL setup: M3 row not removed"; exit 1; fi
expect row-removed-m3 1 "not in D-4's list: \[Risch.AlgC.M2.primeOfRB_spec3" \
  env RISCH_PREGATE_T8_CHANGED="$T/m3.txt" RISCH_PREGATE_T8_SCAN="$T/norow3.lean" $PG

# 4f. a moved theorem's row removed (the generic move): theorems under Risch.Algebraic.Generic are scanned
grep -v '^  (`Risch.AlgC.M4.P6.aeval_eq_eval₂_map, "G"),' Test/Adr57K03Binders.lean >"$T/norowgen.lean"
if cmp -s Test/Adr57K03Binders.lean "$T/norowgen.lean"; then echo "FAIL setup: generic row not removed"; exit 1; fi
expect row-removed-generic 1 "not in D-4's list: \[Risch.AlgC.M4.P6.aeval_eq_eval₂_map" \
  env RISCH_PREGATE_T8_CHANGED="$T/gen.txt" RISCH_PREGATE_T8_SCAN="$T/norowgen.lean" $PG

# 4c-4d. the M4 clause (ADR 0062): a probe module under Risch.AlgC.M4 with an unlisted map binder. `lake env`
# resolves every Risch.* module in this checkout's build directory, so the probe's .olean goes there for the case.
PD=.lake/build/lib/lean/Risch/AlgC/M4
if [ -e "$PD/T8Probe.olean" ] || [ -e Risch/AlgC/M4/T8Probe.lean ]; then
  echo "FAIL setup: $PD/T8Probe.olean or Risch/AlgC/M4/T8Probe.lean already exists"; exit 1
fi
mkdir -p "$T/src/Risch/AlgC/M4"
printf 'import Mathlib.Algebra.Ring.Hom.Defs\n\ntheorem Risch.AlgC.M4.t8Probe {R : Type} [CommRing R] (σ : R →+* R) : σ 1 = 1 := map_one σ\n' \
  >"$T/src/Risch/AlgC/M4/T8Probe.lean"
probe_made=
[ -d "$PD" ] || probe_made=dir
mkdir -p "$PD"
trap 'rm -f "$PD/T8Probe.olean" "$PD/T8Probe.ilean"; [ "$probe_made" = dir ] && rmdir "$PD" 2>/dev/null; t_cleanup' EXIT
# under Lean's memory cap, as pregate_t8.sh's own compile (proclimit; test_lean_caps.py checks every lake call)
if ! python3 scripts/proclimit.py --secs 900 --rss-mb 16384 -- \
    lake env lean -R "$T/src" -o "$PD/T8Probe.olean" -i "$PD/T8Probe.ilean" "$T/src/Risch/AlgC/M4/T8Probe.lean"; then
  echo "FAIL setup: the probe module did not compile"; exit 1
fi
awk '/^import /{last=NR} {l[NR]=$0} END{for(i=1;i<=NR;i++){print l[i]; if(i==last) print "import Risch.AlgC.M4.T8Probe"}}' \
  Test/Adr57K03Binders.lean >"$T/probe.lean"
expect probe-m4 1 "not in D-4's list: \[Risch.AlgC.M4.t8Probe\]" \
  env RISCH_PREGATE_T8_CHANGED="$T/m4.txt" RISCH_PREGATE_T8_SCAN="$T/probe.lean" $PG
# M4 out of scope: its clause and its Risch.Algebraic.Generic clause (the generic move) go, the last clause left
# loses its `||`, and every `Risch.AlgC.M4.*` row goes (the moved ones' too: they are out of scope with it)
grep -v -e '^      (`Risch.AlgC.M4).isPrefixOf env.header.moduleNames\[i.toNat\]! ||$' \
        -e '^      (`Risch.Algebraic.Generic.AlgC.M4).isPrefixOf env.header.moduleNames\[i.toNat\]!$' "$T/probe.lean" |
  sed 's/^\(      (`Risch.Algebraic.Generic.AlgC.M3).isPrefixOf env.header.moduleNames\[i.toNat\]!\) ||$/\1/' |
  grep -v '^  (`Risch\.AlgC\.M4\.' >"$T/probe-nom4.lean"
if cmp -s "$T/probe.lean" "$T/probe-nom4.lean"; then echo "FAIL setup: M4 clause not removed"; exit 1; fi
expect probe-m4-unscoped 0 'pregate_t8: passed' \
  env RISCH_PREGATE_T8_CHANGED="$T/m4.txt" RISCH_PREGATE_T8_SCAN="$T/probe-nom4.lean" $PG

# 4e. an M4 row removed (ADR 0062 milestone 4's rows)
grep -v '^  (`Risch.AlgC.M4.pkPrime, "σ"),$' Test/Adr57K03Binders.lean >"$T/rm4.lean"
if cmp -s Test/Adr57K03Binders.lean "$T/rm4.lean"; then echo "FAIL setup: the M4 row pkPrime not removed"; exit 1; fi
expect row-removed-m4 1 "not in D-4's list: \[Risch.AlgC.M4.pkPrime" \
  env RISCH_PREGATE_T8_CHANGED="$T/m4.txt" RISCH_PREGATE_T8_SCAN="$T/rm4.lean" $PG

# 5-6. setup and usage errors
expect bad-base 2 'no merge base with refs/heads/no-such-base-zz' $PG refs/heads/no-such-base-zz
expect usage 2 'usage' $PG a b

if [ "$fails" -eq 0 ]; then rm -rf "$T"; echo "test_pregate_t8: all cases ok"; exit 0; fi
T_KEEP=1; echo "test_pregate_t8: $fails case(s) failed; work files in $T"; exit 1
