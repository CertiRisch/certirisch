#!/bin/bash
# Self-test of scripts/ci_local/pregate_t8.sh (P2). Needs a built checkout (Lean; about a minute).
#   1 (positive) no relevant change: skipped, exit 0, and no Lean run;
#   2 (positive) a change under Risch/AlgC/M2/, the honest scan: passed, exit 0;
#   2b (positive) a change under Risch/AlgC/M3/ (ADR 0060): the scan runs and passes, exit 0;
#   3 (negative) the same, with an unlisted binder theorem planted in a copy of the scan file
#     (scanThisFile := true, as scripts/test_adr57k03_scans.py does): FAILED, exit 1, naming it;
#   4 (negative) a change under Risch/G5/K/ and a scan copy with a listed row removed: FAILED, exit 1;
#   4b (negative) a change under Risch/AlgC/M3/ and a scan copy with an M3 row (primeOfRB_spec3) removed:
#     FAILED, exit 1, naming it;
#   5 (negative, setup) an unknown BASE: exit 2;
#   6 (negative, usage) two arguments: exit 2.
set -u
cd "$(dirname "$(readlink -f "$0")")/.."
mkdir -p "$HOME/scratch"
T=$(mktemp -d "$HOME/scratch/test_pregate_t8.XXXXXX")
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

# 1. skipped
expect skipped 0 'pregate_t8: skipped' env RISCH_PREGATE_T8_CHANGED="$T/none.txt" $PG

# 2. honest
expect honest 0 'pregate_t8: passed' env RISCH_PREGATE_T8_CHANGED="$T/m2.txt" $PG
# 2b. a change under Risch/AlgC/M3/ runs the scan too (ADR 0060)
expect honest-m3 0 'relevant change.*Risch/AlgC/M3/Real.lean; running the binder scan' env RISCH_PREGATE_T8_CHANGED="$T/m3.txt" $PG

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

# 5-6. setup and usage errors
expect bad-base 2 'no merge base with refs/heads/no-such-base-zz' $PG refs/heads/no-such-base-zz
expect usage 2 'usage' $PG a b

if [ "$fails" -eq 0 ]; then rm -rf "$T"; echo "test_pregate_t8: all cases ok"; exit 0; fi
echo "test_pregate_t8: $fails case(s) failed; work files in $T"; exit 1
