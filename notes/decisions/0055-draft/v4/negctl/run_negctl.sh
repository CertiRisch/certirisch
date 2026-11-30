#!/bin/bash
# ADR 0055 v4 negative control (re-review H-A): the refuse-everything builder must be rejected at
# `complete`. Usage: run_negctl.sh DRAFT.lean ROOT   (exit 0 iff the control behaves as required)
set -u
D=$(dirname "$0"); OUT=$(mktemp -d "$HOME/scratch/negctl-XXXX")
cat "$1" "$D/trivial_tail.lean" > "$OUT/TrivialTB.lean"
cd "$2" && systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 nice -n 19 \
  lake env lean "$OUT/TrivialTB.lean" > "$OUT/out.txt" 2>&1; rc=$?
grep -v "declaration uses .sorry" "$OUT/out.txt"
echo "lean exit $rc"
L=$(grep -n "complete := fun _ _ _ _ _ _ _ _" "$OUT/TrivialTB.lean" | tail -1 | cut -d: -f1)
if [ "$rc" -ne 0 ] && grep -q "TrivialTB.lean:$L:.*error" "$OUT/out.txt" && \
   [ "$(grep -c ': error' "$OUT/out.txt")" -eq 1 ]; then
  echo "negative control OK: rejected at complete (line $L), and nowhere else"; rm -rf "$OUT"; exit 0
else echo "negative control FAILED (kept $OUT)"; exit 1; fi
