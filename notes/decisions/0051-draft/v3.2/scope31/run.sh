#!/bin/bash
cd ~/scratch/adr51/v3
for n in "" 2 3 4 5; do
  cat Base.lean t/scope31/ProbeS${n}_body.lean > t/scope31/P$n.lean
  (cd ~/scratch/wt-adr55amS && timeout 14000 systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 nice -n 19 lake env lean ~/scratch/adr51/v3/t/scope31/P$n.lean > ~/scratch/adr51/v3/t/scope31/P$n.out 2>&1; echo "P$n rc=$?") &
done
wait
for n in "" 2 3 4 5; do echo "== probe$n.txt"; python3 scope/summarize.py t/scope31/probe$n.txt; done > t/scope31/summary.txt
cat t/scope31/summary.txt | head -80
