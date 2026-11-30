#!/bin/bash
r() { name=$1; shift; ( PYTHONUNBUFFERED=1 systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 -p OOMPolicy=continue -- nice -n 19 python3 /home/claude/scratch/wt-sorryhelper/scripts/mutate_common.py "$@" > ~/scratch/rerun-sorryhelper/$name.out 2>&1; echo "exit $?" >> ~/scratch/rerun-sorryhelper/$name.out ) & }
r adr11A ~/scratch/adr11A/mutants.json --root ~/scratch/wt-hyp-even --strict-listings
r adr38f ~/scratch/adr38f/mutants.json --root ~/scratch/wt-g5c-m3 --strict-listings
r adr44 ~/scratch/adr44/mutants.json --root ~/scratch/wt-adr44 --strict-listings
r adr47 ~/scratch/adr47/mutants.json --root ~/scratch/wt-adr44 --strict-listings --memory-max 14336
r adr57 ~/scratch/adr57/mutants.json --root ~/scratch/wt-adr57 --strict-listings --timeout 900
wait
