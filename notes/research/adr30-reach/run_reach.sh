#!/bin/bash
# Reach of modelCheck (through modelBuild) on the routed Expr corpora; 4 chunks at a time.
cd ~/scratch/wt-adr30
seq 0 11 | xargs -P 4 -I{} sh -c 'python3 scripts/proclimit.py --secs 5400 --rss-mb 8000 -- lake env lean ~/scratch/adr30/probe/Reach{}.lean > ~/scratch/adr30/logs/reach{}.log 2>&1'
echo done
