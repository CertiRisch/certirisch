#!/bin/bash
id=$1
for s in 30 90 150 210 270 330 390 430; do
  echo "=== t=$s" >> samples-$id.txt
  timeout -s INT $s gdb -q -batch -ex "handle SIGINT stop" -ex run -ex "thread apply all bt 200" --args ~/scratch/s2bra/benchpkg/.lake/build/bin/d27 "$id" 2>&1 | grep "lp_risch_" | sed 's/.* in //; s/ (.*//; s/lp_risch_//' | cut -c1-150 >> samples-$id.txt
done
