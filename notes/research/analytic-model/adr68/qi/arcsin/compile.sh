#!/bin/bash
# Compile the §16 draft (definitions, proofs, point facts, "elementary") from a checkout with a built Risch library.
# Usage: compile.sh OUTDIR   (OUTDIR: a scratch directory for the oleans)
set -e
here=$(cd "$(dirname "$0")" && pwd); root=$(cd "$here/../../../../../.." && pwd); out=$1; mkdir -p "$out"
cp "$here"/{DraftArcsin,ArcProofs,ArcPoints,ArcElementary}.lean "$out"/; cp "$root/Test/Adr70ElemExamples.lean" "$out/ElemEx.lean"
cd "$root"
for m in DraftArcsin ArcProofs ArcPoints ElemEx ArcElementary; do
  scripts/heavy_run.sh --light scripts/capped.sh 12288 -- lake env bash -c \
    'LEAN_PATH="$LEAN_PATH:$1" lean -DautoImplicit=false -R "$1" -o "$1/$2.olean" "$1/$2.lean"' _ "$out" "$m"
  echo "$m ok"
done
