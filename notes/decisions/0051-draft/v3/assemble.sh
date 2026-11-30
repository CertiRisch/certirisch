#!/bin/sh
# Draft.lean = DraftA with the extra imports after line 4, then partB, partPins, partC
cd "$(dirname "$0")"
{ sed -n 1,4p DraftA.lean
  sed -n 5,14p ../v2/Draft.lean
  sed -n '5,$p' DraftA.lean
  cat partB.lean partPins.lean partC.lean; } > Draft.lean
