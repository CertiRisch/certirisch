#!/bin/sh
# Draft.lean, then Tests.lean without its import line, into All.lean (compiled as one file).
# `assemble.sh neg` also appends NegTail.lean (the negative controls: each of its guards must fail).
cd "$(dirname "$0")"
{ cat Draft.lean; echo; grep -v '^import ' Tests.lean; } > All.lean
if [ "$1" = neg ]; then { echo; cat NegTail.lean; } >> All.lean; fi
