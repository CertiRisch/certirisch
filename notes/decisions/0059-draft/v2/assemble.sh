#!/bin/sh
# Draft.lean, then Tests.lean without its import line, into All.lean (compiled as one file).
cd "$(dirname "$0")"
{ cat Draft.lean; echo; grep -v '^import ' Tests.lean; } > All.lean
