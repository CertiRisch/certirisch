#!/usr/bin/env bash
# Fail if any declaration in Risch/ depends on an axiom other than
# propext, Classical.choice, and Quot.sound. This catches sorryAx and the
# auxiliary axiom native_decide adds (on Lean 4.35 it is named
# `<decl>._native.native_decide.ax_…`, not Lean.ofReduceBool): any axiom
# outside the allowed list fails. Only declarations in `Risch.*` modules
# imported by Risch.lean are audited, not Test/ files.
#
# Test/Axioms.lean prints one line per declaration in a `Risch.*` module and
# per CompPoly bridge lemma the project relies on (ADR 0003):
#   'Name' depends on axioms: [ax1, ax2]
# followed by "audited N declarations" and "audited M CompPoly bridge
# declarations".  We parse those lines here.
#
# Usage: check_axioms.sh [OUTPUT_FILE]
# With OUTPUT_FILE, parse that saved output instead of running Lean
# (scripts/test_check_axioms.sh uses this for its negative controls).
set -euo pipefail

allowed=(propext Classical.choice Quot.sound)

if [[ $# -ge 1 ]]; then
  output="$(cat "$1")"
else
  cd "$(dirname "$0")/.."
  # under Lean's memory cap (proclimit, 16384 MB; CLAUDE.md rule 18): a stop at the cap is
  # proclimit's exit 124 with its `proclimit: status=memory` line, so it fails like a compile error
  if ! output="$(python3 scripts/proclimit.py --secs 14400 --rss-mb 16384 -- \
                 lake env lean Test/Axioms.lean 2>&1)"; then
    printf '%s\n' "$output"
    echo "error: Test/Axioms.lean failed to compile" >&2
    exit 1
  fi
  output="$(grep -v '^proclimit: status=ok ' <<<"$output")"
fi
printf '%s\n' "$output"

count="$(sed -n 's/^audited \([0-9][0-9]*\) declarations$/\1/p' <<<"$output")"
if [[ -z "$count" || "$count" -eq 0 ]]; then
  echo "error: no declarations were audited" >&2
  exit 1
fi

bridge="$(sed -n 's/^audited \([0-9][0-9]*\) CompPoly bridge declarations$/\1/p' <<<"$output")"
if [[ -z "$bridge" || "$bridge" -eq 0 ]]; then
  echo "error: no CompPoly bridge declarations were audited" >&2
  exit 1
fi

bad=0
while IFS= read -r line; do
  name="${line%%\' depends on axioms:*}"
  name="${name#\'}"
  list="${line#*depends on axioms: [}"
  list="${list%]}"
  IFS=',' read -ra axs <<<"$list"
  for ax in "${axs[@]}"; do
    ax="${ax// /}"
    [[ -z "$ax" ]] && continue
    ok=0
    for a in "${allowed[@]}"; do
      [[ "$ax" == "$a" ]] && ok=1
    done
    if [[ $ok -eq 0 ]]; then
      echo "error: $name depends on disallowed axiom $ax" >&2
      bad=1
    fi
  done
done < <(grep "^'.*' depends on axioms: \[" <<<"$output")

if [[ $bad -ne 0 ]]; then
  exit 1
fi

echo "axiom audit passed ($count declarations, $bridge CompPoly bridge declarations)"
