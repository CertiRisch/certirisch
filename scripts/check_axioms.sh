#!/usr/bin/env bash
# Fail if any declaration in Risch/ depends on an axiom other than
# propext, Classical.choice, and Quot.sound (this catches sorryAx and
# Lean.ofReduceBool from native_decide).
#
# Test/Axioms.lean prints one line per declaration in a `Risch.*` module and
# per CompPoly bridge lemma the project relies on (ADR 0003):
#   'Name' depends on axioms: [ax1, ax2]
# followed by "audited N declarations" and "audited M CompPoly bridge
# declarations".  We parse those lines here.
set -euo pipefail

cd "$(dirname "$0")/.."

allowed=(propext Classical.choice Quot.sound)

if ! output="$(lake env lean Test/Axioms.lean 2>&1)"; then
  printf '%s\n' "$output"
  echo "error: Test/Axioms.lean failed to compile" >&2
  exit 1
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
