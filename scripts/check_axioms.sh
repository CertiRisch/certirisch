#!/usr/bin/env bash
# Fail if any audited declaration depends on `sorryAx`.
#
# `#print axioms` does not itself fail the build, so we capture the output and
# grep it.  Keep the list of audited declarations in Test/Axioms.lean.
set -euo pipefail

cd "$(dirname "$0")/.."

output="$(lake env lean Test/Axioms.lean 2>&1)"
printf '%s\n' "$output"

if grep -q 'sorryAx' <<<"$output"; then
  echo "error: audited declaration depends on sorryAx" >&2
  exit 1
fi

echo "axiom audit passed"
