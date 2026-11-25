#!/usr/bin/env bash
# The host clone's Lean packages (ADR 0057 amendment D; the lead, 2026-11-24: scripts/test_lean_caps.py
# runs as a host self-test, and runs `lake env lean` on toy files). A fresh clone has no
# .lake/packages, so lake would fetch them (about 209 MB). If the source checkout's lake-manifest.json
# is byte-identical to the clone's, the clone's .lake/packages is a symlink to the source's; otherwise
# nothing is linked and lake fetches as usual. One line on stdout says which, for the record.
#
# Usage: scripts/ci_local/host_packages.sh SRC_CHECKOUT CLONE
#   SRC_CHECKOUT: a checkout with .lake/packages (ci_local.sh: CI_LOCAL_PACKAGES, default the shared
#   checkout /home/claude/risch). Exit 0 in every case (a fetch is a fallback, not a failure).
src="$1"; clone="$2"
if [ ! -d "$src/.lake/packages" ]; then
  echo "fetched by lake (no $src/.lake/packages)"
elif [ ! -f "$src/lake-manifest.json" ] || [ ! -f "$clone/lake-manifest.json" ]; then
  echo "fetched by lake (a lake-manifest.json is missing: $src or the clone)"
elif cmp -s "$src/lake-manifest.json" "$clone/lake-manifest.json"; then
  mkdir -p "$clone/.lake" && ln -s "$src/.lake/packages" "$clone/.lake/packages" \
    && echo "symlinked from $src/.lake/packages (lake-manifest.json byte-identical)" \
    || echo "fetched by lake (the symlink failed)"
else
  echo "fetched by lake ($src/lake-manifest.json differs from the commit's)"
fi
exit 0
