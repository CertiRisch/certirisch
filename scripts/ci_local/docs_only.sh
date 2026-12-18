#!/bin/bash
# Is the change from BASE to HEAD documentation-only, so that it needs no local-CI record
# (CLAUDE.md rule 12)?
#
#   scripts/ci_local/docs_only.sh BASE HEAD
#
# Prints "docs-only" and exits 0, or prints one "needs CI: <path>" line per offending path and
# exits 1; exits 2 on a usage error. Compares the two trees (`git diff --no-renames`, so a
# rename lists both its old and its new path).
#
# notes/known-debt.md stays documentation, but when it changes its HEAD version must pass
# scripts/check_known_debt.py (entry IDs, no duplicates; lead, 2026-12-17), which pre-flight also
# runs: otherwise "needs CI: notes/known-debt.md (...)", so a bad heading cannot reach main through
# a documentation-only merge and then fail the next session's pre-flight.
#
# A path is documentation when it is in DOC_PATTERNS and is not in READ_BY_CHECKS. That list
# names every documentation path that a check reads: a step of .github/workflows/ci.yml, a
# script it runs, or the kernel-examples step of scripts/ci_local.sh. It was established on
# 2026-11-07 by tracing the files those steps open (strace; notes/ci-local.md §6) and by a grep
# of the Lean sources for file reads. scripts/test_docs_only.sh keeps it honest: its tripwire
# fails when a check script mentions a documentation path not accounted for here.
set -u
cd "$(dirname "$(readlink -f "$0")")/../.."
[ $# -eq 2 ] || { echo "usage: $0 BASE HEAD" >&2; exit 2; }
base=$(git rev-parse --verify --quiet "$1^{commit}") || { echo "not a commit: $1" >&2; exit 2; }
head=$(git rev-parse --verify --quiet "$2^{commit}") || { echo "not a commit: $2" >&2; exit 2; }

# documentation: anything under notes/ or bibliography/, Markdown files at the root, and the
# source manifest sources/SOURCES.md (that one file: no check reads it, by a grep of scripts/,
# .github/, Test/, Risch/ and lakefile.toml; lead, 2026-11-08)
is_doc_pattern() {
  case "$1" in
    notes/*|bibliography/*) return 0 ;;
    sources/SOURCES.md) return 0 ;;
    */*) return 1 ;;
    *.md) return 0 ;;
  esac
  return 1
}

# documentation paths that a check reads (exact paths)
READ_BY_CHECKS=(
  notes/lemma-map.md   # scripts/check_lemma_map.py (--map default)
)

is_read() {
  local r
  for r in "${READ_BY_CHECKS[@]}"; do [ "$1" = "$r" ] && return 0; done
  return 1
}

# the diff goes to a file first: a failing `git diff` must be an error, not an empty (docs-only) list
mkdir -p "$HOME/scratch"
list=$(mktemp "$HOME/scratch/docs_only.XXXXXX")
trap 'rm -f "$list"' EXIT
git diff --no-renames --name-only -z "$base" "$head" >"$list" || { echo "git diff failed" >&2; exit 2; }

bad=0
while IFS= read -r -d '' p; do
  if ! is_doc_pattern "$p" || is_read "$p"; then
    printf 'needs CI: %q\n' "$p"
    bad=1
  fi
done <"$list"

if [ "$bad" -eq 0 ] && grep -qzx 'notes/known-debt.md' "$list"; then
  kd=$(mktemp "$HOME/scratch/docs_only_kd.XXXXXX")
  if git show "$head:notes/known-debt.md" >"$kd" 2>/dev/null; then
    kout=$(python3 scripts/check_known_debt.py "$kd"); krc=$?
    if [ "$krc" -ne 0 ]; then
      printf '%s\n' "$kout" | sed "s#$kd#notes/known-debt.md#"
      echo "needs CI: notes/known-debt.md (scripts/check_known_debt.py fails on it: fix the headings)"
      bad=1
    fi
  fi
  rm -f "$kd"
fi
if [ "$bad" -eq 0 ]; then echo docs-only; exit 0; fi
exit 1
