#!/bin/bash
# Make a deliberately broken commit for a real-Lean negative control of scripts/ci_local.sh, and
# print its SHA. The commit is BASE plus one change to the leaf module Risch/Examples/Positive.lean
# (imported only by Risch.lean, so the rest of the build is unaffected). It is made with git
# plumbing: no working tree, branch or ref changes; fixed author and dates, so the same BASE and
# KIND always give the same SHA. ci_local.sh fetches it by SHA.
#
#   scripts/ci_local/make_negctl.sh BASE KIND
#   scripts/ci_local/make_negctl.sh --expect KIND   # print the step KIND must fail at
#
# KIND:
#   type-error  a false `example ... := rfl`: `lake build` must fail (step "Build with Mathlib cache")
#   sorry       a false `lemma` proved by `sorry`: `lake build` succeeds (sorry is a warning), so
#               the build alone would accept it; step "Reject sorry and admit" must fail. A `lemma`,
#               not a `theorem`: every `theorem` in Risch/Examples/ is a headline needing a lemma-map
#               row, which local CI's host self-test (test_preflight.sh) would reject first, so the
#               control would never reach the sorry step (lead, 2026-11-11).
# scripts/ci_local/run_negctl.sh runs both and checks that each fails at its intended step.
set -eu
cd "$(dirname "$(readlink -f "$0")")/../.."
if [ "${1:-}" = --expect ]; then
  case "${2:-}" in
    type-error) echo "Build with Mathlib cache" ;;
    sorry) echo "Reject sorry and admit" ;;
    *) echo "unknown KIND ${2:-}" >&2; exit 2 ;;
  esac
  exit 0
fi
[ $# -eq 2 ] || { echo "usage: $0 BASE type-error|sorry (or --expect KIND)" >&2; exit 2; }
base=$(git rev-parse --verify "$1^{commit}")
file=Risch/Examples/Positive.lean
case "$2" in
  type-error) add='example : (1 : ℕ) = 2 := rfl  -- ci_local negative control: must not build' ;;
  sorry) add='lemma ciLocalNegctl : (1 : ℕ) = 2 := by sorry  -- ci_local negative control' ;;
  *) echo "unknown KIND $2" >&2; exit 2 ;;
esac
mkdir -p "$HOME/scratch"
tmp=$(mktemp -d "$HOME/scratch/negctl.XXXXXX")
trap 'rm -rf "$tmp"' EXIT
git show "$base:$file" >"$tmp/f"
printf '\n%s\n' "$add" >>"$tmp/f"
export GIT_INDEX_FILE="$tmp/index"
git read-tree "$base"
git update-index --cacheinfo "100644,$(git hash-object -w "$tmp/f"),$file"
tree=$(git write-tree)
unset GIT_INDEX_FILE
GIT_AUTHOR_NAME=ci-local-negctl GIT_AUTHOR_EMAIL=none GIT_AUTHOR_DATE='2026-01-01T00:00:00Z' \
GIT_COMMITTER_NAME=ci-local-negctl GIT_COMMITTER_EMAIL=none GIT_COMMITTER_DATE='2026-01-01T00:00:00Z' \
  git commit-tree "$tree" -p "$base" -m "ci_local negative control ($2): $file"
