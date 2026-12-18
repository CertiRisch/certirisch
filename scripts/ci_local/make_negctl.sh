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
#               the build alone would accept it. It must fail at local CI's host self-test
#               test_preflight.sh, whose honest-copy case runs preflight, and so ci.yml's sorry/admit
#               scan, on the commit's tree, before the container starts (lead, 2026-11-11, option 1).
#               The container's "Reject sorry and admit" step is the same scan; test_preflight.sh's
#               own `sorry` case covers it. A `lemma`, not a `theorem`, so the failure is the sorry
#               scan and not a missing lemma-map row (every `theorem` in Risch/Examples/ is a headline).
#   deleted-module  (T1, lead 2026-12-17) Risch/Spec/Leaf.lean deleted while Risch/Spec.lean still
#               imports it (its deletion orphans no other file, so check_imports.py passes, and the
#               lemma map cites none of its names): `lake build` must fail, also when the build is
#               warm from a seed that holds the module's artifacts (run_negctl.sh runs it with
#               CI_LOCAL_SEED=use and requires the record to say "warm from seed").
# scripts/ci_local/run_negctl.sh runs them and checks that each fails at its intended step.
set -eu
cd "$(dirname "$(readlink -f "$0")")/../.."
if [ "${1:-}" = --expect ]; then
  case "${2:-}" in
    type-error|deleted-module) echo "Build with Mathlib cache" ;;
    sorry) echo "Host self-test: scripts/test_preflight.sh" ;;
    *) echo "unknown KIND ${2:-}" >&2; exit 2 ;;
  esac
  exit 0
fi
[ $# -eq 2 ] || { echo "usage: $0 BASE type-error|sorry|deleted-module (or --expect KIND)" >&2; exit 2; }
base=$(git rev-parse --verify "$1^{commit}")
file=Risch/Examples/Positive.lean
case "$2" in
  type-error) add='example : (1 : ℕ) = 2 := rfl  -- ci_local negative control: must not build' ;;
  sorry) add='lemma ciLocalNegctl : (1 : ℕ) = 2 := by sorry  -- ci_local negative control' ;;
  deleted-module) add="" ; file=Risch/Spec/Leaf.lean ;;
  *) echo "unknown KIND $2" >&2; exit 2 ;;
esac
mkdir -p "$HOME/scratch"
tmp=$(mktemp -d "$HOME/scratch/negctl.XXXXXX")
trap 'rm -rf "$tmp"' EXIT
export GIT_INDEX_FILE="$tmp/index"
git read-tree "$base"
if [ "$2" = deleted-module ]; then
  git update-index --force-remove "$file"
else
  git show "$base:$file" >"$tmp/f"
  printf '\n%s\n' "$add" >>"$tmp/f"
  git update-index --cacheinfo "100644,$(git hash-object -w "$tmp/f"),$file"
fi
tree=$(git write-tree)
unset GIT_INDEX_FILE
GIT_AUTHOR_NAME=ci-local-negctl GIT_AUTHOR_EMAIL=none GIT_AUTHOR_DATE='2026-01-01T00:00:00Z' \
GIT_COMMITTER_NAME=ci-local-negctl GIT_COMMITTER_EMAIL=none GIT_COMMITTER_DATE='2026-01-01T00:00:00Z' \
  git commit-tree "$tree" -p "$base" -m "ci_local negative control ($2): $file"
