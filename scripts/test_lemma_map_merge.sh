#!/bin/bash
# Self-test of the lemma map's merge setup (run: scripts/test_lemma_map_merge.sh; git only, ~2 s).
# The lead, 2026-11-16: notes/lemma-map.md is tables only and merged with git's `union` driver
# (.gitattributes), so two sessions adding rows at the same place no longer stop a gate on a
# conflict; a row both sides edit is kept twice, and check_lemma_map.py's unique-ID check (6)
# rejects the result instead of a version being lost silently.
#
# In a scratch repository with this repository's .gitattributes and check_lemma_map.py, as
# gate_merge.sh merges (main checked out detached, then `git merge` of the branch):
#   0 the repository's .gitattributes has `notes/lemma-map.md merge=union`;
#   1 (negative control) without .gitattributes, two branches appending different rows at the
#     table's end conflict;
#   2 (positive) with it, they merge cleanly, both rows kept, and check_lemma_map.py --text-only
#     passes on the result;
#   3 (negative) both branches edit the same row differently: the merge succeeds with both
#     versions, and check_lemma_map.py --text-only rejects the repeated ID.
set -u
cd "$(dirname "$(readlink -f "$0")")/.."
M=notes/lemma-map.md  # the map's path, here and inside the scratch repositories
ROOT=$PWD
mkdir -p "$HOME/scratch"
T=$(mktemp -d "$HOME/scratch/test_lemma_map_merge.XXXXXX")
# standing cleanup rule 2 (lead, 2026-12-20): the work dir goes on every exit, an interrupt included,
# unless the run ends with failures (T_KEEP=1), which keep it for diagnosis (scripts/scratch_sweep.sh
# removes it after 3 days)
T_KEEP=0
t_cleanup() { if [ "${T_KEEP:-0}" = 1 ]; then echo "$(basename "$0") failed, $(date -Is)" >"$T/.selftest-failed" 2>/dev/null; else rm -rf "$T"; fi; }
trap t_cleanup EXIT
trap 'exit 143' TERM
trap 'exit 130' INT
trap 'exit 129' HUP
fails=0
ok() { echo "ok   $1"; }
bad() { echo "FAIL $1"; fails=$((fails + 1)); }

if grep -qx "$M merge=union" .gitattributes 2>/dev/null; then
  ok "0 .gitattributes merges the map with union"
else
  bad "0 .gitattributes lacks the line '$M merge=union'"
fi

# fixtures for check_lemma_map.py --text-only: one headline, no statements, no examples, ADR 0030
mkdir -p "$T/fx/examples" "$T/fx/decisions"
: >"$T/fx/NoneStatements.lean"
for a in 0030-x 0031-y; do echo fixture >"$T/fx/decisions/$a.md"; done
check() {  # check MAP: run the real checker, text only, on MAP
  python3 "$ROOT/scripts/check_lemma_map.py" --text-only --map "$1" --headline Risch.h \
    --examples-dir "$T/fx/examples" --statements "$T/fx/NoneStatements.lean" \
    --decisions-dir "$T/fx/decisions"
}

repo() {  # repo NAME [attrs]: a repository with the base map on main
  local r="$T/$1"
  git init -q -b main "$r"
  git -C "$r" config user.email t@t
  git -C "$r" config user.name lemma-map-merge-selftest
  mkdir -p "$r/notes"
  printf '## 1. Section\n\n| ID | Statement | Source | Lean name | Status |\n|---|---|---|---|---|\n' >"$r/$M"
  printf '| RISCH-1 | a | x | `Risch.h` | `proved` |\n| RISCH-0030-1 | b | x | `Risch.b` | `proved` |\n' >>"$r/$M"
  [ "${2:-}" = attrs ] && cp "$ROOT/.gitattributes" "$r/.gitattributes"
  git -C "$r" add -A
  git -C "$r" commit -qm base
  echo "$r"
}
# side REPO BRANCH SED: a branch off main editing the map with SED
side() {
  git -C "$1" switch -qc "$2" main
  sed -i "$3" "$1/$M"
  git -C "$1" commit -qam "$2"
  git -C "$1" switch -q main
}
ADD_A='/^| RISCH-0030-1 /a | RISCH-0030-2 | from A | x | `Risch.a` | `proved` |'
ADD_B='/^| RISCH-0030-1 /a | RISCH-0031-1 | from B | x | `Risch.c` | `proved` |'
merge() {  # merge REPO: main := A; then, detached at main, merge B (as gate_merge.sh does)
  git -C "$1" merge -q A
  git -C "$1" switch -q --detach main
  git -C "$1" merge -q --no-edit B >"$T/merge.out" 2>&1
}

R=$(repo plain)
side "$R" A "$ADD_A"; side "$R" B "$ADD_B"
if merge "$R"; then bad "1 without .gitattributes the appends merged (the control shows nothing)"
else ok "1 without .gitattributes, two appends at the table's end conflict"; fi

R=$(repo union attrs)
side "$R" A "$ADD_A"; side "$R" B "$ADD_B"
if merge "$R" && grep -q '^| RISCH-0030-2 | from A' "$R/$M" \
     && grep -q '^| RISCH-0031-1 | from B' "$R/$M"; then
  if out=$(check "$R/$M" 2>&1); then ok "2 with union both rows are kept, and the check passes"
  else bad "2 merged, but the check rejects the result: $out"; fi
else bad "2 with union the appends did not merge cleanly: $(cat "$T/merge.out")"; fi

R=$(repo same-row attrs)
side "$R" A 's/^| RISCH-0030-1 | b |/| RISCH-0030-1 | b, edited by A |/'
side "$R" B 's/^| RISCH-0030-1 | b |/| RISCH-0030-1 | b, edited by B |/'
if merge "$R"; then
  n=$(grep -c '^| RISCH-0030-1 |' "$R/$M")
  if [ "$n" -eq 2 ] && out=$(check "$R/$M" 2>&1); then
    bad "3 both versions kept, but the check passed"
  elif [ "$n" -eq 2 ] && printf '%s' "$out" | grep -q 'duplicate ID `RISCH-0030-1`'; then
    ok "3 a row edited on both sides is kept twice, and the check rejects the repeated ID"
  else bad "3 unexpected: $n copies of the row; $out"; fi
else bad "3 with union the same-row edits conflicted: $(cat "$T/merge.out")"; fi

if [ "$fails" -eq 0 ]; then
  echo "test_lemma_map_merge: all cases ok"
  rm -rf "$T"
else
  T_KEEP=1; echo "test_lemma_map_merge: $fails case(s) failed; work files in $T"
  exit 1
fi
