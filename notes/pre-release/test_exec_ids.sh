#!/usr/bin/env bash
# Self-test of notes/pre-release/exec_ids.py (prepare_public.sh, step P7b; the lead, 2026-12-13: the
# helper pattern made generic, with a test that the row0051 miss is now caught).
# Usage: notes/pre-release/test_exec_ids.sh [PRIVATE_GIT]   (default ~/risch; needs 5c42b846, 3f400d4a)
# Run from the repository root. Writes only to a fresh directory under ~/scratch (removed at the end).
set -uo pipefail
REPO=${1:-$HOME/risch}
X="python3 notes/pre-release/exec_ids.py --repo $REPO"
# the pattern P7b used until 2026-12-13 (the negative control: it must miss what exec_ids.py catches)
OLD_RE='(git (show|cat-file|rev-parse|diff|log|archive)|fresh|rat6c) +"?[0-9a-f]{7,40}\b'
old_ids() { grep -v '^\s*#' "$1" | grep -oE "$OLD_RE" | grep -oE '[0-9a-f]{7,40}$' | sort -u | tr '\n' ' '; }
new_ids() { $X "$1" | cut -d: -f3 | sort -u | tr '\n' ' '; }
T=$(mktemp -d "$HOME/scratch/test_exec_ids-XXXXXXXX")
fails=0
check() {  # check NAME GOT WANT
  if [ "$2" = "$3" ]; then echo "ok   $1"; else echo "FAIL $1: got '$2', want '$3'"; fails=$((fails + 1)); fi
}
for c in 5c42b846 3f400d4a; do
  git -C "$REPO" cat-file -e "$c^{commit}" 2>/dev/null || { echo "FAIL setup: $c is not a commit of $REPO"; exit 2; }
done

# 1. the real case (2026-12-13): test_preflight.sh's test 27 replays 5c42b846 and 3f400d4a through row0051
check "test_preflight.sh: every executed id" "$(new_ids scripts/test_preflight.sh)" \
  "7ad4843 43bcdf6c 5c42b846 e20a78d 3f400d4a "
check "control: the old pattern misses row0051's two" "$(old_ids scripts/test_preflight.sh)" \
  "7ad4843 43bcdf6c e20a78d "

# 2. a helper added later, under any name, is caught; the old pattern misses it
cat > "$T/new_helper.sh" <<'SH'
zz_lookup() { git show "$1:notes/lemma-map.md" | head -1; }
zz_lookup 5c42b846
SH
check "a new helper (zz_lookup)" "$(new_ids "$T/new_helper.sh")" "5c42b846 "
check "control: the old pattern misses zz_lookup" "$(old_ids "$T/new_helper.sh")" ""

# 3. other ways an id is executed
printf 'x=$(git show 5c42b846:notes/lemma-map.md)\n' > "$T/rev_path.sh"
check "git show ID:path" "$(new_ids "$T/rev_path.sh")" "5c42b846 "
printf 'subprocess.run(["git", "show", "3f400d4a"])\n' > "$T/py_list.py"
check "python argument list" "$(new_ids "$T/py_list.py")" "3f400d4a "
printf 'h() { :; }\nh "$D" --x 3f400d4a 5c42b846\n' > "$T/two_args.sh"
check "two ids, not first argument" "$(new_ids "$T/two_args.sh")" "5c42b846 3f400d4a "

# 4. not executed: comments, labels, checksums, non-commits, undefined commands
cat > "$T/not_exec.sh" <<'SH'
zz_lookup() { git show "$1:x"; }
expect() { :; }
# zz_lookup 5c42b846 (a comment)
  # git show 3f400d4a (an indented comment)
expect docsonly-incident-5c42b846 1 'label only'
zz_lookup 1048576
zz_lookup 1a2b3c4
git hash-object cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30
echo 5c42b846
SH
check "comments, labels, checksums, non-commits, echo" "$(new_ids "$T/not_exec.sh")" ""

# 5. today's other scripts execute no fixed id (else prepare_public.sh stops)
check "no other script executes a fixed id" \
  "$($X $(git ls-files scripts .github | grep -vx scripts/test_preflight.sh) | wc -l)" "0"

rm -rf "$T"
if [ "$fails" -eq 0 ]; then echo "test_exec_ids: all cases ok"; else echo "test_exec_ids: $fails case(s) failed"; exit 1; fi
