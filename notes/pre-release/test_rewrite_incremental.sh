#!/usr/bin/env bash
# Self-test of rewrite_incremental.py (the lead, 2026-12-21), on a synthetic history; run by verify_public.sh.
#   - a PDF under sources/ added by one commit and deleted by a later one: no rewritten commit contains it, the
#     deleting commit (empty once the PDF is gone) is pruned, and its child takes its parent; control: the private
#     commit does contain the PDF;
#   - message ids: an ancestor's id is translated to its public id (same length); a side branch's id (not an
#     ancestor) is left as it is;
#   - a run with no new commits prints exactly the published main;
#   - a commit not descending from the previous release is refused.
set -uo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
fails=0
ok()  { echo "ok   $*"; }
bad() { echo "FAIL $*"; fails=$((fails + 1)); }
cd "$T" && git init -q r && cd r && git config user.email t@example.invalid && git config user.name t
echo a > README && git add README && git commit -qm c0 && c0=$(git rev-parse HEAD)
# the "published" copy of c0: another commit object with c0's tree
p0=$(git commit-tree -m published "$(git rev-parse "$c0^{tree}")")
printf '# test map\n# source_main %s public_main %s\n%s %s\n' "$c0" "$p0" "$c0" "$p0" > ../prev.txt
git checkout -q -b side && echo s > side.txt && git add side.txt && git commit -qm side && s1=$(git rev-parse HEAD)
git checkout -q -
mkdir sources && printf '%%PDF-1.4 test\n' > sources/x.pdf && echo n > notes.md && git add -A && git commit -qm "c1 adds a PDF" && c1=$(git rev-parse HEAD)
git rm -q sources/x.pdf && git commit -qm "c2 deletes the PDF" && c2=$(git rev-parse HEAD)
echo f > f.txt && git add f.txt && git commit -qm "c3 cites ${c0:0:9} (an ancestor) and ${s1:0:9} (not one)" && c3=$(git rev-parse HEAD)
cd "$T"
main=$(python3 "$HERE/rewrite_incremental.py" r "$c3" prev.txt new.txt "$HERE/exec_ids.py") || { echo "FAIL the rewrite"; exit 1; }
# the PDF: in the private c1 (control), in no rewritten commit
if git -C r cat-file -e "$c1:sources/x.pdf" 2>/dev/null; then ok "control: the private c1 has sources/x.pdf"; else bad "control: no PDF in c1"; fi
n=0; for c in $(git -C r rev-list "$main" "^$p0"); do git -C r ls-tree -r --name-only "$c" | grep -q '\.pdf$' && n=$((n + 1)); done
[ "$n" = 0 ] && ok "no rewritten commit contains a PDF" || bad "$n rewritten commit(s) contain a PDF"
grep -q "^$c2 0\{40\}$" new.txt && ok "c2 (only deleted the PDF) is pruned" || bad "c2 not pruned"
nc1=$(awk -v c="$c1" '$1==c{print $2}' new.txt)
[ "$(git -C r rev-parse "$main^")" = "$nc1" ] && ok "c3's parent is c1's rewrite (c2 pruned)" || bad "c3's parent is not c1's rewrite"
[ "$(git -C r rev-parse "$nc1^")" = "$p0" ] && ok "c1's parent is the published c0" || bad "c1's parent is not the published c0"
msg=$(git -C r log -1 --format=%B "$main")
case "$msg" in *"${p0:0:9}"*) ok "an ancestor's id translated to its public id";; *) bad "ancestor id not translated: $msg";; esac
case "$msg" in *"${s1:0:9}"*) ok "a non-ancestor's id left as it is";; *) bad "non-ancestor id changed: $msg";; esac
# no new commits: exactly the published main
[ "$(python3 "$HERE/rewrite_incremental.py" r "$c0" prev.txt none.txt "$HERE/exec_ids.py")" = "$p0" ] &&
  ok "no new commits: exactly the published main" || bad "no new commits: not the published main"
# a commit not descending from the previous release
if python3 "$HERE/rewrite_incremental.py" r "$p0" prev.txt x.txt "$HERE/exec_ids.py" > /dev/null 2>&1; then
  bad "a commit not descending from the previous release was accepted"
else ok "a commit not descending from the previous release is refused"; fi
[ "$fails" = 0 ] && echo "test_rewrite_incremental: all ok" || { echo "test_rewrite_incremental: $fails failed"; exit 1; }
