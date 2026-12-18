#!/usr/bin/env bash
# The public repository's history, built from the private one (notes/pre-release-plan.md §4; the lead, 2026-12-18).
#
# The single, repeatable path to the public repository is three scripts:
#   prepare_public.sh WORK   build the public history in WORK (this script; pushes nothing)
#   verify_public.sh  WORK   check it, including that a re-run gives the same commits and that the push is a
#                            fast-forward of what is already public
#   publish_public.sh WORK   push main to the public repository, only after an interactive confirmation
#
# Usage: notes/pre-release/prepare_public.sh WORK_DIR
#   WORK_DIR  a new directory (e.g. ~/scratch/publish-YYYYMMDD); must not exist.
# Environment:
#   SRC_URL      the private repository (default git@github.com:mctague434/risch.git)
#   SRC_BRANCH   the private branch published as main (default main; another branch only for a dry run of
#                changes not yet merged; recorded in source.txt)
#   FILTER_REPO  the git-filter-repo executable (default: git-filter-repo on PATH), version a40bce548d2c
#                (`python3 -m venv V && V/bin/pip install git-filter-repo==2.47.0`); another version is refused,
#                since the rewritten ids must not depend on the tool
#
# **Deterministic.** The public history is exactly the private main's history rewritten by two filter-repo passes;
# no commit is added. Rewriting the same history again gives the same commits, so after the private main moves, the
# new public main has the old one as an ancestor and the push is a fast-forward (verify_public.sh is to check both).
# For that, everything the public copy needs is on the private main itself (LICENSE, NOTICE, THIRD_PARTY_NOTICES, the
# SymPy notice, the logo); this script only checks they are there.
#   P1. a fresh mirror clone of the private repository (`private.git`, kept unfiltered for the checks), and the
#       public mirror (`risch-public.git`): no remote, `refs/heads/main` only (no other branch, no tag, no private ref);
#   P2. pass 1: every `sources/*.pdf` removed from all history (`--path-glob`: `*` also matches `/`); the lead,
#       2026-12-18: no PDF at all in the public copy, sources/SOURCES.md links to the openly licensed papers;
#   P3. pass 2: the commit ids that scripts/test_preflight.sh executes (notes/pre-release/exec_ids.py) replaced, in
#       every file of every commit, by their pass-1 ids (`--replace-text`, whole words). The replayed commits come
#       before any file naming them, so pass 2 leaves them unchanged (checked, with the files the test reads);
#   P4. the public files present on main (checked, nothing committed; replaces the old P4 LICENSE fetch, P5 SymPy
#       notice and P7 logo commits, which made re-runs diverge);
#   P5. artifacts in WORK: history-rewrite-map.txt (private id -> public id for every published commit; not
#       committed, since a committed map would add a commit), source.txt (the source and public main ids, the tool).
# It works only in WORK, on fresh clones; the mirrors have no remote, so nothing here can push.
set -euo pipefail
WORK=${1:?usage: prepare_public.sh WORK_DIR}
SRC_URL=${SRC_URL:-git@github.com:mctague434/risch.git}
SRC_BRANCH=${SRC_BRANCH:-main}
FILTER_REPO=${FILTER_REPO:-git-filter-repo}
FILTER_REPO_VERSION=a40bce548d2c
APACHE_SHA256=cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30
HERE=$(cd "$(dirname "$0")" && pwd)
die() { echo "prepare_public: $*" >&2; exit 1; }

[ ! -e "$WORK" ] || die "$WORK exists; use a new directory"
command -v "$FILTER_REPO" >/dev/null || die "git-filter-repo not found (FILTER_REPO=$FILTER_REPO)"
[ "$("$FILTER_REPO" --version)" = "$FILTER_REPO_VERSION" ] || die "git-filter-repo is not version $FILTER_REPO_VERSION"
mkdir -p "$WORK"; WORK=$(cd "$WORK" && pwd); cd "$WORK"

# P1. fresh clones; the public mirror keeps main only
git clone -q --mirror "$SRC_URL" private.git
git -C private.git remote remove origin
if [ "$SRC_BRANCH" != main ]; then
  git -C private.git update-ref refs/heads/main "refs/heads/$SRC_BRANCH" || die "no branch $SRC_BRANCH"
  echo "P1 DRY RUN: the private branch $SRC_BRANCH stands in for main"
fi
SRC_MAIN=$(git -C private.git rev-parse refs/heads/main)
git clone -q --mirror --no-local private.git risch-public.git
cd risch-public.git
git remote remove origin
[ -z "$(git remote)" ] || die "the public mirror still has a remote"
git for-each-ref --format='delete %(refname)' | { grep -v ' refs/heads/main$' || true; } | git update-ref --stdin
[ "$(git for-each-ref --format='%(refname)')" = refs/heads/main ] || die "refs other than main remain"
echo "P1 source main $SRC_MAIN; public mirror: refs/heads/main only"

# P2. pass 1: no PDF under sources/, in any commit
"$FILTER_REPO" --force --quiet --invert-paths --path-glob 'sources/*.pdf'
cp filter-repo/commit-map ../map1.txt
echo "P2 main: $SRC_MAIN -> $(git rev-parse main)"

# P3. pass 2: test_preflight.sh's replayed commits under their pass-1 ids
cd "$WORK"
git clone -q risch-public.git tree1
OUTSIDE=$(cd tree1 && python3 "$HERE/exec_ids.py" --repo "$WORK/private.git" \
  $(git ls-files scripts .github | grep -vx scripts/test_preflight.sh))
[ -z "$OUTSIDE" ] || die "other scripts execute fixed commit ids; extend P3 (and get it signed off): $OUTSIDE"
IDS=$(cd tree1 && python3 "$HERE/exec_ids.py" --repo "$WORK/private.git" scripts/test_preflight.sh | cut -d: -f3 | sort -u)
[ -n "$IDS" ] || die "exec_ids.py found no executed id in test_preflight.sh"
: > ids.txt
for old in $IDS; do
  full=$(grep -E "^$old" map1.txt | awk '{print $2}')
  [ "$(echo "$full" | wc -w)" = 1 ] || die "$old: not exactly one entry in pass 1's commit map"
  new=${full:0:${#old}}
  git -C risch-public.git rev-parse -q --verify "$new^{commit}" >/dev/null || die "$new is not a unique commit prefix"
  echo "regex:\\b$old\\b==>$new" >> ids.txt
done
rm -rf tree1
cd risch-public.git
"$FILTER_REPO" --force --quiet --replace-text ../ids.txt
cp filter-repo/commit-map ../map2.txt
cd "$WORK"
# the composed map: private id -> public id
python3 - map1.txt map2.txt > map.txt <<'PY'
import sys
def load(p):
    m = {}
    for line in open(p).read().split("\n")[1:]:
        if line.strip():
            a, b = line.split()
            m[a] = b
    return m
m1, m2 = load(sys.argv[1]), load(sys.argv[2])
for a, b in m1.items():
    print(a, m2.get(b, b))
PY
git clone -q risch-public.git tree
while IFS= read -r line; do
  old=$(echo "$line" | sed -E 's/^regex:\\b([0-9a-f]+)\\b==>.*/\1/'); new=${line##*==>}
  full=$(grep -E "^$old" map.txt | awk '{print $2}')
  [ "${full:0:${#new}}" = "$new" ] || die "pass 2 changed the replayed commit $old (now $full, not $new...)"
  for p in Test/Adr7Statements.lean notes/lemma-map.md Test/Adr57K03Binders.lean; do
    a=$(git -C private.git rev-parse -q --verify "$old:$p" 2>/dev/null || true)
    b=$(git -C tree rev-parse -q --verify "$new:$p" 2>/dev/null || true)
    [ "$a" = "$b" ] || die "$old -> $new: $p differs"
  done
  echo "P3 $old -> $new"
done < ids.txt

# P4. the public files are on main
cd tree
[ "$(sha256sum LICENSE 2>/dev/null | cut -d' ' -f1)" = "$APACHE_SHA256" ] || die "LICENSE missing or not the pinned Apache-2.0 text"
for f in NOTICE THIRD_PARTY_NOTICES corpus/LICENSE-sympy-test_risch.txt assets/certirisch-logo.png; do
  [ -s "$f" ] || die "$f is not on the private main (commit it there first; nothing is added here)"
done
echo "P4 LICENSE, NOTICE, THIRD_PARTY_NOTICES, the SymPy notice and the logo are on main"

# P5. artifacts
cd "$WORK"
PUB_MAIN=$(git -C risch-public.git rev-parse main)
{ echo "# History rewrite map: private commit id -> public commit id (prepare_public.sh)"
  echo "# Every commit id changed when every PDF under sources/ was removed from the history (and the ids"
  echo "# scripts/test_preflight.sh replays were rewritten). Notes and CI records name the private ids."
  echo "# source main $SRC_MAIN -> public main $PUB_MAIN"
  git -C risch-public.git rev-list main > pubcommits.txt
  awk 'NR == FNR { pub[$1] = 1; next } ($2 in pub)' pubcommits.txt map.txt | sort; } > history-rewrite-map.txt
rm -f pubcommits.txt
{ echo "source_url $SRC_URL"; echo "source_branch $SRC_BRANCH"; echo "source_main $SRC_MAIN"; echo "public_main $PUB_MAIN"
  echo "filter_repo $FILTER_REPO_VERSION"; } > source.txt
echo "prepare_public: done; public main $PUB_MAIN (from $SRC_MAIN) in $WORK/risch-public.git; nothing pushed"
echo "next: notes/pre-release/verify_public.sh $WORK"
