#!/usr/bin/env bash
# The public repository's history, built from the private one (notes/pre-release-plan.md §4; the lead, 2026-12-18).
#
# The single, repeatable path to the public repository is three scripts:
#   prepare_public.sh WORK   build the public history in WORK (this script; pushes nothing)
#   verify_public.sh  WORK   check it, including that a re-run gives the same commits and that the push is a
#                            fast-forward of what is already public
#   publish_public.sh WORK   push main to the public repository, only after an interactive confirmation
#
# Usage: notes/pre-release/prepare_public.sh WORK_DIR COMMIT [PREV_MAP | none]
#   WORK_DIR  a new directory (e.g. ~/scratch/publish-YYYYMMDD); must not exist.
#   COMMIT    the private commit to publish (the one the site was built and tested from; the lead, 2026-12-21: the
#             source is an argument, never "the private main at clone time").
#   PREV_MAP  the previous release's commit map (default: the newest notes/pre-release/maps/*.txt beside this
#             script); `none` only for a first release (the full rewrite below).
# Environment:
#   SRC_URL      the private repository (default git@github.com:mctague434/risch.git)
#   PUBLIC_URL   the public repository, read only (default git@github-certirisch:CertiRisch/certirisch.git): the
#                published main the new commits are written on
#   FILTER_REPO  the full rewrite's git-filter-repo (default: git-filter-repo on PATH), version a40bce548d2c
#                (`python3 -m venv V && V/bin/pip install git-filter-repo==2.47.0`); another version is refused
#
# **Published commits keep their ids** (the lead, 2026-12-21). With a previous map, only the commits new since the
# previous release are rewritten (rewrite_incremental.py), on top of the published public main, their parents mapped
# through the map; every published commit keeps its published id, so the new public main descends from the published
# one and the push is a fast-forward. Each release's map is committed to notes/pre-release/maps/.
# **Correction** (2026-12-21): this header used to say that rewriting the same history again gives the same commits,
# so a later full rewrite fast-forwards the earlier one. That is false: filter-repo translates a commit id in a message
# only if it has already rewritten that commit, so an id naming a commit outside the message's own ancestry is
# translated or not depending on the processing order, which changes as the history grows (Preview.3's first copy
# translated a87f170ec in 1501f63d's message, which Preview.2's had not: 10 published commits changed id). The full
# rewrite is deterministic only for the same source commit. The incremental path translates only ids of the commit's
# own ancestors.
# Everything the public copy needs is on the private main itself (LICENSE, NOTICE, THIRD_PARTY_NOTICES, the SymPy
# notice, the logo); this script only checks they are there.
#   P1. a fresh mirror clone of the private repository (`private.git`, kept unfiltered for the checks), and the
#       public mirror (`risch-public.git`): no remote, `refs/heads/main` only (no other branch, no tag, no private ref);
#   P2. pass 1: every `sources/*.pdf` removed from all history (`--path-glob`: `*` also matches `/`); the lead,
#       2026-12-18: no PDF at all in the public copy, sources/SOURCES.md links to the openly licensed papers;
#   P3. passes 2…k: the commit ids that scripts/test_preflight.sh executes (notes/pre-release/exec_ids.py) replaced,
#       in every file of every commit, by their public ids (`--replace-text`, whole words), repeated to a fixed point
#       (a rewrite changes later replayed commits too); checked: each named commit exists, test_preflight.sh names
#       it, and the files the test reads are the private commit's;
#   P4. the public files present on main (checked, nothing committed; replaces the old P4 LICENSE fetch, P5 SymPy
#       notice and P7 logo commits, which made re-runs diverge);
#   P5. artifacts in WORK: history-rewrite-map.txt (private id -> public id for every published commit; not
#       committed, since a committed map would add a commit), source.txt (the source and public main ids, the tool).
# It works only in WORK, on fresh clones; the mirrors have no remote, so nothing here can push.
set -euo pipefail
WORK=${1:?usage: prepare_public.sh WORK_DIR COMMIT [PREV_MAP | none]}
COMMIT=${2:?usage: prepare_public.sh WORK_DIR COMMIT [PREV_MAP | none]}
SRC_URL=${SRC_URL:-git@github.com:mctague434/risch.git}
PUBLIC_URL=${PUBLIC_URL:-git@github-certirisch:CertiRisch/certirisch.git}
FILTER_REPO=${FILTER_REPO:-git-filter-repo}
FILTER_REPO_VERSION=a40bce548d2c
APACHE_SHA256=cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30
HERE=$(cd "$(dirname "$0")" && pwd)
die() { echo "prepare_public: $*" >&2; exit 1; }

PREV_MAP=${3:-$(ls "$HERE"/maps/*.txt 2>/dev/null | sort -V | tail -1)}
[ "$PREV_MAP" = none ] && PREV_MAP=""
[ -z "$PREV_MAP" ] || { [ -s "$PREV_MAP" ] || die "no previous map $PREV_MAP"; PREV_MAP=$(cd "$(dirname "$PREV_MAP")" && pwd)/$(basename "$PREV_MAP"); }
[ ! -e "$WORK" ] || die "$WORK exists; use a new directory"
if [ -z "$PREV_MAP" ]; then
  command -v "$FILTER_REPO" >/dev/null || die "git-filter-repo not found (FILTER_REPO=$FILTER_REPO)"
  [ "$("$FILTER_REPO" --version)" = "$FILTER_REPO_VERSION" ] || die "git-filter-repo is not version $FILTER_REPO_VERSION"
fi
mkdir -p "$WORK"; WORK=$(cd "$WORK" && pwd); cd "$WORK"

# P1. fresh clones; the public mirror keeps main only
git clone -q --mirror "$SRC_URL" private.git
git -C private.git remote remove origin
SRC_MAIN=$(git -C private.git rev-parse -q --verify "$COMMIT^{commit}") || die "no commit $COMMIT in $SRC_URL"
# the mirror's main is the commit published (for verify_public.sh's controls on the private history); the private main
# as cloned is kept as refs/source/head, private, for verify_public.sh's later-commit check
git -C private.git update-ref refs/source/head refs/heads/main
git -C private.git update-ref refs/heads/main "$SRC_MAIN"
MODE=$([ -n "$PREV_MAP" ] && echo incremental || echo full)
echo "P1 source commit $SRC_MAIN ($MODE${PREV_MAP:+, previous map $(basename "$PREV_MAP")})"
if [ "$MODE" = incremental ]; then
  PREV_SRC=$(grep -o 'source_main [0-9a-f]\{40\}' "$PREV_MAP" | head -1 | cut -d' ' -f2)
  PREV_PUB=$(grep -o 'public_main [0-9a-f]\{40\}' "$PREV_MAP" | head -1 | cut -d' ' -f2)
  [ -n "$PREV_SRC" ] && [ -n "$PREV_PUB" ] || die "the previous map names no source_main/public_main"
  # P2i. the private history and the published public main in one work repository
  git clone -q --mirror --no-local private.git work.git
  git -C work.git fetch -q "$PUBLIC_URL" "+refs/heads/main:refs/published/main" || die "could not fetch $PUBLIC_URL"
  [ "$(git -C work.git rev-parse refs/published/main)" = "$PREV_PUB" ] ||
    die "the published public main is not the previous map's public_main ($PREV_PUB)"
  git clone -q private.git tree1 && git -C tree1 checkout -q --detach "$SRC_MAIN"
  OUTSIDE=$(cd tree1 && python3 "$HERE/exec_ids.py" --repo "$WORK/private.git" \
    $(git ls-files scripts .github | grep -vx scripts/test_preflight.sh))
  [ -z "$OUTSIDE" ] || die "other scripts execute fixed commit ids; extend P3 (and get it signed off): $OUTSIDE"
  IDS=$(cd tree1 && python3 "$HERE/exec_ids.py" --repo "$WORK/private.git" scripts/test_preflight.sh | cut -d: -f3 | sort -u)
  [ -n "$IDS" ] || die "exec_ids.py found no executed id in test_preflight.sh"
  rm -rf tree1
  # P3i. the new commits rewritten on top of the published main (rewrite_incremental.py)
  NEW_MAIN=$(python3 "$HERE/rewrite_incremental.py" work.git "$SRC_MAIN" "$PREV_MAP" newmap.txt "$HERE/exec_ids.py") ||
    die "rewrite_incremental.py failed"
  git init -q --bare risch-public.git && git -C risch-public.git symbolic-ref HEAD refs/heads/main
  git -C work.git push -q "$WORK/risch-public.git" "$NEW_MAIN:refs/heads/main"
  echo "P3i $(wc -l < newmap.txt) new commit(s) ($(grep -c ' 0\{40\}$' newmap.txt || true) pruned); public main $NEW_MAIN"
  # the map: the previous one, and the new commits that were not pruned
  { grep -v '^#' "$PREV_MAP" | awk 'NF==2'; awk 'NF==2 && $2 != "0000000000000000000000000000000000000000"' newmap.txt; } > map.txt
  declare -A TEXT
  for old in $IDS; do
    full=$(git -C private.git rev-parse "$old^{commit}")
    new=$(awk -v f="$full" '$1==f{print $2}' map.txt); [ -n "$new" ] || die "$old: not in the map"
    TEXT[$old]=${new:0:${#old}}
  done
  cd "$WORK"
else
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

# P3. passes 2…k: test_preflight.sh's replayed commits under their public ids, to a fixed point. Rewriting an id in
# the files changes every later commit, including later replayed ones (an earlier replayed id is named in files
# that are their ancestors), so the rewrite is repeated, each pass replacing the ids as the files now spell them by
# the current public ids, until a pass changes nothing (at most one pass per replayed commit, plus one). filter-repo
# keeps its commit map keyed by the private ids across passes.
cd "$WORK"
git clone -q risch-public.git tree1
OUTSIDE=$(cd tree1 && python3 "$HERE/exec_ids.py" --repo "$WORK/private.git" \
  $(git ls-files scripts .github | grep -vx scripts/test_preflight.sh))
[ -z "$OUTSIDE" ] || die "other scripts execute fixed commit ids; extend P3 (and get it signed off): $OUTSIDE"
IDS=$(cd tree1 && python3 "$HERE/exec_ids.py" --repo "$WORK/private.git" scripts/test_preflight.sh | cut -d: -f3 | sort -u)
[ -n "$IDS" ] || die "exec_ids.py found no executed id in test_preflight.sh"
rm -rf tree1
declare -A TEXT    # how the files spell each replayed id now
for old in $IDS; do TEXT[$old]=$old; done
pass=1
while :; do
  cp risch-public.git/filter-repo/commit-map map.txt
  : > ids.txt
  for old in $IDS; do
    full=$(grep -E "^$old" map.txt | awk '{print $2}')
    [ "$(echo "$full" | wc -w)" = 1 ] || die "$old: not exactly one entry in the commit map"
    new=${full:0:${#old}}
    [ "${TEXT[$old]}" = "$new" ] || echo "regex:\\b${TEXT[$old]}\\b==>$new" >> ids.txt
  done
  [ -s ids.txt ] || break
  pass=$((pass + 1))
  [ "$pass" -le $(( $(echo "$IDS" | wc -w) + 2 )) ] || die "P3: no fixed point after $pass passes"
  ( cd risch-public.git && "$FILTER_REPO" --force --quiet --replace-text ../ids.txt )
  while IFS= read -r line; do
    from=$(echo "$line" | sed -E 's/^regex:\\b([0-9a-f]+)\\b==>.*/\1/'); to=${line##*==>}
    for old in $IDS; do [ "${TEXT[$old]}" = "$from" ] && TEXT[$old]=$to; done
  done < ids.txt
  echo "P3 pass $pass: $(wc -l < ids.txt) id(s) rewritten"
done
# the map is private id -> public id (filter-repo's, across all passes)
tail -n +2 map.txt | awk 'NF==2' > map.tmp && mv map.tmp map.txt
fi
git clone -q risch-public.git tree
for old in $IDS; do
  new=${TEXT[$old]}
  git -C tree rev-parse -q --verify "$new^{commit}" >/dev/null || die "$old -> $new: no such public commit"
  grep -qw "$new" tree/scripts/test_preflight.sh || die "$old -> $new: test_preflight.sh does not name $new"
  for p in Test/Adr7Statements.lean notes/lemma-map.md Test/Adr57K03Binders.lean; do
    a=$(git -C private.git rev-parse -q --verify "$old:$p" 2>/dev/null || true)
    b=$(git -C tree rev-parse -q --verify "$new:$p" 2>/dev/null || true)
    [ "$a" = "$b" ] || die "$old -> $new: $p differs"
  done
  echo "P3 $old -> $new"
done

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
{ echo "# History rewrite map: private commit id -> public commit id (prepare_public.sh, $MODE)"
  echo "# Every commit id changed when every PDF under sources/ was removed from the history (and the ids"
  echo "# scripts/test_preflight.sh replays were rewritten). Notes and CI records name the private ids."
  echo "# source_main $SRC_MAIN public_main $PUB_MAIN"
  [ "$MODE" = incremental ] && echo "# previous map $(basename "$PREV_MAP"): its commits keep their public ids"
  git -C risch-public.git rev-list main > pubcommits.txt
  awk 'NR == FNR { pub[$1] = 1; next } ($2 in pub)' pubcommits.txt map.txt | sort; } > history-rewrite-map.txt
rm -f pubcommits.txt
{ echo "source_url $SRC_URL"; echo "source_commit $COMMIT"; echo "source_main $SRC_MAIN"; echo "mode $MODE"
  [ "$MODE" = incremental ] && { echo "prev_map $PREV_MAP"; echo "prev_public_main $PREV_PUB"; }
  echo "public_main $PUB_MAIN"
  [ "$MODE" = full ] && echo "filter_repo $FILTER_REPO_VERSION"; true; } > source.txt
echo "prepare_public: done; public main $PUB_MAIN (from $SRC_MAIN) in $WORK/risch-public.git; nothing pushed"
echo "next: notes/pre-release/verify_public.sh $WORK"
