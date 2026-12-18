#!/usr/bin/env bash
# Prepare the public copy of the repository (notes/pre-release-plan.md §4).
#
# Usage: notes/pre-release/prepare_public.sh WORK_DIR
#   WORK_DIR  a new directory (e.g. ~/scratch/publish-YYYYMMDD); must not exist.
# Environment:
#   SRC_URL   the private repository (default git@github.com:mctague434/risch.git)
#   LOGO_SRC  the logo's source image (default ~/scratch/publish/logo-source.jpg,
#             SHA-256 66ac6da0b1f667b4…; the original is ~/risch/standing-on-the-shoulders-of-giants.jpg,
#             untracked, never committed to the private repository)
#   SRC_GIT   a checkout of the private repository with every commit (default ~/risch), for P7b
#   FILTER_REPO  the git-filter-repo executable (default: git-filter-repo on PATH;
#             `python3 -m venv V && V/bin/pip install git-filter-repo`)
#
# Works only on a fresh mirror clone inside WORK_DIR, never on the private repository or a session's
# worktree. It pushes nothing anywhere: the mirror's origin is removed first (a mirror's `git push`
# would mirror-push to the private repository and delete its branches), and wt-public's origin is
# the local mirror. The README commit is a separate, later step (§4, step P8).
set -euo pipefail
WORK=${1:?usage: prepare_public.sh WORK_DIR}
SRC_URL=${SRC_URL:-git@github.com:mctague434/risch.git}
LOGO_SRC=${LOGO_SRC:-$HOME/scratch/publish/logo-source.jpg}
FILTER_REPO=${FILTER_REPO:-git-filter-repo}
APACHE_SHA256=cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30
LOGO_SRC_SHA256=66ac6da0b1f667b4103afe01bd9dcc28e43df19e07c84616bb2a6b2a6d63c62b
TRAILER=$'\n\nCo-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>'
die() { echo "prepare_public: $*" >&2; exit 1; }

[ ! -e "$WORK" ] || die "$WORK exists; use a new directory"
command -v "$FILTER_REPO" >/dev/null || die "git-filter-repo not found (FILTER_REPO=$FILTER_REPO)"
[ "$(sha256sum "$LOGO_SRC" | cut -d' ' -f1)" = "$LOGO_SRC_SHA256" ] || die "logo source checksum differs: $LOGO_SRC"
mkdir -p "$WORK"; WORK=$(cd "$WORK" && pwd); cd "$WORK"

# P1. fresh mirror; no remote; main and the release tags only
git clone -q --mirror "$SRC_URL" risch-public.git
cd risch-public.git
git remote remove origin 2>/dev/null
[ -z "$(git remote)" ] || die "the mirror still has a remote"
git for-each-ref --format='delete %(refname)' | grep -vE ' refs/(heads/main|tags/v[0-9][^ ]*)$' | git update-ref --stdin
echo "P1 refs kept:"; git for-each-ref --format='  %(refname)'
OLD_MAIN=$(git rev-parse refs/heads/main)

# P2. remove the 16 copyrighted PDFs from all history (--force: the remote was removed on purpose)
cat > ../removed.txt <<'EOF'
sources/risch1969.pdf
sources/risch1970.pdf
sources/rosenlicht1972.pdf
sources/rosenlicht-1976.pdf
sources/marchisotto.pdf
sources/trager1984-thesis.pdf
sources/bronstein1998-tutorial.pdf
sources/conrad-elemint.pdf
sources/churchill2006.pdf
sources/davenport2016.pdf
sources/hebisch2021.pdf
sources/lie2018.pdf
sources/raab2013.pdf
sources/kauers2008.pdf
sources/xu2021-verified-integrals.pdf
sources/hku1996-integration-finite-terms.pdf
EOF
"$FILTER_REPO" --force --invert-paths --paths-from-file ../removed.txt
NEW_MAIN=$(git rev-parse refs/heads/main)
echo "P2 main: $OLD_MAIN -> $NEW_MAIN"

# P3. working clone (origin = the local mirror)
cd "$WORK"
git clone -q risch-public.git wt-public
cd wt-public
git config user.name "Carl McTague"
git config user.email carl.mctague@bc.edu
[ "$(git remote get-url origin)" = "$WORK/risch-public.git" ] || die "wt-public's origin is not the local mirror"

# P4. LICENSE: Apache-2.0, verbatim from apache.org (checksum pinned). Since 2026-12-18 LICENSE is on the private
# main (with NOTICE and THIRD_PARTY_NOTICES; the lead): then only its checksum is checked, and nothing is committed.
if git ls-files --error-unmatch LICENSE >/dev/null 2>&1; then
  [ "$(sha256sum LICENSE | cut -d' ' -f1)" = "$APACHE_SHA256" ] || die "LICENSE on main differs from the pinned Apache-2.0 text"
  echo "P4: LICENSE already present (checksum ok); skipped"
else
  curl -fsS https://www.apache.org/licenses/LICENSE-2.0.txt -o LICENSE
  [ "$(sha256sum LICENSE | cut -d' ' -f1)" = "$APACHE_SHA256" ] || die "LICENSE checksum differs from the rehearsal's"
  git add -- LICENSE
  git commit -q -m "LICENSE: Apache License 2.0 (as Mathlib), verbatim from apache.org/licenses/LICENSE-2.0.txt$TRAILER" -- LICENSE
fi

# P5. the SymPy notice for the explog.json entries from test_risch.py
NSYM=$(python3 -c '
import json
d = json.load(open("corpus/explog.json"))
d = d if isinstance(d, list) else d.get("entries", d)
print(sum(1 for e in d if e.get("source", "").startswith("SymPy 1.14.0 sympy/integrals/tests/test_risch.py")))')
[ "$NSYM" = 22 ] || die "expected 22 SymPy test_risch.py entries in corpus/explog.json, found $NSYM: update the notice"
{ cat <<'EOF'
Notice for the SymPy-derived entries of the exp/log corpus

The 22 entries of corpus/explog.json whose "source" field reads
"SymPy 1.14.0 sympy/integrals/tests/test_risch.py, line N" are integrands
taken from that file of SymPy 1.14.0 (the same integrands recur in the corpus
result files derived from explog.json, e.g. corpus/explog_results.json).
SymPy is distributed under the 3-clause BSD licence below, reproduced from
the sympy==1.14.0 wheel (sympy-1.14.0.dist-info/licenses/LICENSE; identical
to sources/sympy-1.14.0-LICENSE.txt).

--------------------------------------------------------------------------

EOF
  cat sources/sympy-1.14.0-LICENSE.txt; } > corpus/LICENSE-sympy-test_risch.txt
git add -- corpus/LICENSE-sympy-test_risch.txt
git commit -q -m "corpus/: SymPy 3-clause BSD notice for the 22 explog.json entries from SymPy 1.14.0's test_risch.py$TRAILER" -- corpus/LICENSE-sympy-test_risch.txt

# P6. the commit map (old SHA -> new SHA), plan §2.3
MAP=../risch-public.git/filter-repo/commit-map
{ echo "# History rewrite map (public release, $(date -u +%F))"
  echo "#"
  echo "# Every commit SHA changed when 16 copyrighted PDFs under sources/ were removed from all"
  echo "# history (git filter-repo --invert-paths; notes/pre-release-plan.md §2). Notes and CI records"
  echo "# (notes/ci-runs/<sha>.md) name the old SHAs; this map gives the new one for each."
  echo "# Format: <old SHA> <new SHA>. Refs (main and the release tags) at the end."
  echo "#"
  tail -n +2 "$MAP"
  echo "#"
  echo "# refs: <old> <new> <ref>"
  tail -n +2 ../risch-public.git/filter-repo/ref-map; } > notes/history-rewrite-map.txt
git add -- notes/history-rewrite-map.txt
git commit -q -m "notes/history-rewrite-map.txt: old SHA -> new SHA for every published commit and ref (pre-release plan §2.3)$TRAILER" -- notes/history-rewrite-map.txt

# P7. the logo: 640x640 PNG (the lead, 2026-12-13), no ancillary chunks. The source's metadata
# (EXIF, XMP and its ICC profile, GIMP's built-in sRGB) is dropped by clearing im.info: PIL's PNG
# writer would otherwise copy the ICC profile.
mkdir -p assets
python3 - "$LOGO_SRC" <<'PY'
import sys
from PIL import Image
im = Image.open(sys.argv[1]).convert("RGB")
w, h = im.size
if w > 640:
    im = im.resize((640, round(h * 640 / w)), Image.LANCZOS)
im.info = {}
im.save("assets/certirisch-logo.png", "PNG", optimize=True)
PY
git add -- assets/certirisch-logo.png
git commit -q -m "assets/certirisch-logo.png: the CertiRisch logo (640x640 PNG, metadata stripped)$TRAILER" -- assets/certirisch-logo.png

# P7b. test_preflight.sh's replayed commits under their new ids (approved by the lead, 2026-12-03).
# Every commit id the script *executes* is looked up in the map and replaced throughout that file; the
# files the test reads must be identical at the old and new ids. Which ids are executed is decided by
# notes/pre-release/exec_ids.py (the lead, 2026-12-13): an argument of any `git` command or of any shell
# function the file defines, naming a commit of the private repository. It replaced a pattern that named
# the helpers one by one and missed `row0051` (findings F2); self-test notes/pre-release/test_exec_ids.sh.
SRC_GIT=${SRC_GIT:-$HOME/risch}
OUTSIDE=$(python3 notes/pre-release/exec_ids.py --repo "$SRC_GIT" $(git ls-files scripts .github | grep -vx scripts/test_preflight.sh))
[ -z "$OUTSIDE" ] || die "other scripts execute fixed commit ids; extend this step (and get it signed off): $OUTSIDE"
IDS=$(python3 notes/pre-release/exec_ids.py --repo "$SRC_GIT" scripts/test_preflight.sh | cut -d: -f3 | sort -u)
[ -n "$IDS" ] || die "exec_ids.py found no executed id in test_preflight.sh (expected at least the 2026-12-03 three)"
for old in $IDS; do
  if git cat-file -e "$old^{commit}" 2>/dev/null; then echo "P7b $old exists after the rewrite"; continue; fi
  full=$(grep -E "^$old" "$MAP" | awk '{print $2}')
  [ "$(echo "$full" | wc -w)" = 1 ] || die "$old: not exactly one entry in the commit map"
  new=${full:0:8}
  git rev-parse -q --verify "$new^{commit}" >/dev/null || die "$new is not a unique commit prefix"
  for p in Test/Adr7Statements.lean notes/lemma-map.md Test/Adr57K03Binders.lean; do
    a=$(git -C "$SRC_GIT" rev-parse -q --verify "$old:$p" 2>/dev/null || true)
    b=$(git rev-parse -q --verify "$new:$p" 2>/dev/null || true)
    [ "$a" = "$b" ] || die "$old -> $new: $p differs"
  done
  sed -i "s/\\b$old\\b/$new/g" scripts/test_preflight.sh
  echo "P7b $old -> $new"
done
bash scripts/test_preflight.sh > ../test_preflight.out 2>&1 || die "test_preflight.sh fails after the id fix: ../test_preflight.out"
tail -1 ../test_preflight.out
if ! git diff --quiet -- scripts/test_preflight.sh; then
  git commit -q -m "test_preflight.sh: the replayed commits under their rewritten SHAs (notes/history-rewrite-map.txt); same files at each (checked); mechanical substitution only (approved by the lead, 2026-12-03)$TRAILER" -- scripts/test_preflight.sh
fi

git push -q origin main
echo "prepare_public: done; public main $(git rev-parse HEAD) in $WORK/risch-public.git (nothing pushed elsewhere)"
echo "next: notes/pre-release/verify_public.sh $WORK, then the README (P8) and local CI (P9)"
