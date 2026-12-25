#!/usr/bin/env bash
# Verify a public copy built by prepare_public.sh (notes/pre-release-plan.md §4; the lead, 2026-12-18).
#
# Usage: notes/pre-release/verify_public.sh WORK_DIR [--no-repeat]
#   --no-repeat  skip the determinism check (a second, independent prepare run from the same source commit)
# Environment:
#   PUBLIC_URL   the public repository (default git@github-certirisch:CertiRisch/certirisch.git: the
#                ~/.ssh/config alias for CertiRisch/certirisch's own deploy key, ~/.ssh/id_ed25519_certirisch); read only (ls-remote, fetch)
#   GITLEAKS     the gitleaks executable (default: gitleaks on PATH; e.g. ~/scratch/gl-install/gitleaks, 8.30.1)
#   FILTER_REPO  passed to the repeat run (prepare_public.sh pins its version)
#
# Read-only on the private and public repositories. Exit 0 only if every check passes and every control fires; then
# it writes WORK_DIR/verify.ok (the public main it verified), which publish_public.sh requires.
# Checks:
#   0. the work directory is prepare_public.sh's (source.txt, the mirror's main = public_main);
#   1. refs: refs/heads/main only, no tag, no other ref, no remote;
#   2. no PDF anywhere in the public history, by path and by content (%PDF); control: the private clone has some;
#   3. no commit touches sources/*.pdf; control: the private clone has such commits;
#   4. gitleaks finds nothing in the whole public history, apart from the reviewed false positives listed by
#      fingerprint in gitleaks-ignore beside this script; control: it finds a planted fake token, also with that list;
#   5. LICENSE (the pinned Apache-2.0 text), NOTICE, THIRD_PARTY_NOTICES, the SymPy notice and the logo on main;
#   6. README.md: no draft marker, the licence files named, no private repository URL, every relative link resolves;
#   7. scripts/test_docs_only.sh and scripts/test_preflight.sh pass on the public tree (the latter replays the
#      rewritten commit ids);
#   8. the rewrite map covers every public commit;
#   9. determinism: a second prepare run from the same source commit gives the same public commits;
#  10. fast-forward: the public repository's main (if any) is an ancestor of the new main;
#  11. published ids kept (the lead, 2026-12-21): every commit of the previous release's map has the same public id in
#      this map; controls: the previous map with one id altered, and Preview.3's first copy (maps/fixtures/
#      preview3-first-copy.txt: a full rewrite that changed 10 published ids) must both fail;
#  12. the published main is the previous map's public_main;
#  13. a later source gives the same ids: preparing from a later private commit (LATER_COMMIT, default the private main
#      as cloned; when there is none yet, a local commit on the source in this work directory's own mirror, with a
#      small change and a message naming an earlier commit that is not its ancestor)
#      maps every commit of this release to the same public id;
#  14. no new commits: preparing from the previous release's own source gives exactly the published main;
#  15. rewrite_incremental.py's self-test (test_rewrite_incremental.sh: a PDF added and later deleted under sources/ is in
#      no public commit, the empty commit pruned; message ids of ancestors translated, others not; no new commits gives
#      the published main).
# Checks 2-4 scan every commit of the public history (rev-list --objects --all; git log --all; gitleaks --log-opts=--all),
# so every new commit, not only the tip.
set -uo pipefail
WORK=$(cd "${1:?usage: verify_public.sh WORK_DIR [--no-repeat]}" && pwd)
REPEAT=1; [ "${2:-}" = --no-repeat ] && REPEAT=0
PUBLIC_URL=${PUBLIC_URL:-git@github-certirisch:CertiRisch/certirisch.git}
GITLEAKS=${GITLEAKS:-gitleaks}
APACHE_SHA256=cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30
HERE=$(cd "$(dirname "$0")" && pwd)
M="$WORK/risch-public.git"; P="$WORK/private.git"; T="$WORK/tree"
fails=0
ok()   { echo "ok   $*"; }
bad()  { echo "FAIL $*"; fails=$((fails + 1)); }
check() { if [ "$2" = "$3" ]; then ok "$1 ($2)"; else bad "$1: got '$2', expected '$3'"; fi; }
rm -f "$WORK/verify.ok"

# 0. the work directory
[ -s "$WORK/source.txt" ] && [ -d "$M" ] && [ -d "$P" ] && [ -d "$T" ] || { echo "FAIL not a prepare_public.sh work directory"; exit 1; }
SRC_MAIN=$(awk '$1=="source_main"{print $2}' "$WORK/source.txt")
PUB_MAIN=$(awk '$1=="public_main"{print $2}' "$WORK/source.txt")
MODE=$(awk '$1=="mode"{print $2}' "$WORK/source.txt")
PREV_MAP=$(awk '$1=="prev_map"{print $2}' "$WORK/source.txt")
PREV_PUB=$(awk '$1=="prev_public_main"{print $2}' "$WORK/source.txt")
# mismatch A B: the entries of map A whose private id is absent from map B or has another public id there
mismatch() { python3 - "$1" "$2" <<'PY'
import sys
def load(p):
    return {f[0]: f[1] for f in (l.split() for l in open(p) if not l.startswith('#')) if len(f) == 2}
a, b = load(sys.argv[1]), load(sys.argv[2])
print(sum(1 for k, v in a.items() if b.get(k) != v))
PY
}
check "mirror main is source.txt's public_main" "$(git -C "$M" rev-parse main)" "$PUB_MAIN"
check "tree main is the mirror's" "$(git -C "$T" rev-parse HEAD)" "$PUB_MAIN"

# 1. refs
check "mirror refs" "$(git -C "$M" for-each-ref --format='%(refname)' | tr '\n' ' ')" "refs/heads/main "
check "mirror remotes" "$(git -C "$M" remote | wc -l)" 0
check "mirror tags" "$(git -C "$M" tag | wc -l)" 0

# 2. no PDF by path or content; control: the private clone has PDFs
objs=$(mktemp); git -C "$M" rev-list --objects --all > "$objs"
check "PDF paths in the public history" "$(grep -ciE '\.pdf$' "$objs")" 0
pdfcontent=$(cut -d' ' -f1 "$objs" | git -C "$M" cat-file --batch-check='%(objectname) %(objecttype)' \
  | awk '$2=="blob"{print $1}' | git -C "$M" cat-file --batch | python3 -c '
import sys
f = sys.stdin.buffer; n = 0
while True:
    h = f.readline()
    if not h: break
    oid, typ, size = h.split(); d = f.read(int(size)); f.read(1)
    n += d[:4] == b"%PDF"
print(n)')
check "PDF blobs by content in the public history" "$pdfcontent" 0
cp=$(git -C "$P" rev-list --objects --all | grep -ciE '\.pdf$')
if [ "$cp" -gt 0 ]; then ok "control: the private clone has $cp PDF paths"; else bad "control: no PDF in the private clone"; fi
rm -f "$objs"

# 3. no commit touches sources/*.pdf; control
check "public commits touching sources/*.pdf" "$(git -C "$M" log --all --oneline -- 'sources/*.pdf' | wc -l)" 0
cc=$(git -C "$P" log refs/heads/main --oneline -- 'sources/*.pdf' | wc -l)
if [ "$cc" -gt 0 ]; then ok "control: $cc private main commits touch sources/*.pdf"; else bad "control: none in the private main"; fi

# 4. gitleaks on the whole public history; control: a planted fake token is found
if command -v "$GITLEAKS" >/dev/null; then
  IGN="$HERE/gitleaks-ignore"
  [ -s "$IGN" ] || bad "no gitleaks-ignore beside this script"
  if "$GITLEAKS" git --no-banner --redact --log-opts=--all --gitleaks-ignore-path "$IGN" --report-format json \
       --report-path "$WORK/gitleaks.json" "$T" > "$WORK/gitleaks.log" 2>&1; then
    ok "gitleaks: no leak in the public history ($("$GITLEAKS" version); $(grep -vc '^#' "$IGN") reviewed fingerprints ignored)"
  else bad "gitleaks found leaks (see $WORK/gitleaks.json)"; fi
  ctl=$(mktemp -d)
  ( cd "$ctl" && git init -q && git config user.email t@example.invalid && git config user.name t &&
    python3 -c 'import random; r = random.Random(7); a = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789"
print("token = \"ghp_" + "".join(r.choice(a) for _ in range(36)) + "\"")' > cfg.py && git add cfg.py && git commit -qm c )
  if "$GITLEAKS" git --no-banner --log-opts=--all "$ctl" > /dev/null 2>&1; then bad "control: gitleaks missed a planted token"
  else ok "control: gitleaks finds a planted GitHub token"; fi
  if "$GITLEAKS" git --no-banner --log-opts=--all --gitleaks-ignore-path "$IGN" "$ctl" > /dev/null 2>&1; then
    bad "control: the ignore list hides a planted token"
  else ok "control: gitleaks finds the planted token with the ignore list too"; fi
  rm -rf "$ctl"
else bad "gitleaks not found (GITLEAKS=$GITLEAKS)"; fi

# 5. the public files on main
check "LICENSE sha256" "$(sha256sum "$T/LICENSE" 2>/dev/null | cut -d' ' -f1)" "$APACHE_SHA256"
check "NOTICE names the project and its copyright" "$(head -1 "$T/NOTICE" 2>/dev/null)/$(grep -c '^Copyright ' "$T/NOTICE" 2>/dev/null)" "CertiRisch/1"
check "THIRD_PARTY_NOTICES covers Rubi, SymPy, GMP, the logo" \
  "$(for w in 'Rubi' 'SymPy' 'GMP 6.3.0' 'logo'; do grep -q "$w" "$T/THIRD_PARTY_NOTICES" 2>/dev/null && echo -n y || echo -n n; done)" yyyy
check "SymPy notice" "$(grep -c 'The 22 entries of corpus/explog.json' "$T/corpus/LICENSE-sympy-test_risch.txt" 2>/dev/null)" 1
check "logo is a 640x640 PNG without ancillary chunks" "$(python3 - "$T/assets/certirisch-logo.png" <<'PY'
import struct, sys
try:
    d = open(sys.argv[1], 'rb').read()
except OSError:
    print('missing'); sys.exit()
w, h = struct.unpack('>II', d[16:24]); i = 8; seen = set()
while i < len(d):
    n, = struct.unpack('>I', d[i:i + 4]); seen.add(d[i + 4:i + 8].decode()); i += 12 + n
png = d[:8] == bytes([0x89, 0x50, 0x4E, 0x47, 0x0D, 0x0A, 0x1A, 0x0A])
extra = " ".join(sorted(seen - {"IHDR", "IDAT", "IEND"})) or "none"
print(png, f"{w}x{h}", extra)
PY
)" "True 640x640 none"
check "no JPEG in assets" "$(ls "$T"/assets/*.jp*g 2>/dev/null | wc -l)" 0

# 6. README.md
if grep -q 'BEFORE PUBLISHING' "$T/README.md"; then bad "README.md has the draft marker (BEFORE PUBLISHING): the lead's review, step P8"
else ok "README.md has no draft marker"; fi
check "README names LICENSE, NOTICE, THIRD_PARTY_NOTICES" \
  "$(for w in '`LICENSE`' '`NOTICE`' '`THIRD_PARTY_NOTICES`'; do grep -qF "$w" "$T/README.md" && echo -n y || echo -n n; done)" yyy
# no "[N at release]" / "[check at release]" placeholder left anywhere in the public tree (the lead, 2026-12-24)
if out=$(python3 "$HERE/check_release_markers.py" "$T" 2>&1); then ok "no release markers"
else bad "release markers left: $(grep -c ':[0-9]*: ' <<<"$out") ($(head -3 <<<"$out" | tr '\n' ';'))"; fi
check "README mentions no private repository URL" "$(grep -ciE 'github\.com[:/]mctague434' "$T/README.md")" 0
dead=$(cd "$T" && python3 - <<'PY'
import re, os
s = open("README.md", encoding="utf-8").read()
bad = []
for m in re.finditer(r"\]\(([^)\s]+)\)", s):
    u = m.group(1).split("#")[0]
    if not u or re.match(r"[a-z]+:", u):
        continue
    if not os.path.exists(u):
        bad.append(u)
print(" ".join(bad))
PY
)
check "README relative links that do not resolve" "$dead" ""

# 7. the public tree's own self-tests
( cd "$T" && bash scripts/test_docs_only.sh > "$WORK/test_docs_only.out" 2>&1 ) \
  && ok "test_docs_only.sh" || bad "test_docs_only.sh (see $WORK/test_docs_only.out)"
( cd "$T" && bash scripts/test_preflight.sh > "$WORK/test_preflight.out" 2>&1 ) \
  && ok "test_preflight.sh (replays the rewritten commit ids)" || bad "test_preflight.sh (see $WORK/test_preflight.out)"

# 8. the rewrite map covers every public commit
pub=$(mktemp); mapn=$(mktemp)
git -C "$M" rev-list main | sort > "$pub"
grep -v '^#' "$WORK/history-rewrite-map.txt" | awk 'NF==2{print $2}' | sort -u > "$mapn"
check "public commits missing from the rewrite map" "$(comm -23 "$pub" "$mapn" | wc -l)" 0
check "map entries that are not public commits" "$(comm -13 "$pub" "$mapn" | wc -l)" 0
rm -f "$pub" "$mapn"

# 9. determinism: an independent prepare run from the same source commit
if [ "$REPEAT" = 1 ]; then
  R="$WORK/repeat"; rm -rf "$R"
  if SRC_URL="$P" bash "$HERE/prepare_public.sh" "$R" "$SRC_MAIN" "${PREV_MAP:-none}" > "$WORK/repeat.log" 2>&1; then
    check "repeat run: same source main" "$(awk '$1=="source_main"{print $2}' "$R/source.txt")" "$SRC_MAIN"
    check "repeat run: same public main" "$(git -C "$R/risch-public.git" rev-parse main)" "$PUB_MAIN"
    check "repeat run: same public commits" \
      "$(git -C "$R/risch-public.git" rev-list main | sha256sum | cut -c1-16)" "$(git -C "$M" rev-list main | sha256sum | cut -c1-16)"
  else bad "repeat run failed (see $WORK/repeat.log)"; fi
else echo "skip determinism check (--no-repeat)"; fi

# 10. fast-forward against what is public
if remote=$(git ls-remote "$PUBLIC_URL" refs/heads/main 2> "$WORK/ls-remote.err"); then
  OLD=$(echo "$remote" | awk '{print $1}')
  if [ -z "$OLD" ]; then ok "fast-forward: the public repository has no main yet (first publication)"
  else
    F="$WORK/ffcheck.git"; rm -rf "$F"
    git clone -q --bare --no-local "$M" "$F" && git -C "$F" fetch -q "$PUBLIC_URL" "refs/heads/main:refs/pub/main"
    if git -C "$F" merge-base --is-ancestor "$OLD" "$PUB_MAIN"; then
      ok "fast-forward: public main $OLD is an ancestor of $PUB_MAIN ($(git -C "$F" rev-list --count "$OLD..$PUB_MAIN") new commits)"
    else bad "NOT a fast-forward: public main $OLD is not an ancestor of $PUB_MAIN"; fi
    rm -rf "$F"
  fi
else bad "cannot read $PUBLIC_URL (create the repository, or check access): $(head -1 "$WORK/ls-remote.err")"; fi

# 11.-13. the previous release's ids (incremental mode)
if [ "$MODE" = incremental ]; then
  MAPW="$WORK/history-rewrite-map.txt"
  check "11. previous map entries with another public id here" "$(mismatch "$PREV_MAP" "$MAPW")" 0
  alt=$(mktemp); awk 'BEGIN{d=0} !/^#/ && NF==2 && !d {c=substr($2,1,1); $2=(c=="0"?"1":"0") substr($2,2); d=1} {print}' "$PREV_MAP" > "$alt"
  n=$(mismatch "$alt" "$MAPW")
  if [ "$n" -gt 0 ]; then ok "control: a previous map with one altered id is caught ($n)"; else bad "control: an altered id is not caught"; fi
  first=$(mktemp); python3 - "$MAPW" "$HERE/maps/fixtures/preview3-first-copy.txt" > "$first" <<'PY'
import sys
fx = {f[0]: f[1] for f in (l.split() for l in open(sys.argv[2]) if not l.startswith('#')) if len(f) == 2}
for l in open(sys.argv[1]):
    f = l.split()
    print(f"{f[0]} {fx[f[0]]}" if len(f) == 2 and f[0] in fx and not l.startswith('#') else l.rstrip('\n'))
PY
  n=$(mismatch "$PREV_MAP" "$first")
  if [ "$n" -gt 0 ]; then ok "control: Preview.3's first copy (10 changed published ids) is caught ($n)"; else bad "control: the first copy is not caught"; fi
  rm -f "$alt" "$first"
  if pubnow=$(git ls-remote "$PUBLIC_URL" refs/heads/main 2>/dev/null | awk '{print $1}'); then
    check "12. the published main is the previous map's public_main" "$pubnow" "$PREV_PUB"
  else bad "12. cannot read $PUBLIC_URL"; fi
  LATER=${LATER_COMMIT:-$(git -C "$P" rev-parse -q --verify refs/source/head || true)}
  # no later private commit yet (the source is the private main's head): a local one in this work directory's own
  # private mirror, never pushed, that tests what went wrong in Preview.3's first copy (the lead, 2026-12-21): a small
  # change (so it is not pruned) and a message naming an earlier commit that is not one of its ancestors (a branch tip
  # not merged into the source). Its own rewrite may translate that id or not; every commit up to the release must keep
  # its id.
  if [ -z "$LATER" ] || [ "$LATER" = "$SRC_MAIN" ]; then
    X=$(git -C "$P" for-each-ref --sort=-committerdate --format='%(objectname)' refs/heads | while read -r r; do
      git -C "$P" merge-base --is-ancestor "$r" "$SRC_MAIN" || { echo "$r"; break; }; done)
    LT=$(mktemp -d); mkdir "$LT/wt"
    blob=$(echo "verify_public.sh: a later change (local)" | git -C "$P" hash-object -w --stdin)
    tree=$(GIT_INDEX_FILE="$LT/index" GIT_WORK_TREE="$LT/wt" sh -c "git -C '$P' read-tree '$SRC_MAIN' &&
      git -C '$P' update-index --add --cacheinfo 100644,$blob,notes/verify-later.txt && git -C '$P' write-tree")
    rm -rf "$LT"
    LATER=$(GIT_AUTHOR_NAME=verify GIT_AUTHOR_EMAIL=verify@example.invalid GIT_COMMITTER_NAME=verify \
      GIT_COMMITTER_EMAIL=verify@example.invalid git -C "$P" commit-tree -p "$SRC_MAIN" \
      -m "verify_public: a later commit (local); it names ${X:0:9}, an earlier commit that is not one of its ancestors" \
      "$tree") && git -C "$P" update-ref refs/verify/later "$LATER" &&
      echo "13. a local later commit $LATER (adds notes/verify-later.txt; names ${X:0:9}, not an ancestor)"
  fi
  if [ -n "$LATER" ] && [ "$LATER" != "$SRC_MAIN" ] && git -C "$P" merge-base --is-ancestor "$SRC_MAIN" "$LATER"; then
    L="$WORK/later"; rm -rf "$L"
    if SRC_URL="$P" bash "$HERE/prepare_public.sh" "$L" "$LATER" "$PREV_MAP" > "$WORK/later.log" 2>&1; then
      check "13. this release's commits with another id when prepared from the later commit $LATER" \
        "$(mismatch "$MAPW" "$L/history-rewrite-map.txt")" 0
    else bad "13. the run from the later commit failed (see $WORK/later.log)"; fi
  else bad "13. no later private commit descending from $SRC_MAIN (set LATER_COMMIT)"; fi
  PREV_SRC=$(grep -o 'source_main [0-9a-f]\{40\}' "$PREV_MAP" | head -1 | cut -d' ' -f2)
  Z="$WORK/nonew"; rm -rf "$Z"
  if SRC_URL="$P" bash "$HERE/prepare_public.sh" "$Z" "$PREV_SRC" "$PREV_MAP" > "$WORK/nonew.log" 2>&1; then
    check "14. no new commits: the public main prepared from the previous source" \
      "$(git -C "$Z/risch-public.git" rev-parse main)" "$PREV_PUB"
  else bad "14. the run from the previous source failed (see $WORK/nonew.log)"; fi
  bash "$HERE/test_rewrite_incremental.sh" > "$WORK/test_rewrite_incremental.out" 2>&1 \
    && ok "15. test_rewrite_incremental.sh" || bad "15. test_rewrite_incremental.sh (see $WORK/test_rewrite_incremental.out)"
else echo "skip 11-13 (mode $MODE: no previous map)"; fi

if [ "$fails" -eq 0 ]; then
  echo "$PUB_MAIN $(date -u +%FT%TZ)" > "$WORK/verify.ok"
  echo "verify_public: all checks ok (public main $PUB_MAIN)"
else echo "verify_public: $fails check(s) failed"; exit 1; fi
