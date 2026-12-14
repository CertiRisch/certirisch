#!/usr/bin/env bash
# Verify the public copy prepared by prepare_public.sh (notes/pre-release-plan.md §2.4 and §4).
#
# Usage: notes/pre-release/verify_public.sh WORK_DIR
# Environment: SRC_GIT  the private repository's checkout, for the controls (default ~/risch).
# Read-only on both repositories. Exit 0 only if every check passes and every control fires.
set -uo pipefail
WORK=$(cd "${1:?usage: verify_public.sh WORK_DIR}" && pwd)
SRC_GIT=${SRC_GIT:-$HOME/risch}
M="$WORK/risch-public.git"; W="$WORK/wt-public"
fails=0
ok()   { echo "ok   $*"; }
bad()  { echo "FAIL $*"; fails=$((fails + 1)); }
check() { if [ "$2" = "$3" ]; then ok "$1 ($2)"; else bad "$1: got $2, expected $3"; fi; }

# The 16 removed blobs (one blob each in the private history; notes/pre-release-plan.md §1)
BLOBS="e798b3d2d04d39de2836728f54bc27ee6e427433 6aa3a16d7510e413b6390404f24cfd4a1aa5a6a9
e514ff9b32d9a081a04c1f4b6bd7ed8a991177af ac9bf4f5d4205934c7658ef449f5ee7c50958b0a
029c783661fbf0ff567f4abaa84d087e39062e58 065c0fe0406d27cde153c72dee84a6063fd1e97d
3a6c98ce52d72bb7eac305379d40ba07c5f2d08a 4113bd8a1156316abb33fbe4436dcc558756a884
4bd0478e4e7ced00cbf78a6da42dbce089b5a5de 4ce826c74adf3c86ae5be1dee9480d349574daec
59b7dfa3bf961888135845ffbd9f670632f717d8 6ba0ded828c1605fb12a6933712233061a4f3c92
ab322138423d38e296cc40ce603f34a536d66415 d0947c31d417e646790f0c3a1fd5f7d7e07f66ef
f5393b8d5873c223057a0aa0f821900d280fd8b1 faacfbe3adc5b464a54567bb8b31cb7358e24516"
KEEP_PDFS="6b7703a322e8174470051a5f302d2eb0edc22ebc
bb8e14b9a130223d5a82beb478abd199a260781c
d33d9e45d6064cd3bcd7292a27df7c718f9e354f"

# 0. the mirror has no remote, and only main and release tags
check "mirror remotes" "$(git -C "$M" remote | wc -l)" 0
check "refs other than main and v* tags" \
  "$(git -C "$M" for-each-ref --format='%(refname)' | grep -cvE '^refs/(heads/main|tags/v[0-9].*)$')" 0
check "every tag is on main" \
  "$(for t in $(git -C "$M" tag); do git -C "$M" merge-base --is-ancestor "$t" main || echo "$t"; done | wc -l)" 0

# 1. none of the 16 blobs is reachable (exact full ids); control: all 16 exist in the private repo
objs=$(mktemp); git -C "$M" rev-list --objects --all > "$objs"
check "removed blobs reachable in the mirror" "$(cut -d' ' -f1 "$objs" | grep -cxF -f <(echo "$BLOBS" | tr ' ' '\n' | grep .))" 0
check "control: removed blobs present in the private repo" \
  "$(echo "$BLOBS" | tr ' ' '\n' | grep . | git -C "$SRC_GIT" cat-file --batch-check | grep -vc missing)" 16

# 2. no commit touches a removed path; control: the private repo has such commits
n=0; c=0
while read -r p; do
  n=$((n + $(git -C "$M" log --all --oneline -- "$p" | wc -l)))
  c=$((c + $(git -C "$SRC_GIT" log --all --oneline -- "$p" | wc -l)))
done < "$WORK/removed.txt"
check "commits touching removed paths (mirror)" "$n" 0
if [ "$c" -gt 0 ]; then ok "control: private repo has $c such commits"; else bad "control: private repo has none"; fi

# 3. the only PDF blobs are the three CC BY files, by path and by content (%PDF)
pdfpaths=$(grep -iE '\.pdf$' "$objs" | cut -d' ' -f1 | sort -u)
check "PDF blobs by path" "$pdfpaths" "$KEEP_PDFS"
pdfcontent=$(awk '{print $1}' "$objs" | git -C "$M" cat-file --batch-check='%(objectname) %(objecttype)' \
  | awk '$2=="blob"{print $1}' | git -C "$M" cat-file --batch | python3 -c '
import sys
f = sys.stdin.buffer
while True:
    h = f.readline()
    if not h: break
    oid, typ, n = h.split(); d = f.read(int(n)); f.read(1)
    if d[:4] == b"%PDF": print(oid.decode())' | sort -u)
check "PDF blobs by content" "$pdfcontent" "$KEEP_PDFS"

# 4. the commit map covers every published commit except the ones added after the rewrite
pub=$(mktemp); mapn=$(mktemp)
git -C "$M" rev-list --all | sort > "$pub"
grep -v '^#' "$W/notes/history-rewrite-map.txt" | awk 'NF==2{print $2}' | sort -u > "$mapn"
added=$(comm -23 "$pub" "$mapn" | wc -l)
rewritten_main=$(awk '$3=="refs/heads/main"{print $2}' "$M/filter-repo/ref-map")
added_expected=$(git -C "$M" rev-list --count "$rewritten_main..main")
check "published commits outside the map (the post-rewrite commits)" "$added" "$added_expected"
check "map entries not published" "$(comm -13 "$pub" "$mapn" | wc -l)" 0

# 5. the added files
check "LICENSE sha256" "$(sha256sum "$W/LICENSE" | cut -d' ' -f1)" cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30
check "SymPy notice present" "$(test -s "$W/corpus/LICENSE-sympy-test_risch.txt" && echo yes)" yes
check "logo is PNG" "$(python3 -c "from PIL import Image; print(Image.open('$W/assets/certirisch-logo.png').format)")" PNG
check "logo size" "$(python3 -c "from PIL import Image; print('%dx%d' % Image.open('$W/assets/certirisch-logo.png').size)")" 640x640
check "logo ancillary chunks (no metadata)" "$(python3 -c "
import struct
d = open('$W/assets/certirisch-logo.png', 'rb').read(); i = 8; seen = set()
while i < len(d):
    n, = struct.unpack('>I', d[i:i + 4]); seen.add(d[i + 4:i + 8].decode()); i += 12 + n
print(' '.join(sorted(seen - {'IHDR', 'IDAT', 'IEND'})) or 'none')")" none
check "no JPEG logo" "$(ls "$W"/assets/*.jpg 2>/dev/null | wc -l)" 0

# 6. documentation-only checker and its self-test on the public tree
( cd "$W" && bash scripts/test_docs_only.sh > "$WORK/test_docs_only.out" 2>&1 ) \
  && ok "test_docs_only.sh" || bad "test_docs_only.sh (see $WORK/test_docs_only.out)"
( cd "$W" && bash scripts/test_preflight.sh > "$WORK/test_preflight.verify.out" 2>&1 ) \
  && ok "test_preflight.sh" || bad "test_preflight.sh (see $WORK/test_preflight.verify.out)"

# 7. the README: the draft's marker must be gone (its Status table updated to milestone 3, step P8)
if grep -q 'BEFORE PUBLISHING' "$W/README.md"; then bad "README.md still has the draft's BEFORE PUBLISHING marker (step P8)"
else ok "README.md has no BEFORE PUBLISHING marker"; fi

rm -f "$objs" "$pub" "$mapn"
if [ "$fails" -eq 0 ]; then echo "verify_public: all checks ok"; else echo "verify_public: $fails check(s) failed"; exit 1; fi
