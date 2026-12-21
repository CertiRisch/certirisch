#!/bin/bash
# UW-preview: publish the web site to GitHub Pages (ADR 0070 §28). Run by the lead only.
#
#   web/publish_web.sh SITE_DIR NATIVE_JSON WASM_JSON NATIVE_REPL_JSON
#
# SITE_DIR is web/build_web.sh's output for one commit; NATIVE_JSON, WASM_JSON and NATIVE_REPL_JSON are that site's
# parity run (web/parity: compare.py native and native-repl with the native binary build_web.sh built from the same
# commit, and parity.mjs on SITE_DIR; README.md has the commands). **Never automatic.** It refuses to run without an interactive terminal (stdin and stdout), or under CI
# (`CI` set). It re-runs the parity comparison (the pre-publish gate: it must pass), clones the site repository fresh,
# replaces its files with SITE_DIR's, shows what changes, and pushes only after the person types `publish` and the
# first 12 characters of the CertiRisch commit the site was built from. The push is one new commit on `main`, a
# fast-forward: no force, no tags. What the published release's pages load is kept for one more release
# (web/carry_over.py), and every pairing of old and new files a returning visitor's browser can make is checked to end
# in a correct answer or the reload line (web/parity/pairing.mjs) before the push, and checks Back and Forward on both
# pages (web/parity/history.mjs).
set -euo pipefail
die() { echo "publish_web: $*" >&2; exit 1; }
[ -t 0 ] && [ -t 1 ] || die "needs an interactive terminal: publishing needs a person's confirmation"
[ -z "${CI:-}" ] || die "refusing to run under CI: publishing needs a person's confirmation"
[ $# -eq 4 ] || die "usage: publish_web.sh SITE_DIR NATIVE_JSON WASM_JSON NATIVE_REPL_JSON"
SITE=$(cd "$1" && pwd); NAT=$2; WASM=$3; NREPL=$4
HERE=$(cd "$(dirname "$0")" && pwd)
SITE_URL=${SITE_URL:-git@github-certirisch-web:CertiRisch/certirisch.github.io.git}
WORK=${UWP_WORK:-$HOME/scratch/uwp}

SHA=$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["commit"])' "$SITE/build.json")
[ "${#SHA}" -eq 40 ] || die "build.json names no commit"
VERSION=$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1])).get("version", ""))' "$SITE/build.json")
[ -n "$VERSION" ] || die "build.json names no version"
python3 -I "$HERE/parity/compare.py" check "$NAT" "$WASM" "$NREPL" || die "the parity check failed: nothing pushed"
python3 -I - "$SITE" "$WASM" <<'EOF' || die "the parity run is not of this site: nothing pushed"
import json, sys
w = json.load(open(sys.argv[2]))
assert w.get('site_commit') == json.load(open(sys.argv[1] + '/build.json'))['commit']
EOF

C=$WORK/publish-site-$(date -u +%Y%m%dT%H%M%SZ)
git clone -q "$SITE_URL" "$C"
OLD=$(git -C "$C" rev-parse -q --verify HEAD || echo "")
git -C "$C" rm -rq --ignore-unmatch .
cp -a "$SITE"/. "$C"/
# The carry-over (the lead's design v0, 2026-12-20): GitHub Pages lets browsers cache every file for 10 minutes
# (max-age=600), index.html included, so a returning visitor may run the published release's pages for a while after
# the push. web/carry_over.py keeps every file the published index.html and repl/index.html reach, for one release
# (anything older is dropped: the tree is rebuilt from SITE_DIR on every publish). Then web/parity/pairing.mjs checks
# every pairing a browser can make (T1-T4 and their controls, both pages): each ends in a correct answer or the reload
# line. It must pass before the push.
EARLIER_SITES="ce70df6"   # Preview.1's site, the release whose worker broke Preview.2's page: T1's fixture
if [ -n "$OLD" ]; then
  T=$(mktemp -d -p "$WORK")
  mkdir "$T/old" "$T/pub"
  git -C "$C" archive "$OLD" | tar -x -C "$T/old"
  echo "publish_web: kept from the published release for one release:"
  python3 -I "$HERE/carry_over.py" "$T/old" "$C" | sed 's/^/  /'
  cp -a "$C"/. "$T/pub"/; rm -rf "$T/pub/.git"
  EARLIER=()
  for e in $EARLIER_SITES; do
    mkdir "$T/earlier-$e"; git -C "$C" archive "$e" | tar -x -C "$T/earlier-$e"; EARLIER+=("$T/earlier-$e")
  done
  eval "$("$HERE/web_tools.sh" env)" || die "the web toolchain is missing: nothing pushed"
  "$HERE/web_tools.sh" link > /dev/null
  node "$HERE/parity/pairing.mjs" "$T/old" "$SITE" "$T/pub" "$NAT" "$NREPL" "${EARLIER[@]}" ||
    die "the pairing check failed (a returning visitor would see something else than an answer or the reload line): nothing pushed"
  # Back and Forward on both pages (the lead, 2026-12-21): one history entry per submitted integral, answers kept
  node "$HERE/parity/history.mjs" "$SITE" ||
    die "the history check failed (Back and Forward on the pages): nothing pushed"
  rm -rf "$T"
fi
git -C "$C" add -A
if git -C "$C" diff --cached --quiet; then echo "publish_web: the site is already this build; nothing to push"; exit 0; fi
git -C "$C" -c user.name="CertiRisch site build" -c user.email="carl.mctague@bc.edu" commit -q \
  -m "Site for CertiRisch $VERSION" -m "Built by web/build_web.sh from CertiRisch $VERSION (private commit $SHA); parity check passed (web/parity)."
NEW=$(git -C "$C" rev-parse HEAD)
[ -z "$OLD" ] || git -C "$C" merge-base --is-ancestor "$OLD" "$NEW" || die "not a fast-forward: nothing pushed"
echo
echo "About to push to $SITE_URL (refs/heads/main only; one new commit; no tags, no force):"
git -C "$C" show --stat --format='%h %s' HEAD | head -40
echo
expected="publish ${SHA:0:12}"
read -r -p "Type exactly '$expected' to push, anything else to stop: " answer
[ "$answer" = "$expected" ] || die "not confirmed: nothing pushed"
git -C "$C" push "$SITE_URL" "HEAD:refs/heads/main"
now=$(git ls-remote "$SITE_URL" refs/heads/main | cut -f1)
[ "$now" = "$NEW" ] || die "after the push the site's main is $now, not $NEW"
echo "publish_web: pushed; the site's main is $NEW (CertiRisch $VERSION); GitHub Pages serves it within minutes"
