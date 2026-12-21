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
# fast-forward: no force, no tags. The published release's hashed app.* files are kept for one more release, and a
# returning visitor's cached page is checked to still work (web/parity/cached.mjs) before the push.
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
# The previous release's hashed assets, kept for one release (the lead, 2026-12-20): GitHub Pages lets browsers cache
# the unhashed files (index.html, page.js, worker.js, app.js) for about 10 minutes, so a returning visitor's cached
# app.js may ask for the previous release's app.<hash>.js/.wasm. Carried over: exactly the hashed files the published
# release's own app.js loads (followed through its .js files), in / and repl/; anything older is dropped, since the
# tree is rebuilt from SITE_DIR on every publish.
ADDED=""
if [ -n "$OLD" ]; then
  for p in $(python3 -I - "$C" "$OLD" <<'PY'
import re, subprocess, sys
C, OLD = sys.argv[1], sys.argv[2]
def blob(p):
    r = subprocess.run(['git', '-C', C, 'cat-file', 'blob', f'{OLD}:{p}'], capture_output=True)
    return r.stdout if r.returncode == 0 else None
pat = re.compile(rb'app\.[0-9a-f]{8,}\.(?:js|wasm)')
for d in ['', 'repl/']:
    todo, seen = [d + 'app.js'], set()
    while todo:
        b = blob(todo.pop())
        for m in set(pat.findall(b or b'')):
            q = d + m.decode()
            if q not in seen:
                seen.add(q)
                if q.endswith('.js'):
                    todo.append(q)
    for q in sorted(seen):
        print(q)
PY
  ); do
    if [ ! -e "$C/$p" ]; then git -C "$C" cat-file blob "$OLD:$p" > "$C/$p"; ADDED="$ADDED $p"; fi
  done
  echo "publish_web: kept from the published release for one release:${ADDED:- nothing (no hashed asset changed)}"
  # The check: the new tree with the published release's unhashed files put back (a returning visitor whose browser
  # cached them) must still answer on both pages; and, as its control, without the carried files it must not.
  T=$(mktemp -d -p "$WORK"); cp -a "$C"/. "$T"/; rm -rf "$T/.git"
  for p in index.html page.js worker.js app.js repl/index.html repl/repl.js repl/worker.js repl/app.js; do
    if git -C "$C" cat-file -e "$OLD:$p" 2>/dev/null; then git -C "$C" cat-file blob "$OLD:$p" > "$T/$p"; fi
  done
  eval "$("$HERE/web_tools.sh" env)" || die "the web toolchain is missing: nothing pushed"
  "$HERE/web_tools.sh" link > /dev/null
  node "$HERE/parity/cached.mjs" "$T" || die "a returning visitor's cached page would fail after this publish: nothing pushed"
  if [ -n "$ADDED" ]; then
    for p in $ADDED; do rm -f "$T/$p"; done
    if node "$HERE/parity/cached.mjs" "$T"; then die "control: the cached page loaded without the carried files: nothing pushed"; fi
    echo "publish_web: control: without the carried files, the cached page fails (as it should)"
  fi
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
