#!/usr/bin/env bash
# The web toolchain (web/README.md, "Web toolchain"; the lead, 2026-12-20): Node, Lasm and puppeteer-core at exact
# versions in one stable location, $WEB_TOOLS (default ~/scratch/web-tools), with their versions and lockfile hashes in
# $WEB_TOOLS/VERSIONS. Checked before every web build and parity run, so a missing or different tool fails here, with
# what is wrong and how to install it, instead of somewhere inside a two-hour build.
#
#   web/web_tools.sh check [build]   check every tool (`build`: only Node and Lasm, what build_web.sh needs)
#   web/web_tools.sh env [build]     check, then print `export` lines for eval: WEB_TOOLS, UWP_NODE, UWP_LASM, CHROME,
#                                    and PATH with the toolchain's Node first
#   web/web_tools.sh link            check, then link web/parity/node_modules to the toolchain's puppeteer-core
#
# UWP_NODE (a directory with bin/node) and UWP_LASM (the lasm executable) override the toolchain's own, as in
# build_web.sh; whatever is used is checked against the same versions. Exit 0 if every tool checked is there at its
# version, 2 otherwise.
set -euo pipefail
NODE_V=24.24.0
LASM_V=0.11.0
PUPPETEER_V=24.43.1
WEB_TOOLS=${WEB_TOOLS:-$HOME/scratch/web-tools}
NODE=${UWP_NODE:-$WEB_TOOLS/node}
LASM=${UWP_LASM:-$WEB_TOOLS/lasm/node_modules/.bin/lasm}
PUPPETEER=$WEB_TOOLS/puppeteer/node_modules
CHROME=${CHROME:-/usr/bin/google-chrome}
HERE=$(cd "$(dirname "$0")" && pwd)
mode=${1:-check}; scope=${2:-all}

bad=0
fail() { echo "web_tools: $*" >&2; bad=1; }
how="install as in web/README.md, \"Web toolchain\" (versions in \$WEB_TOOLS/VERSIONS)"

nv=$("$NODE/bin/node" --version 2>/dev/null || true)
[ "$nv" = "v$NODE_V" ] || fail "Node $NODE_V needed at $NODE/bin/node, found '${nv:-nothing}'; $how"
if [ -z "$bad" ] || [ "$bad" = 0 ]; then
  lv=$(PATH="$NODE/bin:$PATH" "$LASM" --version 2>/dev/null | head -1 || true)
  case "$lv" in "lasm $LASM_V "*) ;; *) fail "@lasm/cli $LASM_V needed at $LASM, found '${lv:-nothing}'; $how";; esac
fi
if [ "$scope" != build ]; then
  pv=$(grep -o '"version": *"[^"]*"' "$PUPPETEER/puppeteer-core/package.json" 2>/dev/null | head -1 | sed 's/.*"\([^"]*\)"$/\1/' || true)
  [ "$pv" = "$PUPPETEER_V" ] || fail "puppeteer-core $PUPPETEER_V needed in $PUPPETEER, found '${pv:-nothing}'; $how"
  [ -x "$CHROME" ] || fail "Google Chrome needed at $CHROME (or set CHROME)"
fi
[ "$bad" = 0 ] || exit 2

case "$mode" in
  check) echo "web_tools: ok (Node $NODE_V, @lasm/cli $LASM_V$([ "$scope" = build ] || echo ", puppeteer-core $PUPPETEER_V, $("$CHROME" --version 2>/dev/null)"); $WEB_TOOLS)";;
  env) printf 'export WEB_TOOLS=%q UWP_NODE=%q UWP_LASM=%q CHROME=%q PATH=%q\n' \
         "$WEB_TOOLS" "$NODE" "$LASM" "$CHROME" "$NODE/bin:$PATH";;
  link) ln -sfn "$PUPPETEER" "$HERE/parity/node_modules"
        echo "web_tools: web/parity/node_modules -> $PUPPETEER";;
  *) echo "usage: web/web_tools.sh check|env|link [build]" >&2; exit 2;;
esac
