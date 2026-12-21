#!/bin/bash
# UW-preview: build the web site from one commit of CertiRisch (ADR 0070 §28).
#
#   scripts/build_run.sh 16384 -- web/build_web.sh [COMMIT] [SITE_DIR]
#
# COMMIT (default origin/main) is archived into an isolated project copy, $UWP_WORK/proj-<sha12>, whose
# .lake/packages is a real copy (never the shared checkout's) and whose .lake/build starts from $UWP_SEED_BUILD (a
# built .lake/build at or near COMMIT; default: the gate seed). In the copy it:
#   1. builds the native `certirisch` (the parity check's reference, from exactly this commit);
#   2. resolves web/'s dependencies offline and checks that the root's lakefile.toml, lake-manifest.json and
#      lean-toolchain are byte-identical to COMMIT's;
#   3. adds Lasm's library to web/'s lakefile (`lasm editor`, in the copy only) and builds web/Preview.lean (the
#      site's root page) and web/ReplPage.lean (repl/) with `lasm build --target browser` (release profile:
#      byte-reproducible);
#   4. assembles SITE_DIR (default $UWP_WORK/site-<sha12>): web/site/ (repl/ included), each entry's Lasm app.* files, LICENSE, NOTICE,
#      THIRD_PARTY_NOTICES, Lasm's notices, .nojekyll and build.json (the commit, the version from
#      Tool/BuildInfo.lean and the commit's date); web/finish_site.py then gives the code and stylesheets
#      content-hashed names and writes this release's build into the pages and workers; and prints the
#      SHA-256 of every file.
# Needs the web toolchain, Node 24.24.0 and @lasm/cli 0.11.0, in $WEB_TOOLS (default ~/scratch/web-tools; web/README.md,
# "Web toolchain"), or $UWP_NODE (a directory with bin/node) and $UWP_LASM (the lasm executable); web/web_tools.sh
# checks the versions first and stops with what is missing.
# Run it through scripts/build_run.sh (CLAUDE.md rule 18: the memory cap covers every Lean process it starts).
set -euo pipefail
REPO=$(cd "$(dirname "$0")/.." && pwd)
WORK=${UWP_WORK:-$HOME/scratch/uwp}
eval "$("$REPO/web/web_tools.sh" env build)" || { echo "build_web: the web toolchain is missing (above)"; exit 2; }
NODE=$UWP_NODE
LASM=$UWP_LASM
SEED=${UWP_SEED_BUILD:-$HOME/scratch/ci-local/seed/current/build}
PKGS=${UWP_PACKAGES:-$HOME/risch/.lake/packages}
COMMIT=${1:-origin/main}
SHA=$(git -C "$REPO" rev-parse --verify "$COMMIT^{commit}")
S12=${SHA:0:12}
SITE=${2:-$WORK/site-$S12}
P=$WORK/proj-$S12
export PATH=$NODE/bin:$PATH LASM_BUILD_JOBS=${LASM_BUILD_JOBS:-8}
"$LASM" --version >/dev/null
node -e 'process.exit(+process.versions.node.split(".")[0] >= 24 ? 0 : 1)' || { echo "build_web: Node >= 24 needed"; exit 2; }

echo "build_web: commit $SHA, project copy $P, site $SITE"
if [ ! -d "$P" ]; then
  mkdir -p "$P/.lake"
  git -C "$REPO" archive "$SHA" | tar -x -C "$P"
  [ -d "$SEED" ] && cp -a "$SEED" "$P/.lake/build" && chmod -R u+w "$P/.lake/build"
  # a real copy, dereferenced; the shared checkout's cyclic `packages/packages` link is skipped
  mkdir -p "$P/.lake/packages"
  for d in "$PKGS"/*; do [ "$(basename "$d")" = packages ] || cp -aL "$d" "$P/.lake/packages/"; done
fi
cd "$P"
lake build certirisch 2>&1 | tail -1
(cd web && lake resolve-deps 2>&1 | tail -1)
for f in lakefile.toml lake-manifest.json lean-toolchain; do
  git -C "$REPO" show "$SHA:$f" | cmp -s - "$f" || { echo "build_web: $f changed in the copy"; exit 1; }
done
(cd web && grep -q '^name = "lasm"' lakefile.toml || "$LASM" editor . >/dev/null)
# two entries, each its own bundle: the simple page (the site's root) and the REPL page (repl/)
rm -rf "$P/app-repl" "$P/app-simple"
(cd web && "$LASM" build ReplPage.lean --target browser --output "$P/app-repl")
(cd web && "$LASM" build Preview.lean --target browser --output "$P/app-simple")

rm -rf "$SITE" && mkdir -p "$SITE"
cp -a "$P"/web/site/. "$SITE/"
copy_app() {   # Lasm's app.* files, without the precompressed copies (GitHub Pages compresses itself)
  for f in "$1"/app.*; do case "$f" in *.br|*.gz) ;; *) cp "$f" "$2/" ;; esac; done
}
copy_app "$P/app-simple" "$SITE"
copy_app "$P/app-repl" "$SITE/repl"
cp "$P/LICENSE" "$SITE/LICENSE.txt"; cp "$P/NOTICE" "$SITE/NOTICE.txt"
cp "$P/THIRD_PARTY_NOTICES" "$SITE/THIRD_PARTY_NOTICES.txt"
cmp -s "$P/app-repl/THIRD_PARTY_NOTICES.txt" "$P/app-simple/THIRD_PARTY_NOTICES.txt" ||
  { echo "build_web: the two bundles' Lasm notices differ"; exit 1; }
cp "$P/app-repl/THIRD_PARTY_NOTICES.txt" "$SITE/THIRD_PARTY_NOTICES-lasm.txt"
touch "$SITE/.nojekyll"
VERSION=$(sed -n 's/^def version : String := "\(.*\)"$/\1/p' "$P/Tool/BuildInfo.lean")
[ -n "$VERSION" ] || { echo "build_web: no version in Tool/BuildInfo.lean"; exit 1; }
printf '{"commit": "%s", "version": "%s", "date": "%s", "lasm": "%s"}\n' "$SHA" "$VERSION" \
  "$(git -C "$REPO" show -s --format=%cs "$SHA")" "$("$LASM" --version | head -1)" > "$SITE/build.json"
# content-hashed names for the code and the stylesheets, this release's build in the pages and workers, the permanent
# worker.js stub (web/finish_site.py, from COMMIT's own copy; the lead's design v0, 2026-12-20)
python3 -I "$P/web/finish_site.py" "$SITE" || { echo "build_web: finish_site failed"; exit 1; }
cp "$P/.lake/build/bin/certirisch" "$WORK/certirisch-$S12"
(cd "$SITE" && find . -type f | LC_ALL=C sort | xargs sha256sum) > "$WORK/site-$S12.sha256"
cat "$WORK/site-$S12.sha256"
echo "build_web: site $SITE (native reference $WORK/certirisch-$S12)"
