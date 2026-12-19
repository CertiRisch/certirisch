# Sourced (bash): T1, warm gate builds seeded from the last passed gate (lead, 2026-12-17; design
# ~/scratch/fqperf2/t1-design.md, PROPOSED for sign-off with its measurement).
#
# A seed is the container's own .lake/build from a scripts/ci_local/gate_merge.sh run whose gate
# passed and whose merge was pushed: $SEED_DIR/<merge sha>/{build/,MANIFEST,files.sha256}, read-only,
# with $SEED_DIR/current a symlink to it. Only one is kept. Never a host build, a failed gate, a plain
# scripts/ci_local.sh run or the daily run.
#
#   seed_inputs CLONE           the SHA-256 of lean-toolchain, lakefile.toml, lakefile.lean and
#                               lake-manifest.json ("-" for a missing one), one line
#   seed_stash CLONE PENDING MANIFEST
#                               move CLONE/.lake/build to PENDING (ci_local.sh, after a passed run under
#                               CI_LOCAL_SEED_OUT), first deleting every file MANIFEST (the build
#                               stage's output, run_steps.py's build_manifest.txt) does not list, and
#                               keep MANIFEST with it; 0 when moved; 1 without a manifest (no seed)
#   seed_promote PENDING SHA TREE IMAGE INPUTS RECORD
#                               PENDING -> $SEED_DIR/SHA: files.sha256 (every file's SHA-256, sorted
#                               by path), MANIFEST, read-only; `current` repointed (atomic rename);
#                               the previous seed deleted (gate_merge.sh, after its push)
#   seed_verify DIR             0 when every file under DIR/build matches DIR/files.sha256 (no file
#                               missing, none added, none changed)
#   seed_use CLONE IMAGE_ID     decide warm or cold for CLONE and, if warm, copy the seed into
#                               CLONE/.lake/build (writable) and remove stale artifacts; sets
#                               SEED_LINE, the record's "Build" line. Cold when CI_LOCAL_COLD=1, no
#                               seed, the image or the inputs differ from the seed's, or the seed
#                               fails seed_verify. Never fails the run: any problem means cold.
#   seed_stale CLONE            delete the artifacts under CLONE/.lake/build/{lib/lean,ir} of modules
#                               whose .lean source is not in CLONE (deleted since the seed); prints
#                               how many it deleted
#
# Lake checks every copied artifact against its trace (hashes of its source and its imports'
# traces) and rebuilds what differs, so a stale seed costs time, never a wrong pass (the argument
# signed off for scripts/ci_local/sync_build.sh, 2026-12-15). The container's paths are the same each
# run (/work). SEED_DIR: $CI_LOCAL_DIR/seed (self-tests set CI_LOCAL_DIR). Self-tests:
# scripts/test_ci_local.sh (the seed cases) and scripts/test_gate_merge.sh.
SEED_DIR=${SEED_DIR:-${CI_LOCAL_DIR:-$HOME/scratch/ci-local}/seed}

seed_inputs() {
  local f out=""
  for f in lean-toolchain lakefile.toml lakefile.lean lake-manifest.json; do
    if [ -f "$1/$f" ]; then out+="$f=$(sha256sum <"$1/$f" | cut -c1-64) "; else out+="$f=- "; fi
  done
  echo "${out% }"
}

seed_files() {  # DIR: "sha256  ./path" lines for every file under DIR/build, sorted by path
  (cd "$1/build" && find . -type f -print0 | sort -z | xargs -0 -r -n 200 -P 8 sha256sum | sort -k2)
}

seed_stash() {  # CLONE PENDING MANIFEST
  # Only the build step's output becomes a seed (2026-12-18): MANIFEST (run_steps.py's build_manifest.txt,
  # written after the build stage) lists it; every other file under .lake/build (built by a later step:
  # routecheck, m3timeguard) is deleted first. Without a manifest, no seed.
  [ -d "$1/.lake/build" ] && [ -s "${3:-}" ] || return 1
  local extra
  extra=$(mktemp "${TMPDIR:-$HOME/scratch}/seed_extra.XXXXXX") || return 1
  ( cd "$1/.lake/build" && find . -type f | sed 's#^\./##' | LC_ALL=C sort ) | LC_ALL=C comm -23 - <(LC_ALL=C sort "$3") >"$extra"
  if [ -s "$extra" ]; then
    ( cd "$1/.lake/build" && xargs -r -d '\n' -a "$extra" rm -f -- 2>/dev/null \
      || podman unshare xargs -r -d '\n' -a "$extra" rm -f -- )
  fi
  rm -f "$extra"
  mkdir -p "$(dirname "$2")" && rm -rf "$2" && mkdir -p "$2" || return 1
  podman unshare mv "$1/.lake/build" "$2/build" 2>/dev/null || mv "$1/.lake/build" "$2/build"
  cp "$3" "$2/build_manifest.txt"
}

seed_promote() {  # PENDING SHA TREE IMAGE INPUTS RECORD
  local p=$1 sha=$2 d="$SEED_DIR/$2" old
  [ -d "$p/build" ] || return 1
  mkdir -p "$SEED_DIR" || return 1
  podman unshare chown -R 0:0 "$p" 2>/dev/null  # container root = this user: normal ownership
  seed_files "$p" >"$p/files.sha256" || return 1
  {
    echo "commit $sha"
    echo "tree $3"
    echo "image $4"
    echo "inputs $5"
    echo "record $6"
    echo "files $(wc -l <"$p/files.sha256") $(sha256sum <"$p/files.sha256" | cut -c1-64)"
    echo "made $(date -u +%FT%TZ)"
  } >"$p/MANIFEST" || return 1
  chmod -R a-w "$p/build" || return 1
  rm -rf "$d.tmp" && mv "$p" "$d.tmp" && { [ ! -e "$d" ] || { chmod -R u+w "$d" && rm -rf "$d"; }; } \
    && mv "$d.tmp" "$d" || return 1
  old=$(readlink "$SEED_DIR/current" 2>/dev/null)
  ln -sfn "$sha" "$SEED_DIR/current.new" && mv -T "$SEED_DIR/current.new" "$SEED_DIR/current" || return 1
  if [ -n "$old" ] && [ "$old" != "$sha" ] && [ -d "$SEED_DIR/$old" ]; then
    chmod -R u+w "$SEED_DIR/$old" && rm -rf "${SEED_DIR:?}/$old"
  fi
  return 0
}

seed_verify() {
  [ -s "$1/files.sha256" ] && [ -d "$1/build" ] || return 1
  [ "$(seed_files "$1")" = "$(cat "$1/files.sha256")" ]
}

seed_stale() {  # CLONE
  local b="$1/.lake/build" n=0 f rel mod
  for f in $(cd "$b" 2>/dev/null && find lib/lean ir -type f 2>/dev/null); do
    rel=${f#lib/lean/}; rel=${rel#ir/}
    mod=${rel%%.*}                       # Risch/Foo.olean, Risch/Foo.c.hash -> Risch/Foo
    if [ ! -f "$1/$mod.lean" ]; then rm -f "$b/$f"; n=$((n + 1)); fi
  done
  echo "$n"
}

seed_use() {  # CLONE IMAGE_ID
  local clone=$1 img=$2 d sha why="" n stale
  SEED_LINE=""
  if [ "${CI_LOCAL_COLD:-0}" = 1 ]; then SEED_LINE="cold (CI_LOCAL_COLD=1)"; return 0; fi
  if [ ! -L "$SEED_DIR/current" ] || [ ! -d "$SEED_DIR/current/" ]; then SEED_LINE="cold (no seed)"; return 0; fi
  sha=$(readlink "$SEED_DIR/current"); d="$SEED_DIR/$sha"
  if [ ! -s "$d/build_manifest.txt" ]; then why="the seed has no build manifest (made before 2026-12-18's fix: it may hold later steps' files)"
  elif [ "$(sed -n 's/^image //p' "$d/MANIFEST")" != "$img" ]; then why="the image differs from the seed's"
  elif [ "$(sed -n 's/^inputs //p' "$d/MANIFEST")" != "$(seed_inputs "$clone")" ]; then
    why="lean-toolchain, a lakefile or lake-manifest.json differs from the seed's commit"
  elif ! seed_verify "$d"; then why="the seed failed its check (a file differs from files.sha256)"
  fi
  if [ -n "$why" ]; then SEED_LINE="cold ($why; seed ${sha:0:12})"; return 0; fi
  mkdir -p "$clone/.lake" || { SEED_LINE="cold (cannot create $clone/.lake)"; return 0; }
  if ! cp -a --reflink=auto "$d/build" "$clone/.lake/build" || ! chmod -R u+w "$clone/.lake/build"; then
    rm -rf "$clone/.lake/build"; SEED_LINE="cold (copying the seed failed)"; return 0
  fi
  stale=$(seed_stale "$clone")
  n=$(wc -l <"$d/files.sha256")
  SEED_LINE="warm from seed ${sha:0:12} ($(sed -n 's/^record //p' "$d/MANIFEST"); $n files verified; $stale stale artifact(s) removed)"
}
