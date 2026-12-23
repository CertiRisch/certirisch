#!/bin/bash
# Self-test of scripts/ci_local/seed_copy.sh (lead, 2026-12-21), with negative controls (rule 9).
# Builds a throwaway repository, a git worktree of it and a fake read-only seed under ~/scratch (no Lean
# involved), and checks:
#   positive: the copy lands in TARGET/.lake/build, every file there is writable, the seed's modes and
#             contents are unchanged, and `git worktree remove` (no --force) then succeeds;
#             onto an existing, read-only .lake/build (a hand `cp -a` from a seed) it updates the build in
#             place: no .lake/build/build, the copied file replaced, a target-only file kept;
#   negative: a toolchain mismatch and a manifest mismatch (exit 3), a live reader in the target (a
#             `lean` process, exit 4), a non-checkout target and a seed without MANIFEST (exit 2), a
#             writable seed (exit 6), each with nothing copied;
#   control:  the script with its permission step removed (a mutant copy) leaves read-only files, and
#             this test's checks then fail: the writable check reports them and `git worktree remove`
#             fails. So the positive case's checks are not vacuous.
# Fake processes are `bash -c 'sleep 120; :' TEST_SEED_COPY_FAKE` started under another name
# (`exec -a`), with their working directory under this test's temp dir, killed by their PID.
set -u
cd "$(dirname "$(readlink -f "$0")")/.."
S=$PWD/scripts/ci_local/seed_copy.sh
work=$(mktemp -d "$HOME/scratch/test_seed_copy-XXXXXX")
fails=0
pids=()
cleanup() {
  for p in "${pids[@]}"; do kill "$p" 2>/dev/null; done
  chmod -R u+w "$work" 2>/dev/null   # the fake seeds are read-only; this temp dir is ours
  git -C "$work/repo" worktree prune 2>/dev/null
  rm -rf "$work"
}
trap cleanup EXIT

repo=$work/repo
git init -q "$repo"
( cd "$repo" && echo "leanprover/lean4:v4.35.0" > lean-toolchain && echo '{"packages":[]}' > lake-manifest.json \
  && echo "/.lake" > .gitignore && git add lean-toolchain lake-manifest.json .gitignore \
  && git -c user.name=t -c user.email=t@t commit -q -m base )

mkseed() {  # mkseed DIR [toolchain-text]: a read-only fake seed, as seed.sh leaves one
  local d=$1 tc=${2:-"leanprover/lean4:v4.35.0"}
  mkdir -p "$d/build/lib/lean/Risch" "$d/build/bin"
  echo seed-olean > "$d/build/lib/lean/Risch/A.olean"
  echo seed-bin > "$d/build/bin/certirisch"
  local h1 h2
  h1=$(printf '%s\n' "$tc" | sha256sum | cut -d' ' -f1)
  h2=$(sha256sum "$repo/lake-manifest.json" | cut -d' ' -f1)
  printf 'commit 0000000000000000000000000000000000000000\ninputs lean-toolchain=%s lakefile.toml=- lakefile.lean=- lake-manifest.json=%s\n' \
    "$h1" "$h2" > "$d/MANIFEST"
  chmod -R a-w "$d"
}
seedstate() { ( cd "$1" && find . -printf '%m %p\n' | sort && find . -type f -exec sha256sum {} + | sort ); }
newwt() {  # newwt NAME: a fresh worktree of $repo; sets $wt
  wt=$work/$1
  git -C "$repo" worktree add -q --detach "$wt" HEAD
}
expect() {  # expect NAME CODE [args...]
  local name=$1 code=$2; shift 2
  local out rc
  out=$("$S" "$@" 2>&1); rc=$?
  if [ "$rc" -ne "$code" ]; then
    echo "FAIL $name: exit $rc, expected $code: $out"; fails=$((fails+1)); return 1
  fi
  echo "ok   $name (exit $rc)"
  last_out=$out
}
writable() { [ -z "$(find "$1/.lake/build" ! -perm -u+w -print -quit 2>/dev/null)" ]; }
removes() { git -C "$repo" worktree remove "$1" > "$work/remove.out" 2>&1; }
spawn() {  # spawn DIR NAME: a process named NAME with working directory DIR; records its PID in $last
  ( cd "$1" && exec -a "$2" bash -c 'sleep 120; :' TEST_SEED_COPY_FAKE ) &
  last=$!; pids+=("$last")
  sleep 0.3
}

seed=$work/seed
mkseed "$seed"
before=$(seedstate "$seed")

# --- positive: a fresh worktree
newwt wt1
if expect fresh 0 --seed "$seed" "$wt"; then
  [ "$(cat "$wt/.lake/build/lib/lean/Risch/A.olean")" = seed-olean ] || { echo "FAIL fresh: not copied"; fails=$((fails+1)); }
  writable "$wt" || { echo "FAIL fresh: read-only files remain"; fails=$((fails+1)); }
  [ "$(seedstate "$seed")" = "$before" ] || { echo "FAIL fresh: the seed changed (modes or contents)"; fails=$((fails+1)); }
  if removes "$wt"; then echo "ok   fresh-worktree-remove"
  else echo "FAIL fresh-worktree-remove: $(cat "$work/remove.out")"; fails=$((fails+1)); fi
fi

# --- positive: onto an existing read-only build (the old hand copy), updated in place, no nesting
newwt wt2
mkdir -p "$wt/.lake"
cp -a "$seed/build" "$wt/.lake/build"                      # the hand copy: read-only, like the seed
chmod u+w "$wt/.lake/build/lib/lean/Risch" "$wt/.lake/build/lib/lean/Risch/A.olean"; echo old > "$wt/.lake/build/lib/lean/Risch/A.olean"
echo tgt-only > "$wt/.lake/build/lib/lean/Risch/B.olean"; chmod -R a-w "$wt/.lake/build"
if expect existing 0 --seed "$seed" "$wt"; then
  [ ! -e "$wt/.lake/build/build" ] || { echo "FAIL existing: nested .lake/build/build"; fails=$((fails+1)); }
  [ "$(cat "$wt/.lake/build/lib/lean/Risch/A.olean")" = seed-olean ] || { echo "FAIL existing: A not replaced"; fails=$((fails+1)); }
  [ "$(cat "$wt/.lake/build/lib/lean/Risch/B.olean")" = tgt-only ] || { echo "FAIL existing: target-only file lost"; fails=$((fails+1)); }
  writable "$wt" || { echo "FAIL existing: read-only files remain"; fails=$((fails+1)); }
  if removes "$wt"; then echo "ok   existing-worktree-remove"
  else echo "FAIL existing-worktree-remove: $(cat "$work/remove.out")"; fails=$((fails+1)); fi
fi

# --- negative: refusals, nothing copied
newwt wt3
untouched() { [ ! -e "$wt/.lake/build/lib/lean/Risch/A.olean" ] || { echo "FAIL $1: copied anyway"; fails=$((fails+1)); }; }
echo "leanprover/lean4:v4.36.0" > "$wt/lean-toolchain"
expect toolchain-mismatch 3 --seed "$seed" "$wt" && untouched toolchain-mismatch
git -C "$wt" checkout -q -- lean-toolchain
echo '{"packages":[1]}' > "$wt/lake-manifest.json"
expect manifest-mismatch 3 --seed "$seed" "$wt" && untouched manifest-mismatch
git -C "$wt" checkout -q -- lake-manifest.json
spawn "$wt" lean; r=$last
expect reader-in-target 4 --seed "$seed" "$wt" && untouched reader-in-target
kill "$r" 2>/dev/null; wait "$r" 2>/dev/null
mkdir -p "$work/plain"
expect not-a-checkout 2 --seed "$seed" "$work/plain"
mkdir -p "$work/nomanifest/build"
expect seed-without-manifest 2 --seed "$work/nomanifest" "$wt" && untouched seed-without-manifest
mkseed "$work/wseed"; chmod u+w "$work/wseed/build/lib"
expect writable-seed 6 --seed "$work/wseed" "$wt" && untouched writable-seed
# honest control for the refusals: the same worktree, restored, is accepted
expect refusals-control 0 --seed "$seed" "$wt"
removes "$wt" || { echo "FAIL refusals-control remove: $(cat "$work/remove.out")"; fails=$((fails+1)); }

# --- control: without the permission step, this test's checks fail
M=$work/seed_copy_noperm.sh
grep -v '^chmod -R u+w "\$tgt/.lake/build" ||' "$S" > "$M"; chmod +x "$M"
if [ "$(grep -c '^chmod -R u+w' "$S")" -ne 2 ] || [ "$(grep -c '^chmod' "$M")" -ne 0 ]; then echo "FAIL noperm-control: the mutant still has a chmod"; fails=$((fails+1))
else
  newwt wt4
  out=$("$M" --seed "$seed" "$wt" 2>&1); rc=$?
  if [ "$(cat "$wt/.lake/build/lib/lean/Risch/A.olean" 2>/dev/null)" != seed-olean ]; then
    echo "FAIL noperm-control: the mutant did not copy (the control would be vacuous): $out"; fails=$((fails+1))
  elif writable "$wt"; then echo "FAIL noperm-control: the copy is writable without the permission step (rc $rc)"; fails=$((fails+1))
  elif removes "$wt"; then echo "FAIL noperm-control: git worktree remove succeeded on a read-only copy"; fails=$((fails+1))
  else echo "ok   noperm-control (read-only copy; script exit $rc; git worktree remove refused)"; fi
  chmod -R u+w "$wt/.lake" 2>/dev/null; removes "$wt" || true
fi

if [ "$fails" -eq 0 ]; then echo "test_seed_copy: all cases ok"; exit 0; fi
echo "test_seed_copy: $fails case(s) failed"; exit 1
