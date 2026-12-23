#!/bin/bash
# Self-test of scripts/ci_local/sync_build.sh (lead, 2026-12-15), with negative controls (rule 9).
# Builds two throwaway checkouts under ~/scratch (no Lean involved) and checks:
#   positive: a clean copy succeeds, copies the build, keeps a target-only file, and prints the
#             source commit; a runner process in the SOURCE does not block (only lean/lake do);
#   negative: a toolchain mismatch, a manifest mismatch, a live reader in the target (a `lean`
#             and a `run_` process), a live writer in the source (a `lean` and a `lake` process),
#             the same directory twice, and a source without .lake/build are refused, each with
#             its exit code and nothing copied.
# Fake processes are `bash -c 'sleep 120; :' TEST_SYNC_BUILD_FAKE` (the marker: `ps` shows e.g.
# `lean -c sleep 120; : TEST_SYNC_BUILD_FAKE`, cwd under ~/scratch/test_sync_build-*) started under another name (`exec -a`; uutils' multicall
# `sleep` refuses a renamed argv0), killed by their PID.
set -u
cd "$(dirname "$(readlink -f "$0")")/.."
S=$PWD/scripts/ci_local/sync_build.sh
work=$(mktemp -d "$HOME/scratch/test_sync_build-XXXXXX")
fails=0
pids=()
cleanup() { for p in "${pids[@]}"; do kill "$p" 2>/dev/null; done; chmod -R u+w "$work" 2>/dev/null; rm -rf "$work"; }
trap cleanup EXIT

mk() {  # mk DIR: a git checkout with toolchain, manifest and a build
  mkdir -p "$1/.lake/build/lib"
  ( cd "$1" && git init -q && echo "leanprover/lean4:v4.35.0" > lean-toolchain && echo '{"packages":[]}' > lake-manifest.json \
    && git add lean-toolchain lake-manifest.json && git -c user.name=t -c user.email=t@t commit -q -m "base $1" )
}
reset() {
  chmod -R u+w "$work" 2>/dev/null   # the read-only cases leave read-only trees (ours)
  rm -rf "$work/src" "$work/tgt"
  mk "$work/src"; mk "$work/tgt"
  echo src-olean > "$work/src/.lake/build/lib/A.olean"
  echo old-olean > "$work/tgt/.lake/build/lib/A.olean"
  echo tgt-only > "$work/tgt/.lake/build/lib/B.olean"
}
spawn() {  # spawn DIR NAME: a process named NAME with working directory DIR; records its PID in $last
  # marked for other sessions' process checks (lead, 2026-12-20): its arguments end in TEST_SYNC_BUILD_FAKE
  # and its working directory is under this test's temp dir ($work, ~/scratch/test_sync_build-*)
  ( cd "$1" && exec -a "$2" bash -c 'sleep 120; :' TEST_SYNC_BUILD_FAKE ) &
  last=$!; pids+=("$last")
  sleep 0.3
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
copied() { [ "$(cat "$work/tgt/.lake/build/lib/A.olean")" = src-olean ]; }
untouched() { [ "$(cat "$work/tgt/.lake/build/lib/A.olean")" = old-olean ]; }
no_copy() { untouched || { echo "FAIL $1: the target was changed"; fails=$((fails+1)); }; }

# the marker is visible to other sessions' process checks (ps args and cwd)
reset; spawn "$work/src" lean; r=$last
a=$(ps -o args= -p "$r"); c=$(readlink "/proc/$r/cwd")
if [[ "$a" == "lean "*TEST_SYNC_BUILD_FAKE* && "$c" == "$work"/* ]]; then echo "ok   fake process marked ($a)"
else echo "FAIL fake process marker: args '$a', cwd '$c'"; fails=$((fails+1)); fi
kill "$r" 2>/dev/null

# positive: clean copy
reset
expect "clean copy" 0 --from "$work/src" "$work/tgt" && {
  copied || { echo "FAIL clean copy: A.olean not copied"; fails=$((fails+1)); }
  [ -f "$work/tgt/.lake/build/lib/B.olean" ] || { echo "FAIL clean copy: target-only file removed"; fails=$((fails+1)); }
  c=$(git -C "$work/src" rev-parse HEAD)
  [[ "$last_out" == *"$c"* ]] || { echo "FAIL clean copy: source commit not printed"; fails=$((fails+1)); }
}

# positive: a runner in the source does not block
reset; spawn "$work/src" run_corpus.py; r=$last
expect "runner in the source allowed" 0 --from "$work/src" "$work/tgt" && { copied || { echo "FAIL runner-in-source: not copied"; fails=$((fails+1)); }; }
kill "$r" 2>/dev/null

# positive: write permission restored on the target only (lead, 2026-12-21)
writable_tgt() { [ -z "$(find "$work/tgt/.lake/build" ! -perm -u+w -print -quit)" ]; }
reset; chmod -R a-w "$work/src/.lake/build"   # a source copied from a seed: read-only
expect "read-only source" 0 --from "$work/src" "$work/tgt" && {
  copied || { echo "FAIL read-only source: not copied"; fails=$((fails+1)); }
  writable_tgt || { echo "FAIL read-only source: the target copy is not writable"; fails=$((fails+1)); }
  [ -z "$(find "$work/src/.lake/build" -perm -u+w -print -quit)" ] || { echo "FAIL read-only source: the source was made writable"; fails=$((fails+1)); }
}
reset; chmod -R a-w "$work/tgt/.lake/build"   # an earlier hand copy from a seed: read-only target
expect "read-only target" 0 --from "$work/src" "$work/tgt" && {
  copied || { echo "FAIL read-only target: not copied"; fails=$((fails+1)); }
  writable_tgt || { echo "FAIL read-only target: still read-only"; fails=$((fails+1)); }
}
# control: without the permission step the read-only-source check fails
M=$work/sync_build_noperm.sh
grep -v '^chmod -R u+w "\$tgt/.lake/build" ||' "$S" > "$M"; chmod +x "$M"
reset; chmod -R a-w "$work/src/.lake/build"
if [ "$(grep -c '^chmod -R u+w' "$S")" -ne 2 ] || [ "$(grep -c '^chmod' "$M")" -ne 0 ]; then
  echo "FAIL noperm control: mutant not made"; fails=$((fails+1))
elif ! "$M" --from "$work/src" "$work/tgt" > /dev/null 2>&1 || ! copied; then
  echo "FAIL noperm control: the mutant did not copy (the control would be vacuous)"; fails=$((fails+1))
elif writable_tgt; then
  echo "FAIL noperm control: the copy is writable without the permission step"; fails=$((fails+1))
else echo "ok   noperm control (the mutant copies, and the copy stays read-only without the permission step)"; fi

# negative: mismatches
reset; echo "leanprover/lean4:v4.36.0" > "$work/tgt/lean-toolchain"
expect "toolchain mismatch" 3 --from "$work/src" "$work/tgt"; no_copy "toolchain mismatch"
reset; echo '{"packages":[1]}' > "$work/src/lake-manifest.json"
expect "manifest mismatch" 3 --from "$work/src" "$work/tgt"; no_copy "manifest mismatch"

# negative: live readers in the target (rule 21)
for name in lean run_tests.py; do
  reset; spawn "$work/tgt/.lake" "$name"; r=$last
  expect "reader '$name' in the target" 4 --from "$work/src" "$work/tgt"; no_copy "reader $name"
  kill "$r" 2>/dev/null
done

# negative: live writers in the source
for name in lean lake; do
  reset; spawn "$work/src" "$name"; r=$last
  expect "writer '$name' in the source" 5 --from "$work/src" "$work/tgt"; no_copy "writer $name"
  kill "$r" 2>/dev/null
done

# negative: usage errors
reset
expect "same directory" 2 --from "$work/src" "$work/src"
rm -rf "$work/src/.lake"
expect "source without .lake/build" 2 --from "$work/src" "$work/tgt"; no_copy "no source build"
expect "not a checkout" 2 --from "$work" "$work/tgt"

if [ "$fails" -gt 0 ]; then echo "test_sync_build: $fails FAILED"; exit 1; fi
echo "test_sync_build: all cases ok"
