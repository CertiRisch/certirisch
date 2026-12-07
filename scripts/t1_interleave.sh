#!/bin/bash
# ADR 0057 trigger T1 (test headroom), interleaved: for each watched file, time it solo under the
# gate lock in the `main` worktree, then at once in the branch worktree, file by file, so load
# drift over the run falls on both sides of each file's ratio. The lead's T1 decision (2026-11-25,
# ADR 0057's K0-3 build notes): at step 1, with all of `main` timed before all of the branch, the
# ratios followed the run order, and an order effect alone took G5NonVacK over its line.
#
# Usage: T1_FILES="Test/A.lean Test/B.lean ..." scripts/t1_interleave.sh MAINWT BRANCHWT OUT.tsv
# Output (TSV): file, main_secs, main_peak_kb, main_rc, branch_secs, branch_peak_kb, branch_rc;
# a last line `done`. Each run: `flock ~/scratch/ci-local/lock timeout 1800`, `/usr/bin/time -f
# "%e %M"`, scripts/capped.sh's systemd scope with MemoryMax 20G (Test/Kernel/) or 16G and no swap
# (a KILLED: line on stderr when the cap kills the run).
# Test-only overrides (scripts/test_t1_interleave.sh): T1_LEAN_CMD replaces `lake env lean`
# (run as `$T1_LEAN_CMD FILE` in the worktree, through the same flock, timeout and time);
# T1_LOCK replaces the lock file; T1_SCOPE=0 drops the systemd scope, and is refused unless
# T1_LEAN_CMD is set (the real `lake env lean` runs only under the memory cap; test_lean_caps.py).
set -u
if [ $# -ne 3 ]; then echo "usage: T1_FILES=... $0 MAINWT BRANCHWT OUT.tsv" >&2; exit 2; fi
MAINWT=$1; BRWT=$2; OUT=$3
ROOT_SH=$(cd "$(dirname "$0")" && pwd)  # scripts/: capped.sh (loud on an OOM kill; lead, 2026-12-07)
FILES="${T1_FILES:-}"
if [ -z "$FILES" ]; then echo "t1_interleave: set T1_FILES (the hand list and t1_watch.py's data list)" >&2; exit 2; fi
LOCK="${T1_LOCK:-$HOME/scratch/ci-local/lock}"
SCOPE="${T1_SCOPE:-1}"
if [ "$SCOPE" != 1 ] && [ -z "${T1_LEAN_CMD:-}" ]; then
  echo "t1_interleave: T1_SCOPE=0 (no memory cap) is for tests only: set T1_LEAN_CMD" >&2; exit 2
fi
mkdir -p "$(dirname "$OUT")"
printf 'file\tmain_secs\tmain_peak_kb\tmain_rc\tbranch_secs\tbranch_peak_kb\tbranch_rc\n' > "$OUT"
one() {  # worktree, file -> "secs<TAB>kb<TAB>rc"
  local wt=$1 f=$2 mem T rc secs kb
  case $f in Test/Kernel/*) mem=20480;; *) mem=16384;; esac
  T=$(mktemp -p "$(dirname "$OUT")")
  if [ "$SCOPE" = 1 ]; then
    (cd "$wt" && flock "$LOCK" timeout 1800 /usr/bin/time -f "%e %M" -o "$T" \
      "$ROOT_SH/capped.sh" "$mem" -- ${T1_LEAN_CMD:-lake env lean} "$f" 2>&1 >/dev/null | grep '^KILLED:' >&2
      exit "${PIPESTATUS[0]}")
  else
    (cd "$wt" && flock "$LOCK" timeout 1800 /usr/bin/time -f "%e %M" -o "$T" $T1_LEAN_CMD "$f" > /dev/null 2>&1)
  fi
  rc=$?
  read -r secs kb < <(tail -1 "$T") || true
  rm -f "$T"
  printf '%s\t%s\t%s\n' "${secs:-NA}" "${kb:-NA}" "$rc"
}
for f in $FILES; do
  m=$(one "$MAINWT" "$f"); b=$(one "$BRWT" "$f")
  printf '%s\t%s\t%s\n' "$f" "$m" "$b" >> "$OUT"
done
echo done >> "$OUT"
