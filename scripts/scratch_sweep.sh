#!/bin/bash
# Remove self-test temp dirs older than 3 days (lead, 2026-12-20, standing cleanup rule 2).
#
#   scripts/scratch_sweep.sh [--dry-run]
#
# Candidates: directories directly under $SCRATCH_DIR (default ~/scratch) named test_* or test-* (the
# self-tests' mktemp dirs, e.g. test_preflight.XXXXXX, test_gate_merge.XXXXXX), last modified more than
# $SWEEP_DAYS days ago (default 3). A failing self-test keeps its work dir for diagnosis; this bounds how
# long. Skipped: a directory with a process whose working directory is inside it. Files a container
# created (rootless: other subuids) are removed through `podman unshare`. Prints one line per directory
# (removed, would remove, skipped) and a summary. Exit 0; 1 if any removal failed.
# Run by scripts/ci_local/daily_full.sh after the daily record is pushed. Self-test: scripts/test_scratch_sweep.sh.
set -u
dry=no; [ "${1:-}" = --dry-run ] && dry=yes
root=${SCRATCH_DIR:-$HOME/scratch}; days=${SWEEP_DAYS:-3}
case $days in ''|*[!0-9]*) echo "scratch_sweep: SWEEP_DAYS must be a whole number, not '$days'" >&2; exit 2 ;; esac
[ -d "$root" ] || { echo "scratch_sweep: no directory $root" >&2; exit 2; }
cwds=$(for p in /proc/[0-9]*; do readlink "$p/cwd" 2>/dev/null; done)
n=0; s=0; f=0
while IFS= read -r -d '' d; do
  if printf '%s\n' "$cwds" | grep -qxF -e "$d" || printf '%s\n' "$cwds" | grep -qF -e "$d/"; then
    echo "skipped (in use): $d"; s=$((s + 1)); continue
  fi
  if [ "$dry" = yes ]; then echo "would remove: $d"; n=$((n + 1)); continue; fi
  if rm -rf -- "$d" 2>/dev/null || podman unshare rm -rf -- "$d" 2>/dev/null; then
    echo "removed: $d"; n=$((n + 1))
  else echo "FAILED to remove: $d"; f=$((f + 1)); fi
done < <(find "$root" -maxdepth 1 -mindepth 1 -type d \( -name 'test_*' -o -name 'test-*' \) -mtime +"$((days - 1))" -print0)
echo "scratch_sweep: $([ "$dry" = yes ] && echo 'would remove' || echo removed) $n, skipped $s, failed $f (test_*/test-* under $root older than $days days)"
[ "$f" -eq 0 ]
