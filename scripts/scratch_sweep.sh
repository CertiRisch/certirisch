#!/bin/bash
# Remove self-test temp dirs older than 3 days (lead, 2026-12-20, standing cleanup rule 2).
#
#   scripts/scratch_sweep.sh [--dry-run]
#
# Candidates: directories directly under $SCRATCH_DIR (default ~/scratch) named test_* or test-* (the
# self-tests' mktemp dirs, e.g. test_preflight.XXXXXX, test_gate_merge.XXXXXX), last modified more than
# $SWEEP_DAYS days ago (default 3). A failing self-test keeps its work dir for diagnosis; this bounds how
# long. Skipped: a directory with a process whose working directory is inside it, and a directory whose
# name is referenced (lead, 2026-12-21, at sign-off): `git grep -F NAME` over $SWEEP_REPO's tracked files
# (default this repository: scripts and docs), and the scripts and data files under $SCRATCH_DIR (*.sh,
# *.py, *.json, *.mjs, one directory down; .lake, .git and node_modules skipped), as
# scripts/scratch_report.py searches. Files a container created (rootless: other subuids) are removed
# through `podman unshare`. Each removal is logged to $SWEEP_LOG_DIR/sweep.log (default
# ~/scratch/cleanup-logs): time, name, age in days, and whether the run that created it failed ("yes": the
# self-test's EXIT trap kept it for failures and left a .selftest-failed marker; "unknown": no marker, e.g.
# the run was killed with SIGKILL). Prints one line per directory (removed, would remove, skipped) and a
# summary. Exit 0; 1 if any removal failed; 2 on a setup error (no root, bad SWEEP_DAYS, SWEEP_REPO not a
# git repository: nothing is removed when references cannot be searched).
# The lead's exception (CLAUDE.md rule 23): this sweep may delete only these directories; every other
# deletion needs the lead's approval.
# Run by scripts/ci_local/daily_full.sh after the daily record is pushed. Self-test: scripts/test_scratch_sweep.sh.
set -u
dry=no; [ "${1:-}" = --dry-run ] && dry=yes
root=${SCRATCH_DIR:-$HOME/scratch}; days=${SWEEP_DAYS:-3}
case $days in ''|*[!0-9]*) echo "scratch_sweep: SWEEP_DAYS must be a whole number, not '$days'" >&2; exit 2 ;; esac
[ -d "$root" ] || { echo "scratch_sweep: no directory $root" >&2; exit 2; }
repo=${SWEEP_REPO:-$(cd "$(dirname "$0")/.." && pwd)}
git -C "$repo" rev-parse --git-dir >/dev/null 2>&1 || { echo "scratch_sweep: $repo is not a git repository (references cannot be searched)" >&2; exit 2; }
logdir=${SWEEP_LOG_DIR:-$HOME/scratch/cleanup-logs}
# references to NAME (dir D excluded from the scratch search): prints up to 3 referencing files
refs() {
  local name=$1 d=$2 h
  h=$(git -C "$repo" grep -l -F -e "$name" 2>/dev/null | head -n 3)
  [ -n "$h" ] && { printf '%s\n' "$h" | sed "s|^|$repo/|"; return; }
  find "$root" -mindepth 1 -maxdepth 2 \( -path "$d" -o -name .lake -o -name .git -o -name node_modules \) -prune \
    -o -type f \( -name '*.sh' -o -name '*.py' -o -name '*.json' -o -name '*.mjs' \) -print0 2>/dev/null \
    | xargs -0 -r grep -l -F -e "$name" 2>/dev/null | head -n 3
}
cwds=$(for p in /proc/[0-9]*; do readlink "$p/cwd" 2>/dev/null; done)
n=0; s=0; f=0
while IFS= read -r -d '' d; do
  if printf '%s\n' "$cwds" | grep -qxF -e "$d" || printf '%s\n' "$cwds" | grep -qF -e "$d/"; then
    echo "skipped (in use): $d"; s=$((s + 1)); continue
  fi
  r=$(refs "$(basename "$d")" "$d")
  if [ -n "$r" ]; then echo "skipped (referenced by $(printf '%s' "$r" | tr '\n' ' ')): $d"; s=$((s + 1)); continue; fi
  if [ "$dry" = yes ]; then echo "would remove: $d"; n=$((n + 1)); continue; fi
  age=$(( ($(date +%s) - $(stat -c %Y "$d")) / 86400 ))
  [ -e "$d/.selftest-failed" ] && failed=yes || failed=unknown
  if rm -rf -- "$d" 2>/dev/null || podman unshare rm -rf -- "$d" 2>/dev/null; then
    echo "removed: $d"; n=$((n + 1))
    mkdir -p "$logdir" && printf '%s\tremoved\t%s\tage %sd\tfailed run: %s\n' "$(date -Is)" "$d" "$age" "$failed" >>"$logdir/sweep.log"
  else echo "FAILED to remove: $d"; f=$((f + 1)); fi
done < <(find "$root" -maxdepth 1 -mindepth 1 -type d \( -name 'test_*' -o -name 'test-*' \) -mtime +"$((days - 1))" -print0)
echo "scratch_sweep: $([ "$dry" = yes ] && echo 'would remove' || echo removed) $n, skipped $s, failed $f (test_*/test-* under $root older than $days days)"
[ "$f" -eq 0 ]
