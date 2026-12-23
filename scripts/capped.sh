#!/usr/bin/env bash
# Run a command under a memory cap in a systemd user scope, and say so loudly when the cap kills
# something (lead, 2026-12-07: an OOM kill at the cap must never look like empty output).
#
#   scripts/capped.sh MB -- CMD [ARGS...]
#
# The scope has MemoryMax=MB, no swap (unless CAPPED_SWAP_MB, below), and OOMPolicy=continue: the kernel's OOM killer kills the
# biggest process in the scope (the command's lean, or the command itself), and this script's own
# shell, which stays inside the scope, survives to read the scope's memory.events. If the scope
# recorded an OOM kill, or the command died of SIGKILL (exit 137), it prints to stderr
#
#   KILLED: memory cap MB MB reached (oom_kill N, exit RC): CMD
#
# and exits with the command's status (1 if the command itself exited 0 although a process of it
# was killed). Otherwise the command's status, unchanged. The command's oom_score_adj is raised to
# 1000, so the OOM killer picks it before this shell. Host only (systemd --user); inside the CI
# container the container's own cap applies (scripts/ci_local.sh). If CAPPED_SLICE is set (by
# `scripts/heavy_run.sh --light`), the scope is made in that slice instead of systemd's default
# app.slice, so a capped compile stays inside the light jobs' CPU quota. The scope is started with --collect
# (CollectMode=inactive-or-failed; lead, 2026-12-22), so systemd removes its unit when it ends, failed or not: a
# failed unit left behind fails test_capped's check in every gate. Self-test:
# scripts/test_capped.sh.
set -u
if [ "${1:-}" = --inner ]; then
  shift; mb=$1; shift
  ( echo 1000 > /proc/self/oom_score_adj 2>/dev/null; exec "$@" )
  rc=$?
  cg=$(sed -n 's/^0:://p' /proc/self/cgroup)
  n=$(awk '$1 == "oom_kill" {print $2}' "/sys/fs/cgroup$cg/memory.events" 2>/dev/null)
  n=${n:-0}
  if [ "$n" -gt 0 ] || [ "$rc" -eq 137 ]; then
    echo "KILLED: memory cap $mb MB reached (oom_kill $n, exit $rc): $*" >&2
    [ "$rc" -eq 0 ] && rc=1
  fi
  exit "$rc"
fi
mb=${1:-}
case $mb in ''|*[!0-9]*) echo "usage: capped.sh MB -- CMD [ARGS...]" >&2; exit 2;; esac
shift
[ "${1:-}" = -- ] && shift
[ $# -gt 0 ] || { echo "usage: capped.sh MB -- CMD [ARGS...]" >&2; exit 2; }
slice=()
[ -n "${CAPPED_SLICE:-}" ] && slice=(--slice="$CAPPED_SLICE")
# CAPPED_SWAP_MB (default 0): the scope's swap allowance. Only scripts/build_run.sh sets it (the
# capped-build slice, whose frozen builds may be paged out; lead, 2026-12-17); every other capped
# job has none, so it fails at its cap instead of crawling in swap.
swap=${CAPPED_SWAP_MB:-0}
case $swap in ''|*[!0-9]*) echo "capped.sh: CAPPED_SWAP_MB must be a number of MB" >&2; exit 2;; esac
exec systemd-run --user --scope -q --collect "${slice[@]}" -p "MemoryMax=${mb}M" -p "MemorySwapMax=${swap}M" -p OOMPolicy=continue \
  "$(readlink -f "$0")" --inner "$mb" "$@"
