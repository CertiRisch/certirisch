#!/usr/bin/env bash
# The daily re-run of the public copy (the lead, 2026-12-18; notes/pre-release-plan.md §3b). Run by cron; never pushes.
#
# Each day: prepare_public.sh and the full verify_public.sh (determinism, fast-forward, gitleaks, …) on the private
# main, into ~/scratch/publish-daily/<UTC date>, with the scripts as they are on origin/main (git archive; no
# worktree is checked out). One status line goes to ~/scratch/publish-daily/last:
#   UP-TO-DATE  the public main already equals the new public main: nothing to publish;
#   READY       verify passed and there are new commits: the publish command for the person is in the line;
#   FAIL        prepare or verify failed (the logs are in the work directory).
# The push itself stays manual: publish_public.sh, with its typed confirmation. Keeps the 7 newest work directories.
# Waits while a gate holds the lock (scripts/heavy_pause.sh), so it never competes with one.
set -uo pipefail
ROOT=${PUBLISH_DAILY_ROOT:-$HOME/scratch/publish-daily}
REPO=${PRIVATE_CHECKOUT:-$HOME/risch}
export FILTER_REPO=${FILTER_REPO:-$HOME/scratch/release/venv-fr/bin/git-filter-repo}
export GITLEAKS=${GITLEAKS:-$HOME/scratch/gl-install/gitleaks}
export PUBLIC_URL=${PUBLIC_URL:-git@github-certirisch:CertiRisch/certirisch.git}
DAY=$(date -u +%F)
W="$ROOT/$DAY"; S="$ROOT/scripts-$DAY"
mkdir -p "$ROOT"
status() { echo "$(date -u +%FT%TZ) $*" > "$ROOT/last"; echo "$*"; }

git -C "$REPO" fetch -q origin || { status "FAIL cannot fetch origin"; exit 1; }
rm -rf "$S" "$W"; mkdir -p "$S"
git -C "$REPO" archive origin/main notes/pre-release scripts/heavy_pause.sh | tar -x -C "$S"
bash "$S/scripts/heavy_pause.sh" 2>/dev/null || true
# the source is a fixed commit, origin/main's head now (prepare_public.sh takes it since the incremental rewrite, merged
# 9f0f7e42b; the previous release's map is the newest in notes/pre-release/maps)
C=$(git -C "$REPO" rev-parse --verify origin/main^{commit}) || { status "FAIL cannot resolve origin/main"; exit 1; }
if ! nice -n 19 timeout 5400 bash "$S/notes/pre-release/prepare_public.sh" "$W" "$C" > "$ROOT/prepare-$DAY.log" 2>&1; then
  status "FAIL prepare (log $ROOT/prepare-$DAY.log)"; exit 1; fi
NEW=$(git -C "$W/risch-public.git" rev-parse main)
OLD=$(git ls-remote "$PUBLIC_URL" refs/heads/main 2>/dev/null | awk '{print $1}')
if [ -n "$OLD" ] && [ "$OLD" = "$NEW" ]; then
  status "UP-TO-DATE public main $NEW"; rm -rf "$W" "$S"; exit 0; fi
if ! nice -n 19 timeout 7200 bash "$S/notes/pre-release/verify_public.sh" "$W" > "$W/verify.log" 2>&1; then
  status "FAIL verify (log $W/verify.log)"; exit 1; fi
N=$(git -C "$W/risch-public.git" rev-list --count ${OLD:+$OLD..}main 2>/dev/null || echo '?')
status "READY $N new commit(s), public main $NEW; to publish: cd <checkout of main> && bash notes/pre-release/publish_public.sh $W"
# keep the 7 newest work directories
ls -1d "$ROOT"/20??-??-?? 2>/dev/null | sort | head -n -7 | while read -r d; do rm -rf "$d" "$ROOT/scripts-$(basename "$d")"; done
