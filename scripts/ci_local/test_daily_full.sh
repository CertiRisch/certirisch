#!/bin/bash
# Self-test of scripts/ci_local/daily_full.sh (lead, 2026-11-20), hermetic: a scratch bare repository
# as origin, a clone holding the real daily_full.sh, docs_only.sh and mem_wait.sh and a stub
# scripts/ci_local.sh (it writes a record naming the four scopes and the lock flag it was given,
# with STUB_RESULT as the result). No Lean, no container, a few seconds. Run by test_ci_local.sh.
#
# Positive: a quiet machine: exit 0, one documentation-only commit on main adding the record, every
# scope `always`, the lock held, no network (CI_LOCAL_NETWORK=none; a caller's value is passed
# through), daily.last "passed"; busy then quiet: it waits, then runs; a held
# lock: it waits for it.
# Negative: never quiet: exit 3, nothing pushed; a FAILED run: exit 1 and the record pushed (the
# finding); no record written: exit 1, nothing pushed; main moved during the run: exit 1, nothing
# pushed; an argument: exit 2.
# Housekeeping (lead, 2026-12-20): with the scripts on main, the sweep removes an old test_* dir and keeps a
# new one, and one report is written a week (a second run writes none); without them, it is skipped.
set -u
SELFDIR=$(dirname "$(readlink -f "$0")")
cd "$(dirname "$(readlink -f "$0")")/../.."
SRC=$PWD
mkdir -p "$HOME/scratch"
T=$(mktemp -d "$HOME/scratch/test_daily_full.XXXXXX")
# standing cleanup rule 2 (lead, 2026-12-20): the work dir goes on every exit, an interrupt included,
# unless the run ends with failures (T_KEEP=1), which keep it for diagnosis (scripts/scratch_sweep.sh
# removes it after 3 days)
T_KEEP=0
t_cleanup() { if [ "${T_KEEP:-0}" = 1 ]; then echo "$(basename "$0") failed, $(date -Is)" >"$T/.selftest-failed" 2>/dev/null; else rm -rf "$T"; fi; }
trap t_cleanup EXIT
trap 'exit 143' TERM
trap 'exit 130' INT
trap 'exit 129' HUP
fails=0
G() { git -c user.name=t -c user.email=t@t "$@"; }
git init -q --bare -b main "$T/origin.git"
G clone -q "$T/origin.git" "$T/seed" 2>/dev/null
mkdir -p "$T/seed/scripts/ci_local" "$T/seed/notes/ci-runs"
cp "$SRC/scripts/ci_local/daily_full.sh" "$SRC/scripts/ci_local/docs_only.sh" "$SRC/scripts/ci_local/mem_wait.sh" \
  "$T/seed/scripts/ci_local/"
cat >"$T/seed/scripts/ci_local.sh" <<'EOF'
#!/bin/bash
# stub of scripts/ci_local.sh for test_daily_full.sh
sha=$1; rec="$CI_LOCAL_RECORD_DIR/$sha.md"; mkdir -p "$CI_LOCAL_RECORD_DIR"
r=${STUB_RESULT:-passed}
{ echo "# Local CI runs of $sha"; echo; echo "## Run 2026-01-01T00:00:00Z: $r"; echo
  echo "- scopes: $CI_LOCAL_ROUTECHECK $CI_LOCAL_MUTATE_SELFTEST $CI_LOCAL_LEAN $CI_LOCAL_STATEMENTS lock=${RISCH_GATE_LOCK_HELD:-}"
  echo "- network: ${CI_LOCAL_NETWORK-unset}"; } >>"$rec"
[ -n "${STUB_NO_RECORD:-}" ] && rm -f "$rec"
if [ -n "${STUB_MOVE_MAIN:-}" ]; then
  (cd "$STUB_MOVE_MAIN" && git pull -q origin main && git -c user.name=t -c user.email=t@t commit -q --allow-empty -m moved \
    && git push -q origin HEAD:main)
fi
[ "$r" = passed ]
EOF
chmod +x "$T/seed/scripts/ci_local.sh" "$T/seed/scripts/ci_local/"*.sh
echo "# seed" >"$T/seed/notes/ci-runs/README.md"
(cd "$T/seed" && G add -A && G commit -q -m seed && git push -q origin HEAD:main)
G clone -q "$T/origin.git" "$T/repo"
G clone -q "$T/origin.git" "$T/mover"
git -C "$T/repo" config user.name daily; git -C "$T/repo" config user.email daily@t
export CI_LOCAL_DIR="$T/ci" RISCH_MEM_WAIT_GB=0 DAILY_LOADAVG="$T/load" DAILY_POLL=1 DAILY_WAIT_MAX=0
# the timing window (lead, 2026-12-17): runs here never freeze the real capped-build slice
export RISCH_BUILD_SLICE="rischbuilddftest$$.slice" RISCH_TIMING_DIR="$T/timing.d"
echo "0.10 0.50 0.50 1/100 1" >"$T/load"
tip() { git -C "$T/origin.git" rev-parse main; }

# case NAME WANT_RC CHECK-COMMAND [ENV...]: run daily_full.sh; the exit code must be WANT_RC and CHECK
# (evaluated with $before, the origin's main before the run) must succeed
case_() {
  local name=$1 want=$2 check=$3 rc
  shift 3
  before=$(tip)
  env "$@" "$T/repo/scripts/ci_local/daily_full.sh" >"$T/$name.out" 2>&1
  rc=$?
  if [ "$rc" -ne "$want" ]; then echo "FAIL $name: exit $rc, wanted $want ($T/$name.out)"; fails=$((fails + 1))
  elif ! eval "$check"; then echo "FAIL $name: check failed: $check ($T/$name.out)"; fails=$((fails + 1))
  else echo "ok   $name (exit $rc)"; fi
}
pushed_record() {  # the origin's main moved by one commit adding exactly notes/ci-runs/<before>.md
  [ "$(git -C "$T/origin.git" rev-parse main^)" = "$before" ] &&
  [ "$(git -C "$T/origin.git" diff --name-only "$before" main)" = "notes/ci-runs/$before.md" ]
}
rec() { git -C "$T/origin.git" show "main:notes/ci-runs/$before.md"; }

case_ pass 0 'pushed_record && rec | grep -q "^- scopes: always always always always lock=1$" && rec | grep -q "^- network: none$" &&
  git -C "$T/origin.git" log -1 --format=%s main | grep -q "^CI record: daily full run on .*: passed (every scope always" &&
  grep -qE "^[0-9T:+-]+ PASS [0-9a-f]{12} record notes/ci-runs/$before\.md \(pushed; copy " "$T/ci/daily.last" &&
  [ "$(wc -l <"$T/ci/daily.last")" -eq 1 ]'
# no network by default (the lead, 2026-12-19); a caller's CI_LOCAL_NETWORK is passed through (control)
case_ network-override 0 'pushed_record && rec | grep -q "^- network: default$"' CI_LOCAL_NETWORK=default
case_ never-quiet 3 '[ "$(tip)" = "$before" ] && grep -qE "^[0-9T:+-]+ NOT-RUN never quiet" "$T/ci/daily.last"' \
  DAILY_LOAD_MAX=0.05
echo "9.00 9.00 9.00 1/100 1" >"$T/load"
( sleep 2; echo "0.10 0.50 0.50 1/100 1" >"$T/load" ) &
s0=$(date +%s)
case_ busy-then-quiet 0 'pushed_record && [ $(( $(date +%s) - s0 )) -ge 2 ]' DAILY_WAIT_MAX=60
wait
case_ failed-run 1 'pushed_record && rec | grep -q ": FAILED$" &&
  grep -qE "^[0-9T:+-]+ FAIL [0-9a-f]{12} FAILED; record notes/ci-runs/$before\.md \(pushed" "$T/ci/daily.last"' \
  STUB_RESULT=FAILED
case_ no-record 1 '[ "$(tip)" = "$before" ] && grep -qE "^[0-9T:+-]+ FAIL not pushed: " "$T/ci/daily.last"' STUB_NO_RECORD=1
case_ main-moved 1 '[ "$(git -C "$T/origin.git" log -1 --format=%s main)" = moved ] &&
  [ "$(git -C "$T/origin.git" rev-parse main^)" = "$before" ]' STUB_MOVE_MAIN="$T/mover"
mkdir -p "$T/ci"
( exec 8>"$T/ci/lock"; flock 8; sleep 3 ) &
sleep 0.5
s0=$(date +%s)
case_ lock-held 0 'pushed_record && [ $(( $(date +%s) - s0 )) -ge 2 ] && grep -q "another run holds" "$T/lock-held.out"'
wait
# daily.history keeps one line per run (the 8 cases above), daily.last only the latest
if [ "$(wc -l <"$T/ci/daily.history")" -eq 8 ] && [ "$(wc -l <"$T/ci/daily.last")" -eq 1 ] \
   && [ "$(tail -1 "$T/ci/daily.history")" = "$(cat "$T/ci/daily.last")" ]
then echo "ok   history (8 lines, the last one in daily.last)"
else echo "FAIL history: $(wc -l <"$T/ci/daily.history") lines"; fails=$((fails + 1)); fi

# housekeeping (lead, 2026-12-20, standing cleanup rules 2 and 4): with scratch_sweep.sh and scratch_report.py on
# main, a passed run sweeps an old test_* dir (a new one stays) and writes one report; a second run within six
# days writes no second report; the result is unchanged (exit 0, the record pushed)
(cd "$T/mover" && git pull -q origin main && mkdir -p scripts && cp "$SELFDIR/../scratch_sweep.sh" "$SELFDIR/../scratch_report.py" scripts/ \
  && G add scripts && G commit -q -m "housekeeping scripts" && git push -q origin HEAD:main)
mkdir -p "$T/scr/test_old.X" "$T/scr/test_new.Y" && touch -d '5 days ago' "$T/scr/test_old.X"
case_ housekeeping 0 'pushed_record && [ ! -e "$T/scr/test_old.X" ] && [ -d "$T/scr/test_new.Y" ] &&
  grep -q "scratch sweep: scratch_sweep: removed 1," "$T/housekeeping.out" && [ "$(ls "$T/reports" | grep -c "^report-")" -eq 1 ] &&
  [ "$(grep -c "removed	$T/scr/test_old.X	age " "$T/sweeplog/sweep.log")" -eq 1 ]' \
  SCRATCH_DIR="$T/scr" DAILY_REPORT_DIR="$T/reports" SWEEP_LOG_DIR="$T/sweeplog"
case_ housekeeping-weekly 0 'pushed_record && [ "$(ls "$T/reports" | grep -c "^report-")" -eq 1 ] &&
  ! grep -q "weekly scratch report" "$T/housekeeping-weekly.out"' SCRATCH_DIR="$T/scr" DAILY_REPORT_DIR="$T/reports" SWEEP_LOG_DIR="$T/sweeplog"
if "$T/repo/scripts/ci_local/daily_full.sh" extra >"$T/usage.out" 2>&1; then
  echo "FAIL usage: an argument accepted"; fails=$((fails + 1))
else
  rc=$?; if [ "$rc" -eq 2 ]; then echo "ok   usage (exit 2)"; else echo "FAIL usage: exit $rc"; fails=$((fails + 1)); fi
fi

if [ "$fails" -eq 0 ]; then
  echo "test_daily_full: all cases ok"
  git -C "$T/repo" worktree remove --force "$T/ci/daily" 2>/dev/null
  rm -rf "$T"
else
  T_KEEP=1; echo "test_daily_full: $fails case(s) failed; work files in $T"
  exit 1
fi
