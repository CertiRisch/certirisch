# Sourced (bash): the gate's timing window and the capped-build slice (lead, 2026-12-17, signed off
# subject to measurement: the interim concurrency rule).
#
# Capped builds (scripts/build_run.sh) run in TW_SLICE (rischbuild.slice: 8 CPUs, 24 GB, idle CPU
# weight, for all sessions together). Each gate freezes that slice from the end of its build (S2's
# start: run_steps.py touches /out/timing_window) to the end of its container: the timing window.
# A gate that is in its window holds a marker file TW_DIR/<run id> with "PID DEADLINE START" (PID:
# its ci_local.sh; DEADLINE: epoch seconds after which the marker is stale whatever the PID).
#
#   tw_live          print the live markers' names; delete stale ones (dead PID, past deadline,
#                    malformed), saying so on stderr
#   tw_state         the slice's FreezerState (running, freezing, frozen, thawing; "running" when the
#                    slice does not exist)
#   tw_active        0 when the slice is active (it has a running or frozen scope)
#   tw_enter ID PID DEADLINE   write the marker, then freeze the slice if it is active
#   tw_hold          re-freeze the slice if it is active and not frozen (a build that started in
#                    the instant before the marker; ci_local.sh calls this every 2 s in the window)
#   tw_leave ID      delete the marker; thaw the slice when no live marker remains
#   tw_cleanup       thaw the slice when no live marker remains but it is frozen (a gate killed by
#                    SIGKILL, whose EXIT trap never ran); prints what it did on stderr
#
# Freezing needs no root (cgroup v2 cgroup.freeze via the user manager); a frozen process keeps its
# memory, and stays killable. Overrides (self-tests only, so a test never freezes the real slice):
# RISCH_BUILD_SLICE, RISCH_TIMING_DIR. Self-test: scripts/test_build_run.sh.
TW_SLICE=${RISCH_BUILD_SLICE:-rischbuild.slice}
TW_DIR=${RISCH_TIMING_DIR:-$HOME/scratch/ci-local/timing.d}

tw_live() {
  local f pid dl now
  now=$(date +%s)
  for f in "$TW_DIR"/*; do
    [ -f "$f" ] || continue
    pid=; dl=
    read -r pid dl _ <"$f" 2>/dev/null
    if [[ $pid =~ ^[0-9]+$ ]] && [[ $dl =~ ^[0-9]+$ ]] && kill -0 "$pid" 2>/dev/null && [ "$now" -lt "$dl" ]; then
      basename "$f"
    else
      rm -f "$f"
      echo "timing_window: removed stale marker $(basename "$f") (pid ${pid:-?}, deadline ${dl:-?})" >&2
    fi
  done
}

tw_state() {
  local s
  s=$(systemctl --user show "$TW_SLICE" -p FreezerState --value 2>/dev/null)
  echo "${s:-running}"
}

tw_active() {
  [ "$(systemctl --user show "$TW_SLICE" -p ActiveState --value 2>/dev/null)" = active ]
}

tw_enter() {  # ID PID DEADLINE
  mkdir -p "$TW_DIR" || return 1
  printf '%s %s %s\n' "$2" "$3" "$(date +%s)" >"$TW_DIR/.$1.tmp" && mv -f "$TW_DIR/.$1.tmp" "$TW_DIR/$1" || return 1
  tw_hold
}

tw_hold() {
  if tw_active && [ "$(tw_state)" != frozen ]; then
    systemctl --user freeze "$TW_SLICE"
  fi
}

tw_leave() {  # ID
  rm -f "$TW_DIR/$1"
  if [ -z "$(tw_live)" ] && [ "$(tw_state)" != running ]; then
    systemctl --user thaw "$TW_SLICE"
  fi
}

tw_cleanup() {
  if [ -z "$(tw_live)" ] && [ "$(tw_state)" != running ]; then
    echo "timing_window: $TW_SLICE was $(tw_state) with no live gate marker: thawing" >&2
    systemctl --user thaw "$TW_SLICE"
  fi
}
