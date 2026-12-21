#!/bin/bash
# Self-test of scripts/ci_local/busy_report.awk (the record's "Busy:" line) on fixed host.tsv inputs,
# independent of the live load (lead, 2026-11-20: test_ci_local.sh's live busy-detected case failed
# once on a host already near saturation). Run by test_ci_local.sh. No container, under a second.
#
# Positive: 1 busy sample in 10 (exactly 10%) is busy, "yes"; all samples busy, "yes", with the mean
# and max of the other cores, the max lean/lake processes and GB used, the min MemAvailable, and the
# container peak from the last row (also a row with no host sample).
# Negative: 1 busy sample in 11 (under 10%) is "no"; 1.9 other cores is not busy (the threshold is
# 2 cores); a quiet run is "no"; a header with no samples is "unknown (no samples)".
set -u
cd "$(dirname "$(readlink -f "$0")")/../.."
AWK=scripts/ci_local/busy_report.awk
T=$(mktemp -d "$HOME/scratch/test_busy_report.XXXXXX")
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
HDR=$'time_utc\thost_cores\tci_cores\tother_cores\tother_lean\tmem_avail_gb\tother_used_gb\tci_peak_gb'
# tsv NAME ROW...: a host.tsv with the header and the given rows ("-" in a row is a tab)
tsv() { local n=$1; shift; { echo "$HDR"; for r in "$@"; do echo "${r//-/$'\t'}"; done; } >"$T/$n.tsv"; }
# want NAME REGEX: busy_report's output on NAME.tsv (nproc 32) must match REGEX (grep -E)
want() {
  local got
  got=$(awk -F'\t' -v nproc=32 -f "$AWK" "$T/$1.tsv")
  if printf '%s\n' "$got" | grep -Eq "$2"; then echo "ok   $1"
  else echo "FAIL $1: got '$got', wanted /$2/"; fails=$((fails + 1)); fi
}
q=() ; for i in $(seq 10); do q+=("t-1.0-1.0-0.5-1-90-8-10.0"); done
tsv quiet "${q[@]}"
want quiet '^no: outside the container, mean 0\.5 / max 0\.5 busy cores of 32 \(>= 2 cores in 0 of 10 samples\)'
b10=("${q[@]:1}" "t-3.0-1.0-2.0-1-90-8-10.0")
tsv boundary-10pct "${b10[@]}"
want boundary-10pct '^yes: .*\(>= 2 cores in 1 of 10 samples\)'
b11=("${q[@]}" "t-3.0-1.0-2.0-1-90-8-10.0")
tsv under-10pct "${b11[@]}"
want under-10pct '^no: .*\(>= 2 cores in 1 of 11 samples\)'
n19=("${q[@]:1}" "t-2.9-1.0-1.9-1-90-8-10.0")
tsv below-threshold "${n19[@]}"
want below-threshold '^no: .*\(>= 2 cores in 0 of 10 samples\)'
tsv all-busy "t-20-4-16.0-3-80-20-12.5" "t-30-4-26.0-9-70-25-20.0" "t-------31.7"
want all-busy '^yes: outside the container, mean 21\.0 / max 26\.0 busy cores of 32 \(>= 2 cores in 2 of 2 samples\), up to 9 active lean/lake processes, up to 25 GB used; min MemAvailable 70 GB\. Container peak memory 31\.7 GB$'
# a ninth column (light_cores, lead 2026-12-08) is not read: host_monitor already left it out of
# column 4, so 4.5 light cores beside 0.5 other cores is "no"; the same 5.0 cores in column 4 is "yes"
l9=(); for i in $(seq 10); do l9+=("t-6.0-1.0-0.5-1-90-8-10.0-4.5"); done
tsv light-column "${l9[@]}"
want light-column '^no: outside the container, mean 0\.5 / max 0\.5 busy cores of 32 \(>= 2 cores in 0 of 10 samples\)'
o9=(); for i in $(seq 10); do o9+=("t-6.0-1.0-5.0-1-90-8-10.0-0.0"); done
tsv light-column-control "${o9[@]}"
want light-column-control '^yes: outside the container, mean 5\.0 '
tsv no-samples
want no-samples '^unknown \(no samples\)$'
# the record line's shape that test_ci_local.sh reads (other_mean)
got=$(awk -F'\t' -v nproc=32 -f "$AWK" "$T/all-busy.tsv")
m=$(printf -- '- Busy: %s\n' "$got" | sed -n 's/^- Busy: [a-z]*: outside the container, mean \([0-9.]*\) .*/\1/p')
if [ "$m" = "21.0" ]; then echo "ok   record-line-shape"; else echo "FAIL record-line-shape: '$m'"; fails=$((fails + 1)); fi

if [ "$fails" -eq 0 ]; then echo "test_busy_report: all cases ok"; rm -rf "$T"
else T_KEEP=1; echo "test_busy_report: $fails case(s) failed; work files in $T"; exit 1; fi
