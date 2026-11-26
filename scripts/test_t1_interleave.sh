#!/bin/bash
# Self-test of scripts/t1_interleave.sh (ADR 0057 T1, interleaved), with negative controls
# (CLAUDE.md rule 9). No Lean: a stub stands in for `lake env lean` (T1_LEAN_CMD), the lock is a
# file in the test directory (T1_LOCK), and the systemd scope is dropped (T1_SCOPE=0).
# Usage: scripts/test_t1_interleave.sh   (from anywhere)
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
S="$HERE/t1_interleave.sh"
T=$(mktemp -d -p "$HOME/scratch" test_t1_interleave-XXXXXXXX)
FAILS=0
check() { if [ "$2" = "$3" ]; then echo "ok   $1"; else echo "FAIL $1: got [$2] want [$3]"; FAILS=$((FAILS+1)); fi; }
mkdir -p "$T/main" "$T/branch"
cat > "$T/stub.sh" <<'STUB'
#!/bin/bash
# records "<worktree basename> <file>"; Test/Bad.lean fails with 3
echo "$(basename "$PWD") $1" >> "$STUBLOG"
sleep 0.05
case $1 in Test/Bad.lean) exit 3;; esac
exit 0
STUB
chmod +x "$T/stub.sh"
export STUBLOG="$T/order.log" T1_LEAN_CMD="$T/stub.sh" T1_LOCK="$T/lock" T1_SCOPE=0

T1_FILES="Test/A.lean Test/Bad.lean Test/Kernel/C.lean" "$S" "$T/main" "$T/branch" "$T/out.tsv"
check "exit 0" "$?" "0"
check "interleaved order (main then branch, file by file)" \
  "$(tr '\n' ';' < "$T/order.log")" \
  "main Test/A.lean;branch Test/A.lean;main Test/Bad.lean;branch Test/Bad.lean;main Test/Kernel/C.lean;branch Test/Kernel/C.lean;"
check "header" "$(head -1 "$T/out.tsv")" \
  "$(printf 'file\tmain_secs\tmain_peak_kb\tmain_rc\tbranch_secs\tbranch_peak_kb\tbranch_rc')"
check "one row per file, 7 columns each" \
  "$(sed -n '2,4p' "$T/out.tsv" | awk -F'\t' '{print NF}' | tr '\n' ' ')" "7 7 7 "
check "last line done" "$(tail -1 "$T/out.tsv")" "done"
check "rc != 0 recorded on both sides" "$(awk -F'\t' '$1=="Test/Bad.lean"{print $4, $7}' "$T/out.tsv")" "3 3"
check "rc 0 recorded" "$(awk -F'\t' '$1=="Test/A.lean"{print $4, $7}' "$T/out.tsv")" "0 0"
check "seconds numeric even when the run failed" \
  "$(awk -F'\t' 'NR>1 && NR<5 && ($2 !~ /^[0-9.]+$/ || $5 !~ /^[0-9.]+$/){print "bad: " $0}' "$T/out.tsv")" ""
check "peak KB numeric" \
  "$(awk -F'\t' 'NR>1 && NR<5 && ($3 !~ /^[0-9]+$/ || $6 !~ /^[0-9]+$/){print "bad: " $0}' "$T/out.tsv")" ""

# negative controls: no file list, wrong arguments
unset T1_FILES
"$S" "$T/main" "$T/branch" "$T/out2.tsv" 2>/dev/null
check "missing T1_FILES rejected (exit 2)" "$?" "2"
check "... and no output written" "$([ -e "$T/out2.tsv" ] && echo yes || echo no)" "no"
T1_FILES="Test/A.lean" "$S" "$T/main" "$T/branch" 2>/dev/null
check "wrong argument count rejected (exit 2)" "$?" "2"
# T1_SCOPE=0 (no memory cap) without T1_LEAN_CMD: refused, so `lake` never runs uncapped
( unset T1_LEAN_CMD; T1_FILES="Test/A.lean" "$S" "$T/main" "$T/branch" "$T/out4.tsv" 2>/dev/null )
check "T1_SCOPE=0 without T1_LEAN_CMD refused (exit 2)" "$?" "2"
check "... and no output written" "$([ -e "$T/out4.tsv" ] && echo yes || echo no)" "no"
# the lock is taken: a held lock delays the run (flock waits) until it is released
( flock "$T/lock" sleep 1 ) & held=$!
sleep 0.2
start=$(date +%s.%N)
T1_FILES="Test/A.lean" "$S" "$T/main" "$T/branch" "$T/out3.tsv"
el=$(awk -v a="$(date +%s.%N)" -v b="$start" 'BEGIN{print a - b}')
wait "$held"
check "a held gate lock delays the run" "$(awk -v e="$el" 'BEGIN{print (e > 0.5) ? 1 : 0}')" "1"

if [ "$FAILS" = 0 ]; then rm -rf "$T"; echo "test_t1_interleave: all cases ok"; exit 0
else echo "test_t1_interleave: $FAILS failures (kept $T)"; exit 1; fi
