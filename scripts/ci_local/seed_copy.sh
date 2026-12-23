#!/bin/bash
# Copy a gate seed's build into a worktree, with write permission restored on the copy only (lead,
# 2026-12-21; CLAUDE.md rule 13). The step after scripts/new_worktree.sh when the worktree's base is at
# or near a gated main commit: Lake then recompiles only what differs.
#
#   scripts/ci_local/seed_copy.sh [--seed SEED] TARGET
#
# SEED defaults to ~/scratch/ci-local/seed/current (scripts/ci_local/seed.sh makes it, read-only:
# chmod -R a-w). TARGET is a git checkout. The copy goes INTO TARGET/.lake/build (the contents of
# SEED/build, never the directory itself), so an existing TARGET/.lake/build is updated, not nested
# (2026-12-22: `cp -a SEED/build TARGET/.lake/build` onto an existing build made .lake/build/build and
# left no usable build). Every copied file overwrites its target copy; target-only files are kept.
# Then `chmod -R u+w` on TARGET/.lake/build only. Why: a hand `cp -a` keeps the seed's read-only
# modes, and `git worktree remove` then fails halfway (wt-adr75, 2026-12-21).
#
# Refuses (copies nothing) when
#   - TARGET is not a git checkout, or SEED has no MANIFEST or no build/          (exit 2)
#   - TARGET's lean-toolchain or lake-manifest.json differs from the seed's
#     (the sha256 sums on the MANIFEST's `inputs` line)                         (exit 3)
#   - a process of this user is reading TARGET: a lean, lake, runner or probe
#     process whose working directory is inside TARGET (project rule 21)        (exit 4)
#   - the seed's build is writable (seed.sh makes it read-only: something changed it) (exit 6)
# Fails (exit 1) if the copy fails, if any file under TARGET/.lake/build is still not writable by its
# owner afterwards, or if the seed's build became writable during the run (it is never chmod-ed here).
# Then run `lake build` in TARGET as usual (capped, rule 18). Self-test: scripts/test_seed_copy.sh.
set -u

seed=$HOME/scratch/ci-local/seed/current
if [ "${1:-}" = "--seed" ]; then
  [ $# -ge 2 ] || { echo "usage: $0 [--seed SEED] TARGET" >&2; exit 2; }
  seed=$2; shift 2
fi
[ $# -eq 1 ] || { echo "usage: $0 [--seed SEED] TARGET" >&2; exit 2; }

seed=$(readlink -f "$seed") || { echo "seed_copy: no such seed: $seed" >&2; exit 2; }
tgt=$(readlink -f "$1") || { echo "seed_copy: no such target: $1" >&2; exit 2; }
git -C "$tgt" rev-parse --git-dir > /dev/null 2>&1 || { echo "seed_copy: not a git checkout: $tgt" >&2; exit 2; }
[ -f "$seed/MANIFEST" ] || { echo "seed_copy: the seed has no MANIFEST: $seed" >&2; exit 2; }
[ -d "$seed/build" ] || { echo "seed_copy: the seed has no build/: $seed" >&2; exit 2; }

# 1. the same toolchain and dependency pins as the seed's commit
inputs=$(grep '^inputs ' "$seed/MANIFEST")
for f in lean-toolchain lake-manifest.json; do
  want=$(tr ' ' '\n' <<<"$inputs" | grep "^$f=" | cut -d= -f2)
  have=$(sha256sum "$tgt/$f" 2>/dev/null | cut -d' ' -f1)
  if [ -z "$want" ] || [ "$want" != "$have" ]; then
    echo "seed_copy: REFUSED: $f differs from the seed's (seed ${want:-none}, target ${have:-missing})" >&2
    exit 3
  fi
done

# 2. no reader in the target (rule 21)
inside() { case "$1/" in "$2"/*) return 0 ;; esac; return 1; }
ancestors=" $$ "
p=$$
while [ "$p" -gt 1 ] 2>/dev/null; do
  p=$(ps -o ppid= -p "$p" 2>/dev/null | tr -d ' ')
  [ -n "$p" ] || break
  ancestors+="$p "
done
readers=()
while read -r pid args; do
  case "$ancestors" in *" $pid "*) continue ;; esac
  cwd=$(readlink "/proc/$pid/cwd" 2>/dev/null) || continue
  if inside "$cwd" "$tgt" && [[ "$args" =~ lean|lake|run_|probe ]]; then
    readers+=("$pid ($cwd): $args")
  fi
done < <(ps -u "$(id -u)" -o pid=,args=)
if [ ${#readers[@]} -gt 0 ]; then
  echo "seed_copy: REFUSED: processes are running in the target (rule 21):" >&2
  printf '  %s\n' "${readers[@]}" >&2
  exit 4
fi

sw=$(find "$seed/build" -perm -u+w -print -quit)
[ -z "$sw" ] || { echo "seed_copy: REFUSED: the seed's build is writable (seed.sh makes it read-only): $sw" >&2; exit 6; }

echo "seed_copy: seed $seed ($(grep '^commit ' "$seed/MANIFEST"))"

# 3. the copy, into the existing directory if there is one. A target copied by hand from a seed earlier
#    has read-only directories, which rsync cannot write into: make the target writable first.
mkdir -p "$tgt/.lake/build" || exit 1
chmod -R u+w "$tgt/.lake/build" || exit 1
rsync -a --ignore-times "$seed/build/" "$tgt/.lake/build/" || { echo "seed_copy: rsync failed" >&2; exit 1; }
chmod -R u+w "$tgt/.lake/build" || { echo "seed_copy: chmod failed" >&2; exit 1; }

# 4. checks: the copy is writable, the seed is not
nw=$(find "$tgt/.lake/build" ! -perm -u+w -print -quit)
[ -z "$nw" ] || { echo "seed_copy: FAILED: not writable after the copy: $nw" >&2; exit 1; }
sw=$(find "$seed/build" -perm -u+w -print -quit)
[ -z "$sw" ] || { echo "seed_copy: FAILED: the seed's build became writable: $sw" >&2; exit 1; }
echo "seed_copy: copied $seed/build into $tgt/.lake/build (writable); rebuild $tgt as usual (capped, rule 18)"
