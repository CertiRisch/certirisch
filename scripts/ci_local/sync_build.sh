#!/bin/bash
# Copy the canonical main build's .lake/build into a worktree, so that Lake recompiles only the
# files that differ on that worktree's branch (lead, 2026-12-15). The step to take after a branch
# merges main following a foundational change (e.g. ADR 0065 C5c-1's GC/K generalization), when
# the worktree's own build would otherwise rebuild most of the library.
#
#   scripts/ci_local/sync_build.sh [--from SRC] TARGET
#
# SRC defaults to /home/claude/risch (the shared checkout, on main). Then run `lake build` in
# TARGET as usual: Lake checks every copied .olean against its trace and rebuilds what differs, so
# the copy is an optimization and cannot make a build wrong.
#
# Refuses (copies nothing) when
#   - SRC and TARGET are not two different git checkouts, or SRC has no .lake/build   (exit 2)
#   - lean-toolchain or lake-manifest.json differ between SRC and TARGET               (exit 3)
#   - a process of this user is reading TARGET: a lean, lake, runner or probe process
#     whose working directory is inside TARGET (project rule 21)                       (exit 4)
#   - a lean or lake process of this user has its working directory inside SRC, e.g. a
#     gate or a build writing the source build while it would be copied                 (exit 5)
# Prints the commit SRC is at (and whether its tracked sources are modified) before copying.
# Self-test: scripts/test_sync_build.sh.
set -u

src=/home/claude/risch
if [ "${1:-}" = "--from" ]; then
  [ $# -ge 2 ] || { echo "usage: $0 [--from SRC] TARGET" >&2; exit 2; }
  src=$2; shift 2
fi
[ $# -eq 1 ] || { echo "usage: $0 [--from SRC] TARGET" >&2; exit 2; }
tgt=$1

src=$(readlink -f "$src") || { echo "sync_build: no such source: $src" >&2; exit 2; }
tgt=$(readlink -f "$tgt") || { echo "sync_build: no such target: $1" >&2; exit 2; }
for d in "$src" "$tgt"; do
  git -C "$d" rev-parse --git-dir > /dev/null 2>&1 || { echo "sync_build: not a git checkout: $d" >&2; exit 2; }
done
[ "$src" != "$tgt" ] || { echo "sync_build: source and target are the same directory: $src" >&2; exit 2; }
[ -d "$src/.lake/build" ] || { echo "sync_build: the source has no .lake/build: $src" >&2; exit 2; }

# 1. same toolchain and dependency pins
for f in lean-toolchain lake-manifest.json; do
  if ! cmp -s "$src/$f" "$tgt/$f"; then
    echo "sync_build: REFUSED: $f differs between $src and $tgt" >&2
    exit 3
  fi
done

# 2. no reader in the target (rule 21) and no lean/lake writer in the source
inside() { case "$1/" in "$2"/*) return 0 ;; esac; return 1; }
ancestors=" $$ "
p=$$
while [ "$p" -gt 1 ] 2>/dev/null; do
  p=$(ps -o ppid= -p "$p" 2>/dev/null | tr -d ' ')
  [ -n "$p" ] || break
  ancestors+="$p "
done
readers=(); writers=()
while read -r pid args; do
  case "$ancestors" in *" $pid "*) continue ;; esac
  cwd=$(readlink "/proc/$pid/cwd" 2>/dev/null) || continue
  if inside "$cwd" "$tgt" && [[ "$args" =~ lean|lake|run_|probe ]]; then
    readers+=("$pid ($cwd): $args")
  fi
  first=${args%% *}; first=${first##*/}
  if inside "$cwd" "$src" && [[ "$first" =~ ^(lean|lake)$ ]]; then
    writers+=("$pid ($cwd): $args")
  fi
done < <(ps -u "$(id -u)" -o pid=,args=)
if [ ${#readers[@]} -gt 0 ]; then
  echo "sync_build: REFUSED: processes are running in the target (rule 21):" >&2
  printf '  %s\n' "${readers[@]}" >&2
  exit 4
fi
if [ ${#writers[@]} -gt 0 ]; then
  echo "sync_build: REFUSED: lean/lake processes are running in the source (its build may be changing):" >&2
  printf '  %s\n' "${writers[@]}" >&2
  exit 5
fi

# 3. what the source build corresponds to
commit=$(git -C "$src" rev-parse HEAD)
subject=$(git -C "$src" log -1 --format=%s HEAD | cut -c1-100)
dirty=$(git -C "$src" status --porcelain --untracked-files=no -- Risch Test lakefile.toml lakefile.lean Risch.lean 2>/dev/null | wc -l)
echo "sync_build: source $src at $commit ($subject)"
if [ "$dirty" -gt 0 ]; then
  echo "sync_build: note: the source has $dirty modified tracked Lean/lakefile path(s); Lake rebuilds what differs"
fi

# 4. the copy: every source file overwrites its target copy (--ignore-times: rsync's size+mtime quick
#    check could skip an .olean that differs; found by the self-test), target-only files are kept
#    Write permission is restored on the target copy only (lead, 2026-12-21): a source copied from a seed
#    keeps the seed's read-only modes, and rsync -a would carry them over, so that `git worktree remove`
#    later fails halfway (wt-adr75); a read-only target (an earlier hand copy) also blocks rsync itself.
mkdir -p "$tgt/.lake/build"
chmod -R u+w "$tgt/.lake/build" || { echo "sync_build: chmod failed" >&2; exit 1; }
rsync -a --ignore-times "$src/.lake/build/" "$tgt/.lake/build/" || { echo "sync_build: rsync failed" >&2; exit 1; }
chmod -R u+w "$tgt/.lake/build" || { echo "sync_build: chmod failed" >&2; exit 1; }
echo "sync_build: copied $src/.lake/build into $tgt/.lake/build; rebuild $tgt as usual (capped, rule 18)"
