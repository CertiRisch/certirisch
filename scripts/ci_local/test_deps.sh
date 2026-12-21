#!/bin/bash
# Self-test of scripts/ci_local/deps.py, the local mirror of the pinned Lake dependencies (the lead,
# 2026-12-18), on fake packages: a "remote" repository (file:// URL), a "shared checkout" clone, a manifest.
#   1. sync copies the package from the shared checkout (at the pinned revision); provision puts it in a clone
#      at that revision, without the mirror's .lake;
#   2. the manifest pins a revision the shared checkout lacks: sync fetches it from the remote;
#   3. the point: with the remote gone, sync and provision still succeed from the mirror at the same revisions;
#   4. a revision nobody has, the remote gone: sync exits 1 (NOT AVAILABLE), provision leaves it to Lake, saying why;
#   5. negative controls: a mirror entry whose origin URL differs from the manifest's, or whose working tree is
#      modified, is not used (provision says why).
set -u
H="$(cd "$(dirname "$(readlink -f "$0")")" && pwd)"
D="$H/deps.py"
T=$(mktemp -d "$HOME/scratch/test_deps.XXXXXX")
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
ok() { echo "ok   $1"; }; bad() { echo "FAIL $1"; fails=$((fails + 1)); }
G=(git -c user.name=t -c user.email=t@t -c init.defaultBranch=main)
"${G[@]}" init -q "$T/remote" && echo one >"$T/remote/a.lean" && "${G[@]}" -C "$T/remote" add a.lean && "${G[@]}" -C "$T/remote" commit -qm c1
c1=$(git -C "$T/remote" rev-parse HEAD)
echo two >"$T/remote/a.lean" && "${G[@]}" -C "$T/remote" commit -qam c2; c2=$(git -C "$T/remote" rev-parse HEAD)
URL="file://$T/remote"
mkdir -p "$T/shared" && git clone -q "$URL" "$T/shared/pkg" && git -C "$T/shared/pkg" checkout -q "$c1"
mkdir -p "$T/shared/pkg/.lake/build" && echo built >"$T/shared/pkg/.lake/build/x.olean"
man() { printf '{"version": "1.1.0", "packages": [{"type": "git", "name": "pkg", "url": "%s", "rev": "%s"}]}\n' "$URL" "$1" >"$T/manifest.json"; }

# 1.
man "$c1"
out=$(python3 "$D" sync "$T/manifest.json" "$T/shared" "$T/deps"); rc=$?
[ "$rc" = 0 ] && grep -q "pkg: copied from" <<<"$out" && [ ! -e "$T/deps/pkg/.lake" ] && ok "1. sync copies from the shared checkout (without .lake)" || bad "1. sync: rc $rc: $out"
mkdir -p "$T/c1" && line=$(python3 "$D" provision "$T/manifest.json" "$T/deps" "$T/c1")
[ "$(git -C "$T/c1/.lake/packages/pkg" rev-parse HEAD)" = "$c1" ] && [ "$line" = "from the local mirror (1 packages at the manifest's revisions)" ] \
  && ok "1. provision: the clone has the package at the pinned revision ($line)" || bad "1. provision: $line"
# 2.
man "$c2"
out=$(python3 "$D" sync "$T/manifest.json" "$T/shared" "$T/deps"); rc=$?
[ "$rc" = 0 ] && grep -q "pkg: fetched from" <<<"$out" && [ "$(git -C "$T/deps/pkg" rev-parse HEAD)" = "$c2" ] \
  && ok "2. a revision the shared checkout lacks is fetched from the remote" || bad "2. rc $rc: $out"
# 3. the point
mv "$T/remote" "$T/remote.gone"
out=$(python3 "$D" sync "$T/manifest.json" "$T/shared" "$T/deps"); rc=$?
mkdir -p "$T/c3" && line=$(python3 "$D" provision "$T/manifest.json" "$T/deps" "$T/c3")
[ "$rc" = 0 ] && grep -q "pkg: in the mirror" <<<"$out" && [ "$(git -C "$T/c3/.lake/packages/pkg" rev-parse HEAD)" = "$c2" ] \
  && ok "3. remote unreachable: the gate's packages still come from the mirror ($line)" || bad "3. rc $rc: $out / $line"
# 4.
man 0123456789abcdef0123456789abcdef01234567
out=$(python3 "$D" sync "$T/manifest.json" "$T/shared" "$T/deps"); rc=$?
mkdir -p "$T/c4" && line=$(python3 "$D" provision "$T/manifest.json" "$T/deps" "$T/c4")
[ "$rc" = 1 ] && grep -q "NOT AVAILABLE" <<<"$out" && [ ! -e "$T/c4/.lake/packages/pkg" ] && grep -q "fetched by lake: pkg (at " <<<"$line" \
  && ok "4. a revision nobody has: sync exits 1, provision leaves it to Lake ($line)" || bad "4. rc $rc: $out / $line"
mv "$T/remote.gone" "$T/remote"
# 5. negative controls
man "$c2"
git -C "$T/deps/pkg" remote set-url origin "file:///elsewhere"
mkdir -p "$T/c5" && line=$(python3 "$D" provision "$T/manifest.json" "$T/deps" "$T/c5")
[ ! -e "$T/c5/.lake/packages/pkg" ] && grep -q "fetched by lake: pkg (origin" <<<"$line" && ok "5. another origin URL: not used ($line)" || bad "5. url: $line"
git -C "$T/deps/pkg" remote set-url origin "$URL"; echo changed >>"$T/deps/pkg/a.lean"
mkdir -p "$T/c6" && line=$(python3 "$D" provision "$T/manifest.json" "$T/deps" "$T/c6")
[ ! -e "$T/c6/.lake/packages/pkg" ] && grep -q "working tree modified" <<<"$line" && ok "5. a modified working tree: not used ($line)" || bad "5. dirty: $line"
rm -rf "$T"
[ "$fails" = 0 ] && echo "test_deps: all cases ok" || { echo "test_deps: $fails FAILED"; exit 1; }
