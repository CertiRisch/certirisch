#!/usr/bin/env bash
# Push a verified public copy to the public repository (notes/pre-release-plan.md §4; the lead, 2026-12-18).
#
# Usage: notes/pre-release/publish_public.sh WORK_DIR
# Environment: PUBLIC_URL (default git@github-certirisch:CertiRisch/certirisch.git: the
#                ~/.ssh/config alias for CertiRisch/certirisch's own deploy key, ~/.ssh/id_ed25519_certirisch), and verify_public.sh's.
#
# **Never automatic.** It refuses to run without an interactive terminal (stdin and stdout), or under CI (`CI` set).
# It runs verify_public.sh in full first (with the determinism check), shows what would be pushed, and pushes only
# after the person types `publish` and the first 12 characters of the new main. The push is `main` only: no tag, no
# other ref, never forced, so git itself refuses anything that is not a fast-forward of the public main.
set -euo pipefail
WORK=$(cd "${1:?usage: publish_public.sh WORK_DIR}" && pwd)
PUBLIC_URL=${PUBLIC_URL:-git@github-certirisch:CertiRisch/certirisch.git}
export PUBLIC_URL
HERE=$(cd "$(dirname "$0")" && pwd)
die() { echo "publish_public: $*" >&2; exit 1; }

[ -z "${CI:-}" ] || die "refusing to run under CI: publishing needs a person's confirmation"
[ -t 0 ] && [ -t 1 ] || die "refusing to run without an interactive terminal: publishing needs a person's confirmation"

# the source is the commit prepare_public.sh was given (the lead, 2026-12-21); a work directory from before that
# (source_branch/source_kind, no source_commit) is not accepted
SRC_COMMIT=$(awk '$1=="source_commit"{print $2}' "$WORK/source.txt")
MODE=$(awk '$1=="mode"{print $2}' "$WORK/source.txt")
[ -n "$SRC_COMMIT" ] || die "source.txt names no source_commit (a work directory from before prepare_public.sh took the commit): nothing pushed"
case "$MODE" in incremental|full) ;; *) die "source.txt: unknown mode '$MODE': nothing pushed";; esac
bash "$HERE/verify_public.sh" "$WORK" || die "verify_public.sh failed: nothing pushed"
[ -s "$WORK/verify.ok" ] || die "no verify.ok: nothing pushed"
NEW=$(cut -d' ' -f1 "$WORK/verify.ok")
[ "$NEW" = "$(git -C "$WORK/risch-public.git" rev-parse main)" ] || die "verify.ok is for another main: nothing pushed"
OLD=$(git ls-remote "$PUBLIC_URL" refs/heads/main | awk '{print $1}')
SRC_MAIN=$(awk '$1=="source_main"{print $2}' "$WORK/source.txt")

echo
echo "About to push to $PUBLIC_URL (refs/heads/main only; no tags, no force):"
echo "  private source:        $SRC_MAIN (commit $SRC_COMMIT, $MODE)"
echo "  public main, new:      $NEW"
if [ -z "$OLD" ]; then echo "  public main, now:      (none: first publication, $(git -C "$WORK/risch-public.git" rev-list --count main) commits)"
else echo "  public main, now:      $OLD ($(git -C "$WORK/risch-public.git" rev-list --count "$OLD..$NEW" 2>/dev/null || echo '?') new commits)"; fi
echo "  newest commit:         $(git -C "$WORK/risch-public.git" log -1 --format='%h %s' main | cut -c1-100)"
echo
expected="publish ${NEW:0:12}"
read -r -p "Type exactly '$expected' to push, anything else to stop: " answer
[ "$answer" = "$expected" ] || die "not confirmed: nothing pushed"

git -C "$WORK/risch-public.git" push "$PUBLIC_URL" "refs/heads/main:refs/heads/main"
now=$(git ls-remote "$PUBLIC_URL" refs/heads/main | awk '{print $1}')
[ "$now" = "$NEW" ] || die "after the push the public main is $now, not $NEW"
echo "publish_public: pushed; public main is $NEW"
