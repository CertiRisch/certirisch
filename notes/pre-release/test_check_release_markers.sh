#!/usr/bin/env bash
# Self-test of check_release_markers.py, with negative controls (rule 9): a marker on one line, a marker split over a
# line end, both forms, in a non-README file; and honest texts that must pass ("at release" outside brackets, a link).
set -u
here=$(cd "$(dirname "$0")" && pwd)
w=$(mktemp -d "$HOME/scratch/test_relmark.XXXXXX")
trap 'rm -rf "$w"' EXIT
fail=0
expect() { # NAME WANT_RC CONTENT FILENAME
  rm -rf "$w/d"; mkdir -p "$w/d"; printf '%s' "$3" > "$w/d/$4"
  python3 "$here/check_release_markers.py" "$w/d" > "$w/out" 2>&1; rc=$?
  if [ "$rc" = "$2" ]; then echo "ok   $1 (rc $rc)"; else echo "FAIL $1: rc $rc, want $2"; cat "$w/out"; fail=1; fi
}
expect "N marker on one line"        1 $'Built on [N at release] inputs.\n' README.md
expect "check marker on one line"    1 $'The status reads [check at release].\n' README.md
expect "marker split over a line"    1 $'The tool proves [N\nat release] answers.\n' README.md
expect "split after at"              1 $'Says [check at\n  release] here.\n' README.md
expect "marker outside the README"   1 $'x [N at release] y\n' notes.md
expect "honest: no brackets"         0 $'Numbers are filled in at release time.\n' README.md
expect "honest: link text"           0 $'See [the release notes](RELEASE.md) at release.\n' README.md
expect "honest: bracket then words"  0 $'[1] Bronstein. Read at release time.\n' README.md
expect "honest: empty dir"           0 '' empty.md
# usage error
python3 "$here/check_release_markers.py" "$w/no-such" >/dev/null 2>&1; rc=$?
[ "$rc" = 2 ] && echo "ok   missing dir (rc 2)" || { echo "FAIL missing dir: rc $rc"; fail=1; }
exit $fail
