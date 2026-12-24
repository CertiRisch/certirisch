#!/usr/bin/env python3
"""Fail if a release placeholder survives: "[N at release]", "[check at release]", or any "[… at release]".

Usage: check_release_markers.py DIR    (every git-tracked text file under DIR, or every file if DIR is not a checkout)

The lead (2026-12-24, via the README session's note): no "[… at release]" may survive into a release. The pattern is
matched on each whole file, not line by line, so a marker refilled across a line end is still found.
Exit 0: none found. Exit 1: markers found (each printed as FILE:LINE: TEXT). Exit 2: usage error.
"""
import os
import re
import subprocess
import sys

PAT = re.compile(r"\[[^\]]*\bat\s+release\]")


def files(root):
    r = subprocess.run(["git", "-C", root, "ls-files", "-z"], capture_output=True)
    if r.returncode == 0 and r.stdout:
        return [os.path.join(root, f) for f in r.stdout.decode().split("\0") if f]
    out = []
    for d, _, fs in os.walk(root):
        if "/.git" in d or "/.lake" in d:
            continue
        out += [os.path.join(d, f) for f in fs]
    return out


def main():
    if len(sys.argv) != 2 or not os.path.isdir(sys.argv[1]):
        print(__doc__.strip().splitlines()[2], file=sys.stderr)
        return 2
    found = 0
    for f in files(sys.argv[1]):
        try:
            s = open(f, encoding="utf-8").read()
        except (UnicodeDecodeError, OSError):
            continue
        for m in PAT.finditer(s):
            line = s.count("\n", 0, m.start()) + 1
            print(f"{os.path.relpath(f, sys.argv[1])}:{line}: {' '.join(m.group(0).split())}")
            found += 1
    if found:
        print(f"FAIL {found} release marker(s) left")
        return 1
    print("ok no release markers")
    return 0


if __name__ == "__main__":
    sys.exit(main())
