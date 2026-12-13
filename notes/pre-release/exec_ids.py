#!/usr/bin/env python3
"""The fixed commit ids a script *executes* (prepare_public.sh, step P7b; the lead, 2026-12-13).

Usage: exec_ids.py --repo GIT_DIR FILE...
Prints `FILE:LINE:ID` for every 7-40 digit hex id that names a commit of GIT_DIR (the private
repository, before the rewrite) and that a non-comment line passes as an argument to

* a `git` command (any subcommand: `git show ID`, `git show ID:path`, `["git", "show", "ID"]`), or
* a shell function defined in the same file (`name() {`): helpers such as test_preflight.sh's
  `fresh`, `rat6c` and `row0051`, and any helper added later.

Why generic: P7b's first pattern named the helpers one by one (`git show|…|fresh|rat6c`), and missed
`row0051`, added to test_preflight.sh after the rehearsal (2026-12-13 findings, F2). An id counts as an
argument when it stands alone (after whitespace, a quote or `(`; before whitespace, a quote, `)`, `:`,
`^` or `~`), so labels such as `docsonly-incident-050ce8e5` and 64-digit checksums do not match.
Comment lines (first non-blank character `#`) are skipped. Hex strings that name no commit of GIT_DIR
(numbers such as `1048576`, made-up ids such as test_no_pattern_kill.py's `1a2b3c4`) are not ids. Self-test: notes/pre-release/test_exec_ids.sh.
"""
import re
import subprocess
import sys

FUNC_DEF = re.compile(r"^\s*(?:function\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*\(\)\s*\{?")
HEX_ARG = re.compile(r"""(?:(?<=^)|(?<=[\s"'(]))([0-9a-f]{7,40})(?=$|[\s"'):^~])""")


def exec_ids(path):
    text = open(path, encoding="utf-8", errors="replace").read()
    lines = text.splitlines()
    funcs = {m.group(1) for line in lines if (m := FUNC_DEF.match(line))}
    callers = ["git"] + sorted(funcs)
    call = re.compile(r"(?<![A-Za-z0-9_$-])(?:" + "|".join(map(re.escape, callers)) + r")(?![A-Za-z0-9_-])")
    out = []
    for n, line in enumerate(lines, 1):
        if line.lstrip().startswith("#"):
            continue
        m = call.search(line)
        if not m:
            continue
        for h in HEX_ARG.finditer(line, m.end()):
            out.append((n, h.group(1)))
    return out


def commits(repo, ids):
    """The subset of `ids` that name exactly one commit of `repo`."""
    ids = sorted(set(ids))
    if not ids:
        return set()
    r = subprocess.run(["git", "-C", repo, "cat-file", "--batch-check"], check=True, text=True,
                       capture_output=True, input="".join(f"{i}^{{commit}}\n" for i in ids))
    rows = r.stdout.splitlines()
    assert len(rows) == len(ids), "git cat-file --batch-check: one line per id expected"
    return {i for i, row in zip(ids, rows) if row.split()[1:2] == ["commit"]}


def main(argv):
    if len(argv) < 2 or argv[0] != "--repo":
        sys.exit("usage: exec_ids.py --repo GIT_DIR FILE...")
    repo, paths = argv[1], argv[2:]
    found = [(p, n, h) for p in paths for n, h in exec_ids(p)]
    real = commits(repo, [h for _, _, h in found])
    for p, n, h in found:
        if h in real:
            print(f"{p}:{n}:{h}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
