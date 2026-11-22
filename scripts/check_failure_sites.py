"""Check an ADR failure-site table against a draft Lean file (CLAUDE.md pre-sign-off item 7).

Run: python3 scripts/check_failure_sites.py ADR.md --section TEXT --draft DRAFT.lean [--root DIR]

The section is the first heading containing TEXT; it ends at the next heading of the same or a
higher level. Its first table whose header has a "failure site" and an "excluded by" column is
the failure-site table. For each data row, the backticked Lean names in the "excluded by" cell
(a backtick span that is a single identifier) must satisfy:

1. at least one of them is a `theorem`/`lemma` declared in the draft file;
2. every one of them is declared (any kind) in the draft or under DIR/Risch/.

Comments (`--`, `/- … -/`, docstrings) are removed before scanning declarations, so a name
mentioned only in a comment does not count. Names match by whole dot-separated components
(`foo` does not match `foo_bar`; `Run.rootOkG` matches `rootOkG`; `«foo»` matches `foo`). Names
are Lean's full identifier syntax (scripts/lean_ident.py: `?`, `!`, primes, subscripts, Greek and
letterlike symbols, `«…»`; lead, 2026-11-22, after ADR 0053's `inTanClass?_iff` was skipped). A table
with no data rows fails. Exit 0: every row passes; 1: a row fails; 2: section or table not found.
Self-test: scripts/test_check_failure_sites.py.
"""

import argparse
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lean_ident  # noqa: E402  (Lean's identifier syntax)

DECL = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque|axiom)\s+"
    r"(" + lean_ident.NAME + r")", re.M)


def strip_comments(src):
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if src.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and src.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            out.append("\n" if src[i] == "\n" else " ")
            i += 1
        elif src.startswith("--", i):
            j = src.find("\n", i)
            i = n if j < 0 else j
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


def decls(src):
    """(kind, name) of every declaration outside comments; `_root_.` stripped."""
    res = []
    for m in DECL.finditer(strip_comments(src)):
        name = m.group(2)
        if name.startswith("_root_."):
            name = name[len("_root_."):]
        res.append((m.group(1), name))
    return res


def matches(token, name):
    t, d = lean_ident.components(token), lean_ident.components(name)
    k = min(len(t), len(d))
    return t[-k:] == d[-k:]


def find_section(lines, text):
    for i, line in enumerate(lines):
        m = re.match(r"^(#+)\s", line)
        if m and text in line:
            level = len(m.group(1))
            for j in range(i + 1, len(lines)):
                m2 = re.match(r"^(#+)\s", lines[j])
                if m2 and len(m2.group(1)) <= level:
                    return lines[i + 1:j]
            return lines[i + 1:]
    return None


def cells(line):
    s = line.strip()
    if s.startswith("|"):
        s = s[1:]
    if s.endswith("|"):
        s = s[:-1]
    return [c.strip() for c in s.split("|")]


def find_table(section):
    i = 0
    while i < len(section):
        line = section[i]
        if line.lstrip().startswith("|") and i + 1 < len(section) and \
                re.match(r"^\s*\|?\s*:?-{2,}", section[i + 1]):
            head = [c.lower() for c in cells(line)]
            site = next((k for k, c in enumerate(head) if "failure site" in c), None)
            excl = next((k for k, c in enumerate(head) if "excluded by" in c), None)
            rows, j = [], i + 2
            while j < len(section) and section[j].lstrip().startswith("|"):
                rows.append(cells(section[j]))
                j += 1
            if site is not None and excl is not None:
                return excl, rows
            i = j
        else:
            i += 1
    return None


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("adr")
    ap.add_argument("--section", required=True)
    ap.add_argument("--draft", required=True)
    ap.add_argument("--root", default=str(Path(__file__).resolve().parent.parent))
    a = ap.parse_args()

    section = find_section(Path(a.adr).read_text().splitlines(), a.section)
    if section is None:
        print(f"error: no heading containing {a.section!r} in {a.adr}")
        sys.exit(2)
    found = find_table(section)
    if found is None:
        print(f"error: no table with 'failure site' and 'excluded by' columns in {a.section!r}")
        sys.exit(2)
    excl, rows = found
    draft = decls(Path(a.draft).read_text())
    draft_lemmas = [nm for k, nm in draft if k in ("theorem", "lemma")]
    known = [nm for _, nm in draft]
    for p in sorted((Path(a.root) / "Risch").rglob("*.lean")):
        known += [nm for _, nm in decls(p.read_text())]

    fail = 0
    if not rows:
        print("FAIL the table has no data rows")
        fail = 1
    for r in rows:
        label = r[0] if r else "?"
        cell = r[excl] if excl < len(r) else ""
        names = [s for s in re.findall(r"`([^`]+)`", cell) if lean_ident.is_name(s)]
        problems = []
        if not any(matches(t, nm) for t in names for nm in draft_lemmas):
            problems.append("names no theorem/lemma of the draft")
        unknown = [t for t in names if not any(matches(t, nm) for nm in known)]
        if unknown:
            problems.append("undeclared: " + ", ".join(unknown))
        if problems:
            print(f"FAIL row {label}: " + "; ".join(problems))
            fail = 1
        else:
            print(f"ok   row {label}: " + ", ".join(names))
    if fail:
        sys.exit(1)
    print(f"failure-site check passed ({len(rows)} rows, draft {a.draft})")


if __name__ == "__main__":
    main()
