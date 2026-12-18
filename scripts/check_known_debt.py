#!/usr/bin/env python3
"""Known-debt entry IDs (lead, 2026-12-17; CLAUDE.md rule 19). Pre-flight tier 0 runs this.

    python3 scripts/check_known_debt.py [FILE]       (default notes/known-debt.md)

Every entry heading (`## ...`) must be one of:
  - a legacy number, kept from before the change: `## N. Title` or `## Nx. Title` with N <= 55 and
    an optional lowercase letter (e.g. `15b`);
  - a collision-free ID, used by every new entry: `## YYYY-MM-DD-slug. Title`, a real date and a
    slug of lowercase letters, digits and single hyphens (e.g. `## 2026-12-17-g0k-repeated-root.
    The repeated-root companion ...`), referred to as "known debt 2026-12-17-g0k-repeated-root".
and no number or ID may appear twice. Why: numbered entries collided three times on 2026-12-17
(two branches each took "the next number"); dated IDs cannot, and the file merges with git's union
driver (.gitattributes), so two branches' appended entries are both kept. A union merge also keeps
both sides of a conflicting edit to the same entry, which can duplicate a heading: the duplicate
check catches that.

Exit 0 when every heading is valid and unique; 1 otherwise (each problem on stdout); 2 if the file
cannot be read. Self-test: scripts/test_check_known_debt.py.
"""

import datetime
import re
import sys

LEGACY_MAX = 55
HEAD = re.compile(r"^## (.*)$")
LEGACY = re.compile(r"^(\d+)([a-z]?)\. \S")
NEWID = re.compile(r"^((\d{4})-(\d{2})-(\d{2})-[a-z0-9]+(?:-[a-z0-9]+)*)\. \S")


def problems(text):
    out, seen = [], {}
    for i, line in enumerate(text.splitlines(), 1):
        h = HEAD.match(line)
        if not h:
            continue
        body = h.group(1)
        m = LEGACY.match(body)
        if m:
            key = m.group(1) + m.group(2)
            if int(m.group(1)) > LEGACY_MAX:
                out.append(f"line {i}: numbered entry {key} above {LEGACY_MAX}: new entries use a "
                           f"dated ID, '## YYYY-MM-DD-slug. Title': {line[:100]!r}")
                continue
        else:
            m = NEWID.match(body)
            if not m:
                out.append(f"line {i}: heading is neither a legacy number (<= {LEGACY_MAX}) nor an "
                           f"ID 'YYYY-MM-DD-slug. Title' (slug: a-z, 0-9, single hyphens): {line[:100]!r}")
                continue
            try:
                datetime.date(int(m.group(2)), int(m.group(3)), int(m.group(4)))
            except ValueError:
                out.append(f"line {i}: ID {m.group(1)} has no valid date: {line[:100]!r}")
                continue
            key = m.group(1)
        if key in seen:
            out.append(f"line {i}: entry {key} appears twice (first at line {seen[key]}): {line[:100]!r}")
        else:
            seen[key] = i
    return out


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else "notes/known-debt.md"
    try:
        text = open(path, encoding="utf-8").read()
    except OSError as e:
        print(f"check_known_debt: cannot read {path}: {e}")
        return 2
    ps = problems(text)
    for p in ps:
        print(f"check_known_debt: {path}: {p}")
    n = sum(1 for l in text.splitlines() if HEAD.match(l))
    print(f"check_known_debt: {n} entries, {len(ps)} problem(s)")
    return 1 if ps else 0


if __name__ == "__main__":
    sys.exit(main())
