#!/usr/bin/env python3
"""Self-test of scripts/check_known_debt.py (lead, 2026-12-17), with negative controls.

Positive: the repository's own notes/known-debt.md; legacy numbers 1-55 (with a letter suffix, as
`15b`) beside dated IDs. Negative: a numbered entry 56 (the next number, as before the change); a
duplicate ID; a duplicate legacy number; an impossible date; an uppercase slug, a double hyphen, a
missing ". Title"; an ID without a slug; two branches' union-merged edits to the same entry (the
heading twice); a missing file (exit 2). And the union merge (.gitattributes): two branches
appending entries merge cleanly with both kept (control: without the attribute they conflict).
"""

import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TOOL = ROOT / "scripts" / "check_known_debt.py"
fails = []
PRE = "# Known debt\n\nIntro.\n\n"


def run(text):
    with tempfile.NamedTemporaryFile("w", suffix=".md", dir=Path.home() / "scratch", delete=False) as f:
        f.write(text)
    r = subprocess.run([sys.executable, str(TOOL), f.name], capture_output=True, text=True)
    Path(f.name).unlink()
    return r


def case(name, text, want_rc, want=None):
    r = run(text)
    ok = r.returncode == want_rc and (want is None or want in r.stdout)
    print(("ok   " if ok else "FAIL ") + f"{name} (exit {r.returncode})")
    if not ok:
        fails.append(name)
        print(r.stdout)


def entries(*heads):
    return PRE + "".join(f"## {h}\n\n- **What:** x.\n\n" for h in heads)


r = subprocess.run([sys.executable, str(TOOL), str(ROOT / "notes" / "known-debt.md")], capture_output=True, text=True)
print(("ok   " if r.returncode == 0 else "FAIL ") + f"the repository's notes/known-debt.md ({r.stdout.strip().splitlines()[-1]})")
if r.returncode:
    fails.append("repo")
    print(r.stdout)
case("legacy 1-55 (and 15b) beside dated IDs", entries("1. One", "15b. Beside 15", "55. Last numbered",
     "2026-12-17-g0k-repeated-root. Repeated roots", "2026-12-18-x2. Another"), 0)
case("numbered entry 56 refused", entries("54. A", "56. The next number"), 1, "above 55")
case("duplicate ID refused", entries("2026-12-17-a-b. One", "2026-12-17-a-b. Two"), 1, "appears twice")
case("duplicate legacy number refused", entries("53. One", "53. Two"), 1, "appears twice")
case("impossible date refused", entries("2026-02-30-feb. Bad date"), 1, "no valid date")
case("uppercase slug refused", entries("2026-12-17-G0k. Upper"), 1, "neither")
case("double hyphen refused", entries("2026-12-17-a--b. Double"), 1, "neither")
case("missing '. Title' refused", entries("2026-12-17-notitle"), 1, "neither")
case("ID without a slug refused", entries("2026-12-17. No slug"), 1, "neither")
# a union merge of two branches that both edited the same entry keeps both versions: heading twice
union = PRE + "## 2026-12-17-same. Title\n\n- **What:** main's edit.\n\n## 2026-12-17-same. Title\n\n- **What:** branch's edit.\n"
case("union-merged conflicting edits (heading twice) refused", union, 1, "appears twice")
# two branches append entries at the end: with the repository's .gitattributes (union for this
# file) the merge is clean and keeps both, and the merged file passes the check; control: the same
# merge without the attribute conflicts
import shutil
for attr in (True, False):
    d = Path(tempfile.mkdtemp(prefix="test_check_known_debt-", dir=Path.home() / "scratch"))
    g = lambda *a: subprocess.run(["git", *a], cwd=d, capture_output=True, text=True)
    g("init", "-q", "-b", "main"); g("config", "user.email", "t@t"); g("config", "user.name", "t")
    (d / "notes").mkdir()
    if attr:
        shutil.copy(ROOT / ".gitattributes", d / ".gitattributes")
    (d / "notes/known-debt.md").write_text(entries("1. One", "2. Two"))
    g("add", "-A"); g("commit", "-q", "-m", "base")
    g("checkout", "-q", "-b", "a")
    (d / "notes/known-debt.md").write_text(entries("1. One", "2. Two", "2026-12-17-from-a. A's"))
    g("commit", "-q", "-am", "a")
    g("checkout", "-q", "-b", "b", "main")
    (d / "notes/known-debt.md").write_text(entries("1. One", "2. Two", "2026-12-17-from-b. B's"))
    g("commit", "-q", "-am", "b")
    g("checkout", "-q", "main"); g("merge", "-q", "a")
    m = g("merge", "-q", "--no-edit", "b")
    text = (d / "notes/known-debt.md").read_text()
    chk = subprocess.run([sys.executable, str(TOOL), str(d / "notes/known-debt.md")], capture_output=True, text=True)
    if attr:
        ok = m.returncode == 0 and "## 2026-12-17-from-a." in text and "## 2026-12-17-from-b." in text and chk.returncode == 0
        name = "union merge: two branches' appended entries both kept, no conflict, check passes"
    else:
        ok = m.returncode != 0 and "<<<<<<<" in text
        name = "control: without the attribute the same merge conflicts"
    print(("ok   " if ok else "FAIL ") + name)
    if not ok:
        fails.append(name)
        print(m.stdout, m.stderr, text)
    shutil.rmtree(d, ignore_errors=True)
r = subprocess.run([sys.executable, str(TOOL), str(Path.home() / "scratch" / "no-such-known-debt.md")], capture_output=True, text=True)
print(("ok   " if r.returncode == 2 else "FAIL ") + f"missing file: exit 2 (exit {r.returncode})")
if r.returncode != 2:
    fails.append("missing")
print("test_check_known_debt: " + ("all passed" if not fails else f"{len(fails)} FAILED"))
sys.exit(1 if fails else 0)
