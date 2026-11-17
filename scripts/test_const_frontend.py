"""Tests of `scripts/const_frontend.py`'s merge of the compiled runs (`corpus/const_compiled.json`)
into `corpus/CONST_RESULTS.md`, with negative controls (CLAUDE.md rules 9, 9b). No Lean is run.

Usage: python3 -I scripts/test_const_frontend.py      (exit 0 iff every check holds)

* The committed record is a fixed point: `render` of its own interpreted table and
  `const_compiled.json` reproduces `CONST_RESULTS.md` byte for byte.
* A regeneration keeps the compiled runs: `run` (its Lean call replaced by the committed answers,
  R-exp-1063 and R-exp-1239 timing out as in the interpreted record) writes a file with the
  compiled section, both rows, and the combined total (9 integral, 1 refused, 1 undetermined).
  Negative control (non-vacuity of that check): the same run with no compiled file fails it.
* A subset run (`run ID ...`) merges only the compiled rows of the entries it ran.
* `load_compiled` fails closed (forgeries): an unknown id, a repeated id, a missing field, an
  `error:` answer, an answer that is not a `RESULT` line, a non-list file. Honest control: the
  committed file loads.
* `render` refuses a compiled answer that contradicts a definite interpreted one (integral vs
  refused, both ways) and a compiled row with no interpreted row; honest control: an agreeing one
  is accepted and the totals do not change.
"""

import io
import json
import sys
import tempfile
from contextlib import redirect_stdout
from pathlib import Path
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import const_frontend as CF  # noqa: E402

FAILS = []
ENTRIES = json.load(open(CF.ENTRIES))
COMMITTED = CF.RESULTS.read_text(encoding="utf-8")
COMPILED = CF.load_compiled(CF.COMPILED, ENTRIES)


def check(name, ok):
    print(("ok   " if ok else "FAIL ") + name)
    if not ok:
        FAILS.append(name)


def raises(f):
    try:
        f()
    except ValueError:
        return True
    return False


def keeps(text):
    """The compiled section, both committed rows, and the combined total are in `text`."""
    return ("## Compiled runs (merged from `corpus/const_compiled.json`)" in text
            and "| R-exp-1063 | **integral**: e = G′" in text and "| 2575 s |" in text
            and "| R-exp-1239 | undetermined: over 10800 s | 10800 s |" in text
            and "9 integral, 1 refused, 1 undetermined, 0 errors, of 11." in text)


# 1. the committed record is a fixed point of `render`
res, jobs, timeout = CF.parse_results(COMMITTED, ENTRIES)
check("committed CONST_RESULTS.md = render(its interpreted table, const_compiled.json)",
      CF.render(res, jobs, timeout, COMPILED) == COMMITTED)
check("the committed record keeps the compiled runs", keeps(COMMITTED))
check("committed const_compiled.json loads (2 rows)", [c["id"] for c in COMPILED] == ["R-exp-1063", "R-exp-1239"])

# 2. a regeneration by `run` keeps them (Lean replaced by the committed answers)
lines = {e["id"]: (k, ln, dt) for e, k, ln, dt in res}


def fake_run_lean(work, name, text, t):
    k, ln, dt = lines[name]
    if k == "timeout":
        return None, "", float(t)
    return 0, f"RESULT {name}: {ln}\n", dt


def regenerate(compiled_path, ids=()):
    with tempfile.TemporaryDirectory(dir=CF.SCRATCH) as d:
        saved = CF.RESULTS, CF.COMPILED, CF.run_lean
        CF.RESULTS, CF.COMPILED, CF.run_lean = Path(d) / "R.md", compiled_path, fake_run_lean
        try:
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = CF.run(SimpleNamespace(no_lock=True, jobs=4, timeout=900, ids=list(ids)))
            text = CF.RESULTS.read_text(encoding="utf-8") if not ids else buf.getvalue()
        finally:
            CF.RESULTS, CF.COMPILED, CF.run_lean = saved
    return rc, text


CF.SCRATCH.mkdir(parents=True, exist_ok=True)
rc, text = regenerate(CF.COMPILED)
check("regeneration by `run` exits 0", rc == 0)
check("regeneration by `run` keeps the compiled runs", keeps(text))
check("regeneration by `run` reproduces the committed record", text == COMMITTED)
rc, text = regenerate(ROOT / "corpus" / "no-such-const_compiled.json")
check("negative control: without the compiled file the check fails (no section, 8 integral)",
      not keeps(text) and "## Compiled runs" not in text and "**8 integral" in text)
rc, text = regenerate(CF.COMPILED, ["R-exp-1233"])
check("subset run without a compiled entry: no compiled section", "## Compiled runs" not in text)
rc, text = regenerate(CF.COMPILED, ["R-exp-1233", "R-exp-1063"])
check("subset run with R-exp-1063: its compiled row only, combined 2 integral of 2",
      "| R-exp-1063 | **integral**" in text and "R-exp-1239 | undetermined: over 10800" not in text
      and "2 integral, 0 refused, 0 undetermined, 0 errors, of 2." in text)

# 3. load_compiled fails closed
good = json.loads(CF.COMPILED.read_text(encoding="utf-8"))


def load_rows(rows):
    with tempfile.NamedTemporaryFile("w", suffix=".json", dir=CF.SCRATCH, delete=False) as f:
        json.dump(rows, f)
    try:
        return CF.load_compiled(Path(f.name), ENTRIES)
    finally:
        Path(f.name).unlink()


check("honest: a copy of the committed rows loads", len(load_rows(good)) == 2)
forgeries = {
    "unknown id": [dict(good[0], id="R-exp-99999")],
    "repeated id": [good[0], dict(good[0])],
    "missing answer": [{k: v for k, v in good[0].items() if k != "answer"}],
    "missing time_s": [{k: v for k, v in good[0].items() if k != "time_s"}],
    "error answer": [dict(good[0], answer="error: parse error: unsupported function f")],
    "not a RESULT line": [dict(good[0], answer="integral (by hand)")],
    "notElementary is not an integrateC answer": [dict(good[0], answer="notElementary: no")],
    "not a list": {"R-exp-1063": good[0]},
}
for name, rows in forgeries.items():
    check(f"forgery refused: {name}", raises(lambda: load_rows(rows)))

# 4. render refuses contradictions
by = {e["id"]: e for e in ENTRIES}
integ = "integral: e = G′ wherever G's conditions hold, including the certified interval around x₀ = 2 (radius 2^-24, prec 24) [x]"
refu = "refused: the certificate does not build: a report on e + G [x]"
row_i = (by["R-exp-1233"], "integral", integ, 1.0)
row_r = (by["R-exp-1233"], "refused", refu, 1.0)
c_i = {"id": "R-exp-1233", "answer": integ, "time_s": 1}
c_r = {"id": "R-exp-1233", "answer": refu, "time_s": 1}
check("contradiction refused: interpreted refused, compiled integral",
      raises(lambda: CF.render([row_r], 4, 900, [c_i])))
check("contradiction refused: interpreted integral, compiled refused",
      raises(lambda: CF.render([row_i], 4, 900, [c_r])))
check("compiled row without an interpreted row refused",
      raises(lambda: CF.render([row_i], 4, 900, [dict(c_i, id="R-exp-1063")])))
t = CF.render([row_i], 4, 900, [c_i])
check("honest: agreeing compiled answer accepted, totals unchanged",
      "**1 integral, 0 refused, 0 undetermined (over 900 s), 0 errors, of 1. With the compiled runs"
      " below (): 1 integral, 0 refused, 0 undetermined, 0 errors, of 1.**" in t)

print(f"\n{len(FAILS)} failed" if FAILS else "\nall passed")
sys.exit(1 if FAILS else 0)
