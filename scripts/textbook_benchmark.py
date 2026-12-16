#!/usr/bin/env python3
"""ADR 0070: the certirisch CLI against textbook forms (untrusted side check; the lead, 2026-12-16).

`corpus/textbook.json` lists classic integrals with their conventional textbook antiderivatives. For each entry:
1. the textbook form itself is checked numerically (mpmath, 40 digits): its derivative must equal the integrand at
   random points where both are real (entries marked "piecewise" are textbook forms valid only between their
   jumps, and are not checked);
2. the tool's answer is checked the same way (as in cli_corpus_check.py);
3. the **shape** of the tool's display is compared with the textbook form:
   - `sigma`: a compact sum over roots where the textbook is explicit;
   - `radical`: an unsimplified radical such as `(1/3)·√3` or `√2·(1/2)`;
   - `nested`: nested fractions such as `(2/3)·√3·(x − 1/2)` or `((…)/…)/…`;
   - `exp-form`: exponentials where the textbook uses hyperbolic functions;
   - `long`: the display is more than twice as long as the textbook form;
   - `not reachable`: the tool does not answer it yet.

Usage: textbook_benchmark.py BINARY [--out FILE.md]   (exit 0 always; the report lists the differences)
"""
import argparse
import json
import os
import random
import re
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import cli_corpus_check as c  # noqa: E402
import mpmath as mp  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent


def textbook_ok(inp, tb, rng):
    """Check the textbook form: its derivative is the integrand where both are real."""
    try:
        f = c.lam(c.to_sympy(inp))
        F = c.lam(c.to_sympy(tb))
    except Exception as e:
        return f"not parsed ({type(e).__name__})"
    good = 0
    for _ in range(400):
        t = mp.mpf(rng.uniform(-3, 3))
        fv = c.realval(f, t)
        Fv = c.realval(F, t)
        if fv is None or Fv is None or abs(fv) > 1e20:
            continue
        try:
            dv = mp.diff(F, t)
        except Exception:
            continue
        if isinstance(dv, mp.mpc):
            dv = dv.real
        if abs(dv - fv) > mp.mpf(10) ** -20 * max(1, abs(fv)):
            return f"WRONG at x = {mp.nstr(t, 8)}"
        good += 1
        if good >= 6:
            return "ok"
    return "ok" if good else "no point"


def shape(display, textbook, text):
    flags = []
    if "Σ" in display or "sum[" in display:
        flags.append("sigma")
    if re.search(r"\(\d+/\d+\)·√\d|√\d+·\(\d+/\d+\)|√\d+·\(\d+/\d+\)", display):
        flags.append("radical")
    if re.search(r"\(\d+/\d+\)·√\d+·\(", display) or re.search(r"\)/\([^()]*\)\)/", display):
        flags.append("nested")
    if "exp(" in display and re.search(r"sinh|cosh|tanh", textbook):
        flags.append("exp-form")
    if len(display) > 2 * len(textbook.replace("**", "^").replace("*", "")) + 10:
        flags.append("long")
    return flags


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("binary")
    ap.add_argument("--out", default=str(Path.home() / "scratch/adr70/textbook/report.md"))
    a = ap.parse_args()
    rng = random.Random(3)
    rows = []
    for e in json.load(open(ROOT / "corpus/textbook.json")):
        tb_check = "piecewise (not checked)" if e.get("piecewise") else textbook_ok(e["input"], e["textbook"], rng)
        p = subprocess.run([a.binary, "--json", e["input"]], capture_output=True, text=True, timeout=120,
                           env=dict(os.environ, LANG="C.UTF-8"))
        t = subprocess.run([a.binary, e["input"]], capture_output=True, text=True, timeout=120,
                           env=dict(os.environ, LANG="C.UTF-8")).stdout
        j = json.loads(p.stdout)
        v = j.get("verdict")
        disp_u = next((l.split(" = ", 1)[1].rsplit(" + C", 1)[0] for l in c.unwrap(t).splitlines() if l.startswith("∫ ") and " = " in l), "")
        if v != "integral":
            rows.append((e["id"], e["input"], e["textbook"], tb_check, v, "", "", ["not reachable"] if v == "notAnswered" else [v]))
            continue
        disp = j["antiderivative"]["text"]
        holds = next((l.strip() for l in c.unwrap(t).splitlines() if l.strip().startswith("Holds ")), "")
        num = c.check_numeric(e["input"], disp, holds.replace("≠", "!=").replace("−", "-").replace("…", "..."), rng)
        rows.append((e["id"], e["input"], e["textbook"], tb_check, v, disp_u, num, shape(disp_u, e["textbook"], t)))
    out = Path(a.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    from collections import Counter
    fl = Counter(f for r in rows for f in r[7])
    lines = [f"# Textbook benchmark ({len(rows)} integrals)", "",
             f"textbook forms checked: {dict(Counter(r[3].split(' ')[0] for r in rows))}",
             f"tool verdicts: {dict(Counter(r[4] for r in rows))}",
             f"tool answers re-verified: {dict(Counter((r[6] or 'n/a').split(':')[0] for r in rows if r[4] == 'integral'))}",
             f"shape differences: {dict(fl)}",
             f"answers in textbook shape (no flag): {sum(1 for r in rows if r[4] == 'integral' and not r[7])}", "",
             "| id | input | textbook | certirisch | flags |", "|---|---|---|---|---|"]
    for r in rows:
        lines.append(f"| {r[0]} | `{r[1]}` | `{r[2]}` | {('`' + r[5] + '`') if r[5] else r[4]} | {', '.join(r[7]) or '—'}"
                     + (f" (tool check: {r[6]})" if r[6] and r[6] != 'ok' else "")
                     + (f" (textbook check: {r[3]})" if not r[3].startswith(('ok', 'piecewise')) else "") + " |")
    out.write_text("\n".join(lines) + "\n")
    print("\n".join(lines[:8]))
    return 0


if __name__ == "__main__":
    sys.exit(main())
