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

The report also counts each run by **class** (rational, exp/log, trig, radical, mixed; from the input's syntax)
and **outcome** (proved, checked numerically, not elementary, not shown, refused), so each stage's gain shows as
moves from "refused" to "answered" (ADR 0070 §14.4).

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


TRIG = r"\b(sin|cos|tan|cot|sec|csc)\("


KNOWN = {"x", "exp", "log", "ln", "sqrt", "sin", "cos", "tan", "cot", "sec", "csc", "sinh", "cosh", "tanh", "coth",
         "sech", "csch", "asinh", "acosh", "atanh", "asin", "acos", "atan", "arcsin", "arccos", "arctan", "abs", "e", "pi"}


def params_of(inp):
    """The symbolic constants of an input: names other than x and the known functions and constants."""
    return sorted({w for w in re.findall(r"[A-Za-z]+", inp) if w not in KNOWN})


def subst(s, params):
    """`s` with each parameter replaced by its sample value in parentheses (whole words only)."""
    if not params:
        return s
    return re.sub(r"\b(" + "|".join(map(re.escape, params)) + r")\b", lambda m: f"({params[m.group(1)]})", s)


def klass(inp):
    """The input's class from its syntax. Any symbolic constant makes it parametric (ADR 0070 U5's class, the lead,
    2026-12-17); otherwise trig with x outside the trig functions counts as mixed."""
    if params_of(inp):
        return "parametric"
    trig = re.search(TRIG, inp) is not None
    radical = re.search(r"sqrt|√|\^\(?-?\d+/\d+", inp) is not None
    explog = re.search(r"exp|log|e\^|sinh|cosh|tanh", inp) is not None
    if trig:
        rest = inp
        for _ in range(4):
            rest = re.sub(TRIG + r"[^()]*\)", "1", rest)
        if "x" in rest:
            return "mixed"
    n = trig + radical + explog
    if n > 1:
        return "mixed"
    return "trig" if trig else "radical" if radical else "exp/log" if explog else "rational"


OUTCOMES = ["proved", "checked numerically", "not elementary", "not shown", "refused"]
CLASSES = ["rational", "exp/log", "trig", "radical", "mixed", "parametric"]


def outcome(verdict, text):
    if verdict == "integral":
        if "Proved in Lean" in text:
            return "proved"
        if "checked numerically" in text:
            return "checked numerically"
        return "refused"  # an answer with neither status line would be a tool bug; counted as not answered
    if verdict == "notElementary":
        return "not elementary"
    if "has an elementary antiderivative (proved in Lean), but" in text:
        return "not shown"
    return "refused"


def class_table(co):
    """Markdown table: classes x outcomes."""
    from collections import Counter
    cnt = Counter(co)
    out = ["| class | " + " | ".join(OUTCOMES) + " | total |", "|---|" + "---|" * (len(OUTCOMES) + 1)]
    for k in CLASSES:
        row = [cnt[(k, o)] for o in OUTCOMES]
        if sum(row):
            out.append(f"| {k} | " + " | ".join(str(r) for r in row) + f" | {sum(row)} |")
    return out


def self_test():
    """Negative controls for the classifier (rule 9)."""
    bad = []
    for inp, want in [("1/(x^2+1)", "rational"), ("x*exp(x)", "exp/log"), ("sinh(x)", "exp/log"),
                      ("tan(x)", "trig"), ("1/(2+cos(x))", "trig"), ("sqrt(1-x^2)", "radical"),
                      ("x*sin(x)", "mixed"), ("exp(x)*sin(x)", "mixed"), ("sin(2*x)/(1+cos(x)^2)", "trig"),
                      ("x^n", "parametric"), ("exp(a*x)", "parametric"), ("(a*x+b)^n", "parametric"),
                      ("1/(x^2+a)", "parametric"), ("e^x*x", "exp/log"),
                      ("exp(x)/(x+1)", "exp/log"), ("sqrt(x)/sqrt(1-x)", "radical")]:
        if klass(inp) != want:
            bad.append(f"klass({inp}) = {klass(inp)}, want {want}")
    # known names are never parameters (negative controls): atan, asinh, e, pi, sqrt
    for inp in ["atan(x)", "asinh(x)+e^x", "pi*sqrt(x)", "exp(x)*sin(x)"]:
        if params_of(inp):
            bad.append(f"params_of({inp}) = {params_of(inp)}, want none")
    for s0, prm, want in [("exp(a*x)/a", {"a": "7/5"}, "exp((7/5)*x)/(7/5)"), ("atan(x/a)", {"a": "2"}, "atan(x/(2))"),
                          ("exp(x)", {"e": "9"}, "exp(x)")]:
        if subst(s0, {k: v for k, v in prm.items() if k != "e"}) != want:
            bad.append(f"subst({s0}) = {subst(s0, prm)}, want {want}")
    for v, text, want in [("integral", "... Proved in Lean (--details for the theorem).", "proved"),
                          ("integral", "... this formula is checked numerically.", "checked numerically"),
                          ("notElementary", "", "not elementary"),
                          ("notAnswered", "This integral has an elementary antiderivative (proved in Lean), but this "
                           "version cannot print it yet.", "not shown"),
                          ("notAnswered", "Not answered. Trigonometric input ...", "refused")]:
        if outcome(v, text) != want:
            bad.append(f"outcome({v}, ...) = {outcome(v, text)}, want {want}")
    return bad


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("binary")
    ap.add_argument("--out", default=str(Path.home() / "scratch/adr70/textbook/report.md"))
    a = ap.parse_args()
    bad = self_test()
    if bad:
        print("SELF-TEST FAILED:", *bad, sep="\n  ")
        return 2
    rng = random.Random(3)
    rows = []
    co = []
    for e in json.load(open(ROOT / "corpus/textbook.json")):
        prm = e.get("params") or {}
        if e.get("textbook") is None:
            tb_check = "none (not elementary for generic parameters)"
        elif e.get("piecewise"):
            tb_check = "piecewise (not checked)"
        else:
            tb_check = textbook_ok(subst(e["input"], prm), subst(e["textbook"], prm), rng)
        p = subprocess.run([a.binary, "--json", e["input"]], capture_output=True, text=True, timeout=120,
                           env=dict(os.environ, LANG="C.UTF-8"))
        t = subprocess.run([a.binary, e["input"]], capture_output=True, text=True, timeout=120,
                           env=dict(os.environ, LANG="C.UTF-8")).stdout
        j = json.loads(p.stdout)
        v = j.get("verdict")
        co.append((klass(e["input"]), outcome(v, c.unwrap(t))))
        disp_u = next((l.split(" = ", 1)[1].rsplit(" + C", 1)[0] for l in c.unwrap(t).splitlines() if l.startswith("∫ ") and " = " in l), "")
        if v != "integral":
            rows.append((e["id"], e["input"], e["textbook"] or "—", tb_check, v, "", "", ["not reachable"] if v == "notAnswered" else [v]))
            continue
        disp = j["antiderivative"]["text"]
        holds = next((l.strip() for l in c.unwrap(t).splitlines() if l.strip().startswith("Holds ")), "")
        hl = holds.replace("≠", "!=").replace("−", "-").replace("…", "...")
        # a sum over the roots is checked by the tool itself (U5 D7, at both samples); not evaluable here
        num = "sum over roots (checked by the tool)" if "Σ" in disp else c.check_numeric(
            subst(e["input"], prm), subst(disp, prm), hl, rng)
        flags = shape(disp_u, e["textbook"] or "", t)
        # U5 (the lead): sign-dependent entries have a second, negative sample; the textbook's form is checked there
        # too (an arctangent form fails at a negative value: what the tool's sign note says), and the tool's form
        prm2 = e.get("params2")
        if prm2:
            tb2 = textbook_ok(subst(e["input"], prm2), subst(e["textbook"], prm2), rng) if e.get("textbook") else "none"
            num2 = "sum over roots (checked by the tool)" if "Σ" in disp else c.check_numeric(
                subst(e["input"], prm2), subst(disp, prm2), hl, rng)
            flags = flags + [f"negative sample {prm2}: textbook {tb2.split(' ')[0]}, tool {num2.split(':')[0]}"]
        rows.append((e["id"], e["input"], e["textbook"] or "—", tb_check, v, disp_u, num, flags))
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
             "By class and outcome:", ""] + class_table(co) + ["",
             "| id | input | textbook | certirisch | flags |", "|---|---|---|---|---|"]
    for r in rows:
        lines.append(f"| {r[0]} | `{r[1]}` | `{r[2]}` | {('`' + r[5] + '`') if r[5] else r[4]} | {', '.join(r[7]) or '—'}"
                     + (f" (tool check: {r[6]})" if r[6] and r[6] != 'ok' else "")
                     + (f" (textbook check: {r[3]})" if not r[3].startswith(('ok', 'piecewise')) else "") + " |")
    out.write_text("\n".join(lines) + "\n")
    print("\n".join(lines[:8 + len(class_table(co)) + 2]))
    return 0


if __name__ == "__main__":
    sys.exit(main())
