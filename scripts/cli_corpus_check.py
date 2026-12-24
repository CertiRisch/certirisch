#!/usr/bin/env python3
"""ADR 0070: the certirisch CLI over the corpora it reaches, mechanically checked (untrusted side check).

For every input (the exp/log expression corpus, the rational corpus, the constant-field corpus), the binary is run
three ways: --json, the default text (UTF-8), and the ASCII fallback (LANG=C). Then:

1. Numerical re-verification. For an `integral` answer, the displayed antiderivative (log|u| read as log(Abs(u)))
   is differentiated numerically with mpmath (40 digits) at random points inside its "Holds for" domain, and
   compared with the integrand there (relative 1e-20, with an absolute floor). Points come from rejection sampling
   on the parsed "Holds for" clauses; each must also be a point where the integrand is real and finite (else the
   "Holds for" line is too permissive: a failure). Answers with a compact sum over roots are counted as skipped.
2. Lints:
   - jargon and development references in the default text (ADR, stage names, file names, internal words);
   - always-true conditions in "Holds for" (a clause `u ≠ 0` or `u > 0` that held at every grid point);
   - separators (a ';' in "Holds for"; clauses are joined with ' and ');
   - exit codes (0 integral, 1 notElementary, 2 notAnswered; the same in every mode) against the JSON verdict;
   - "Read as" fidelity: the ASCII "Read as" text parsed by SymPy agrees numerically with the input.

Negative controls (run first, with --controls-only to run them alone): a wrong antiderivative is rejected by the
numerical check, a forged "Holds for" that admits points outside the domain is caught, a jargon line and a ';'
separator are flagged, and a mismatched "Read as" is flagged.

Usage: cli_corpus_check.py BINARY [--jobs N] [--limit SECS] [--out DIR] [--only ID...] [--controls-only]
Writes DIR/results.json (every input's outputs and checks) and DIR/summary.md. Exit 0 when nothing failed.
"""
import argparse
import concurrent.futures as cf
import json
import os
import random
import re
import subprocess
import sys
from pathlib import Path

import mpmath as mp
import sympy as sp

ROOT = Path(__file__).resolve().parent.parent
X = sp.Symbol("x")
mp.mp.dps = 40

JARGON = [r"\bADR\b", r"\bstage U\d", r"\bU\d+\b", r"\.lean\b", r"\btower\b", r"\bcertificate\b",
          r"\brealization\b", r"\broute\b", r"\bobligation", r"integrateExpr", r"integrateC", r"\bRisch\.",
          r"\breport\b", r"\brefused\b"]


def inputs():
    out = []
    for e in json.load(open(ROOT / "corpus/explog_expr_results.json")):
        ex = (e.get("res") or {}).get("expr")
        if ex:
            out.append((e["id"], ex))
    for e in json.load(open(ROOT / "corpus/rational.json")):
        num = " + ".join(f"({c})*x^{i}" for i, c in enumerate(e["num"]) if c != "0") or "0"
        den = " + ".join(f"({c})*x^{i}" for i, c in enumerate(e["den"]) if c != "0")
        out.append((e["id"], f"({num})/({den})"))
    try:
        for e in json.load(open(ROOT / "corpus/const_entries.json")):
            f = e.get("f") or e.get("expr") or e.get("f_sympy")
            if isinstance(f, str):
                out.append((e.get("id", f), f))
    except (OSError, ValueError):
        pass
    return out


def run(binary, expr, limit):
    res = {}
    for mode, args, env in [("json", ["--json"], {"LANG": "C.UTF-8"}), ("text", [], {"LANG": "C.UTF-8"}),
                            ("ascii", [], {"LANG": "C", "LC_ALL": "C"})]:
        try:
            p = subprocess.run([binary] + args + [expr], capture_output=True, text=True, timeout=limit,
                               env=dict(os.environ, **env))
            res[mode] = {"rc": p.returncode, "out": p.stdout, "err": p.stderr}
        except subprocess.TimeoutExpired:
            res[mode] = {"rc": "timeout", "out": "", "err": ""}
    return res


RAT = sp.Function("RAT")


def lam(e):
    """`lambdify` to mpmath with exact rationals (plain lambdify prints 1/6 as a double, which caps the accuracy
    near 1e-15 whatever mpmath's precision)."""
    # evaluate the parse first (an unevaluated `9/7` would print as a Python float division), then make the
    # rationals exact. Evaluate the tree itself (`doit`), never its printed text: `str` of an unevaluated
    # `(cos(x/2)**(-1))**(-1)` is `1/1/cos(x/2)`, which reads back as `1/cos(x/2)` (the lead, 2026-12-23)
    e = e.doit() if isinstance(e, sp.Basic) else sp.sympify(e, locals={"x": X, "E": sp.E})
    e = e.replace(lambda a: a.is_Rational and not a.is_Integer, lambda a: RAT(a.p, a.q))
    return sp.lambdify(X, e, modules=[{"RAT": lambda p, q: mp.mpf(int(p)) / int(q)}, "mpmath"])


def to_sympy(s):
    """The tool's ASCII math text as SymPy (no simplification)."""
    # the display's Unicode (U4's trig answers come as display text): − · π ⌊…⌋ ² ³ √
    for a, b in (("−", "-"), ("·", "*"), ("π", "pi"), ("⌊", "floor("), ("⌋", ")"), ("²", "^2"), ("³", "^3")):
        s = s.replace(a, b)
    s = re.sub(r"√(\d+)", r"sqrt(\1)", s).replace("√(", "sqrt(")
    t = s.replace("^", "**")
    t = re.sub(r"log\|([^|]*)\|", r"log(Abs(\1))", t)
    t = re.sub(r"(\d)([a-zA-Z(])", r"\1*\2", t)  # 2x, 2(…) from the display
    return sp.sympify(t, locals={"x": X, "e": sp.E, "E": sp.E, "arctan": sp.atan, "sqrt": sp.sqrt, "pi": sp.pi,
                                   "floor": sp.floor}, evaluate=False)


def num(v):
    v = v.strip().replace("...", "").replace("\u2026", "").rstrip(".")
    return mp.mpf(v) if "." in v else mp.mpf(sp.Rational(v))


def holds_clauses(sentence):
    """The "Holds" line -> predicates on a real mp number. None if it cannot be read. Forms: "Holds for every real
    x."; "Holds on I1, on I2, and on I3 (…)." with intervals "x < a", "a < x < b", "x > b"; "Holds for x != p, q:
    on each interval …"; "Holds for C1 and C2 (…)." with clauses as below."""
    s = sentence.strip()
    if not s or s == "Holds for every real x.":
        return []
    if not s.endswith("."):
        return None
    s = s[:-1]
    s = re.sub(r"\s*\([^()]*(\([^()]*\)[^()]*)*\)$", "", s)  # the trailing parenthetical
    # U4/U4b interval answers: "Holds on each interval where [tan(y), ]the integrand and the formula are defined"
    m = re.fullmatch(r"Holds on each interval where (?:tan\((.*?)\), )?the integrand and the formula are defined", s)
    if m:
        if m.group(1) is None:
            return [("defined", s, lambda t: True)]
        try:
            y = lam(to_sympy(m.group(1)))
        except Exception:
            return None
        return [("defined", s, lambda t, y=y: abs(mp.cos(y(t))) > 1e-3)]
    if s.startswith("Holds on "):
        ivs = re.split(r",? and on |, on ", s[len("Holds on "):])
        bounds = []
        for iv in ivs:
            iv = iv.strip()
            m = re.fullmatch(r"x < (\S+)", iv)
            if m:
                bounds.append((None, num(m.group(1)))); continue
            m = re.fullmatch(r"x > (\S+)", iv)
            if m:
                bounds.append((num(m.group(1)), None)); continue
            m = re.fullmatch(r"(\S+) < x < (\S+)", iv)
            if m:
                bounds.append((num(m.group(1)), num(m.group(2)))); continue
            return None
        def inside(t, bounds=bounds):
            return any((lo is None or t > lo + 1e-6) and (hi is None or t < hi - 1e-6) for lo, hi in bounds)
        return [("intervals", s, inside)]
    if not s.startswith("Holds for "):
        return None
    body = s[len("Holds for "):]
    m = re.fullmatch(r"x != ([^:]*): on each interval between these points", body)
    if m:
        pts = [num(v) for v in m.group(1).split(",")]
        return [("points", body, lambda t, pts=pts: all(abs(t - p) > 1e-3 for p in pts))]
    preds = []
    for cl in body.split(" and "):
        cl = cl.strip()
        m = re.fullmatch(r"x (>|<) (-?[\d/]+)", cl)
        if m:
            c = sp.Rational(m.group(2))
            preds.append(("half", cl, (lambda op, c: lambda t: t > c if op == ">" else t < c)(m.group(1), c)))
            continue
        m = re.fullmatch(r"x != (.*)", cl)
        if m:
            body2 = re.sub(r"\((a root|roots) of [^)]*\)", "", m.group(1))
            pts = [num(v) for v in body2.split(",") if v.strip()]
            preds.append(("points", cl, (lambda pts: lambda t: all(abs(t - p) > 1e-3 for p in pts))(pts)))
            continue
        m = re.fullmatch(r"(.*) (!=|>) 0", cl)
        if m:
            try:
                u = lam(to_sympy(m.group(1)))
            except Exception:
                return None
            op = m.group(2)

            def pr(t, u=u, op=op):
                try:
                    v = u(t)
                except Exception:
                    return False
                if isinstance(v, mp.mpc):
                    return False
                return v > 0 if op == ">" else abs(v) > 1e-12
            preds.append(("expr", cl, pr))
            continue
        return None
    return preds


def realval(fn, t):
    try:
        v = fn(t)
    except Exception:
        return None
    if isinstance(v, mp.mpc):
        if abs(v.imag) > mp.mpf(10) ** -30:
            return None
        v = v.real
    if not mp.isfinite(v):
        return None
    return v


def check_numeric(expr, display, holds, rng, n=6):
    """'ok', 'skip: …' or 'FAIL: …'."""
    if "Σ" in display or "sum[" in display or "sum over the roots" in display:
        return "skip: compact root sum"
    try:
        f = lam(to_sympy(expr))
        F = lam(to_sympy(display))
    except Exception as e:
        return f"skip: not parsed ({type(e).__name__})"
    preds = holds_clauses(holds)
    if preds is None:
        return "FAIL: Holds-for line not readable: " + holds
    tried = good = 0
    while good < n and tried < 4000:
        tried += 1
        t = mp.mpf(rng.uniform(-6, 6) if tried % 2 else rng.uniform(-2, 2))
        if not all(p(t) for _, _, p in preds):
            continue
        fv = realval(f, t)
        if fv is not None and abs(fv) > mp.mpf(10) ** 30:
            continue  # too large to differentiate numerically at this precision
        defined_only = any(k == "defined" for k, _, _ in preds)
        if defined_only and (fv is None or realval(F, t) is None):
            continue  # "on each interval where the integrand and the formula are defined": skip undefined points
        if fv is None:
            return f"FAIL: Holds for admits x = {mp.nstr(t, 8)}, where the integrand is not real/finite"
        try:
            dv = mp.diff(lambda s: F(s), t)
        except Exception:
            continue
        if isinstance(dv, mp.mpc):
            if abs(dv.imag) > mp.mpf(10) ** -20:
                return f"FAIL: derivative not real at x = {mp.nstr(t, 8)}"
            dv = dv.real
        if abs(dv - fv) > mp.mpf(10) ** -25 * max(1, abs(fv)):
            return f"FAIL: F'(x) = {mp.nstr(dv, 12)} but f(x) = {mp.nstr(fv, 12)} at x = {mp.nstr(t, 10)}"
        good += 1
    return "ok" if good else "skip: no sample point found in the domain"


def always_true(holds):
    """Clauses `u != 0` / `u > 0` that hold everywhere u is defined on a dense grid: u keeps one sign (for `!= 0`)
    or stays positive (for `> 0`), never near 0 (candidates for 'always true')."""
    flagged = []
    s = holds.strip()
    if not s.startswith("Holds for ") or s == "Holds for every real x.":
        return flagged
    for cl in s[len("Holds for "):-1].split(" and "):
        m = re.fullmatch(r"(.*) (!=|>) 0", cl.strip())
        if not m or m.group(1).strip() == "x":
            continue
        try:
            u = lam(to_sympy(m.group(1)))
        except Exception:
            continue
        vals = [realval(u, mp.mpf(-20) + mp.mpf(i) / 50) for i in range(2001)]
        vals = [v for v in vals if v is not None]
        if not vals:
            continue
        pos = all(v > 1e-9 for v in vals)
        neg = all(v < -1e-9 for v in vals)
        if pos or (m.group(2) == "!=" and neg):
            flagged.append(cl.strip())
    return flagged


def ended(line):
    """A line ends a sentence: it ends with '.', but not with a bare ellipsis ('1.0762...' or '1.0762…')."""
    t = line.rstrip()
    if t.endswith("…") or (t.endswith("...") and not t.endswith("....")):
        return False
    return t.endswith(".")


def unwrap(text):
    """Undo the tool's wrapping (ADR 0070, 2026-12-16): formula continuation lines (indented 4 or more) join the
    formula line; a 2-space note line joins the previous note line unless that one ended a sentence ('.')."""
    out = []
    for l in text.splitlines():
        if out and out[-1].startswith("∫") and l.startswith("    ") and l.strip():
            out[-1] += " " + l.strip()
        elif (out and l.startswith("  ") and not l.startswith("   ") and out[-1].startswith("  ")
              and not out[-1].startswith("   ") and not ended(out[-1]) and l.strip()):
            out[-1] += " " + l.strip()
        else:
            out.append(l)
    return "\n".join(out) + ("\n" if text.endswith("\n") else "")


def line(text, prefix):
    for l in text.splitlines():
        if l.startswith(prefix):
            return l[len(prefix):].strip()
    return None


def check_one(binary, ident, expr, limit, seed):
    rng = random.Random(seed)
    r = run(binary, expr, limit)
    rec = {"id": ident, "input": expr, "runs": r, "fails": [], "lints": [], "numeric": None}
    if r["json"]["rc"] == "timeout":
        rec["verdict"] = "timeout"
        return rec
    try:
        j = json.loads(r["json"]["out"])
    except ValueError:
        rec["fails"].append("JSON not readable")
        return rec
    v = j.get("verdict")
    rec["verdict"] = v
    # exit codes
    want = {"integral": 0, "notElementary": 1}.get(v, 2)
    for mode in ("json", "text", "ascii"):
        if r[mode]["rc"] != want:
            rec["fails"].append(f"exit code {r[mode]['rc']} for {v} ({mode})")
    text, ascii_ = unwrap(r["text"]["out"]), unwrap(r["ascii"]["out"])
    # jargon in the default text
    for pat in JARGON:
        if re.search(pat, text):
            rec["lints"].append(f"jargon {pat}")
    if any(ord(c) > 127 for c in ascii_):
        rec["fails"].append("non-ASCII byte in the ASCII fallback")
    holds_a = next((l.strip() for l in ascii_.splitlines() if l.strip().startswith("Holds ")), "")
    if ";" in re.sub(r"\([^()]*\)", "", holds_a):
        rec["lints"].append("separator ';' in Holds for")
    # Read as fidelity
    ra = line(ascii_, "Read as:")
    if ra is not None and v in ("integral", "notElementary"):
        ra = re.sub(r"\s{3}\(.*\)$", "", ra)
        try:
            f0 = lam(to_sympy(expr))
            f1 = lam(to_sympy(ra))
            for _ in range(5):
                t = mp.mpf(rng.uniform(0.1, 3))
                a, b = realval(f0, t), realval(f1, t)
                if a is not None and b is not None and abs(a - b) > mp.mpf(10) ** -25 * max(1, abs(a)):
                    rec["fails"].append(f"Read as differs from the input at x = {mp.nstr(t, 8)}")
                    break
        except Exception as e:
            rec["lints"].append(f"Read as not parsed by SymPy ({type(e).__name__})")
    if v == "integral":
        disp = j.get("antiderivative", {}).get("text", "")
        rec["numeric"] = check_numeric(expr, disp, holds_a, rng)
        if rec["numeric"].startswith("FAIL"):
            rec["fails"].append(rec["numeric"])
        for cl in always_true(holds_a):
            rec["lints"].append(f"possibly always true: {cl}")
    return rec


def controls():
    """Negative controls: each must be caught."""
    rng = random.Random(1)
    bad = []
    if not check_numeric("x*exp(x)", "x*exp(x)", "", rng).startswith("FAIL"):
        bad.append("a wrong antiderivative passed the numerical check")
    if check_numeric("x*exp(x)", "(x - 1)*exp(x)", "", rng) != "ok":
        bad.append("a right antiderivative failed the numerical check (honest control)")
    if not check_numeric("log(x)", "x*log(x) - x", "Holds for every real x.", rng).startswith("FAIL"):
        bad.append("a Holds-for line admitting x < 0 for log(x) was not caught")
    if check_numeric("log(x)", "x*log(x) - x", "Holds on x > 0.", rng) != "ok":
        bad.append("an honest Holds line failed (honest control)")
    if not check_numeric("1/x", "log(Abs(x))", "Holds on x < -1 and on x > 1 (C may differ on each).", rng) == "ok":
        bad.append("an interval-form Holds line was not read")
    wrapped = ("∫ f dx = a + b\n           + c + C\n\n  Holds on x < -1.4142..., on -1.4142... < x < 1.4142...,\n"
               "  and on x > 1.4142... (C may differ).\n  Next note.\n")
    if unwrap(wrapped) != ("∫ f dx = a + b + c + C\n\n  Holds on x < -1.4142..., on -1.4142... < x < 1.4142..., and on x > "
                           "1.4142... (C may differ).\n  Next note.\n"):
        bad.append("unwrap did not rejoin a wrapped answer and Holds line")
    if unwrap("  Holds on x < 1.0762... and on\n  x > 1.0762....\n") != "  Holds on x < 1.0762... and on x > 1.0762....\n":
        bad.append("unwrap stopped at an ellipsis inside a wrapped Holds line")
    if unwrap("  Holds on x < 1.0762...\n  and on x > 2.\n") != "  Holds on x < 1.0762... and on x > 2.\n":
        bad.append("unwrap stopped at a line ending in an ellipsis")
    if unwrap("  One note.\n  Another note.\n") != "  One note.\n  Another note.\n":
        bad.append("unwrap joined two separate notes (control)")
    hd = "Holds on each interval where the integrand and the formula are defined (C may differ on each)."
    if check_numeric("tan(x)", "-log|cos(x)|", hd, rng) != "ok":
        bad.append("an interval-where-defined Holds line failed (honest control)")
    if not check_numeric("tan(x)", "log|cos(x)|", hd, rng).startswith("FAIL"):
        bad.append("a wrong sign under an interval-where-defined Holds line passed")
    ht = ("Holds on each interval where tan(x/2), the integrand and the formula are defined (C may differ on "
          "each).")
    if check_numeric("1/sin(x)", "log|tan(x/2)|", ht, rng) != "ok":
        bad.append("an interval Holds line naming tan(x/2) failed (honest control)")
    if holds_clauses("Holds on each interval where banana, the integrand and the formula are defined.") is not None:
        bad.append("an unreadable interval Holds line was accepted")
    if holds_clauses("Holds on x < 0 and on banana.") is not None:
        bad.append("an unreadable Holds line was accepted")
    if not always_true("Holds for x^2 + 1 != 0."):
        bad.append("an always-true clause was not flagged")
    if always_true("Holds for x^2 - 2 != 0."):
        bad.append("a genuine clause was flagged as always true")
    # the parse is evaluated as a tree, not re-read from its printed text (1/(cos(x/2)^(-1)) printed as 1/1/cos(x/2))
    if check_numeric("1/((cos((1/2)*x))^(-1))", "2·sin(x/2)", "Holds for every real x.", rng) != "ok":
        bad.append("a nested reciprocal power was misread (honest control)")
    if not check_numeric("1/((cos((1/2)*x))^(-1))", "2·log|sec(x/2) + tan(x/2)|", hd, rng).startswith("FAIL"):
        bad.append("the antiderivative of 1/cos(x/2) passed for its reciprocal (the old misreading)")
    if not any(re.search(p, "route integrateExpr (ADR 0008)") for p in JARGON):
        bad.append("a jargon line was not flagged")
    return bad


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("binary")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--limit", type=float, default=120)
    ap.add_argument("--out", default=str(Path.home() / "scratch/adr70/cli-corpus"))
    ap.add_argument("--only", nargs="*")
    ap.add_argument("--controls-only", action="store_true")
    a = ap.parse_args()
    bad = controls()
    for b in bad:
        print("CONTROL FAILED:", b)
    print("controls:", "all caught" if not bad else f"{len(bad)} failed")
    if bad:
        return 2
    if a.controls_only:
        return 0
    items = inputs()
    if a.only:
        items = [i for i in items if i[0] in a.only]
    binary = os.path.abspath(a.binary)
    recs = []
    # Processes, not threads: mpmath's working precision is global and mp.diff changes it temporarily, so threads
    # sharing it raced (R-log-575 failed once with F' = -1.96e57; ADR 0070 §14.8-14.9).
    with cf.ProcessPoolExecutor(a.jobs) as ex:
        futs = [ex.submit(check_one, binary, i, e, a.limit, k) for k, (i, e) in enumerate(items)]
        for f in cf.as_completed(futs):
            recs.append(f.result())
    recs.sort(key=lambda r: r["id"])
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    json.dump(recs, open(out / "results.json", "w"), indent=1, ensure_ascii=False)
    from collections import Counter
    verd = Counter(r.get("verdict") for r in recs)
    num = Counter((r["numeric"] or "n/a").split(":")[0] for r in recs if r.get("verdict") == "integral")
    lint = Counter(l.split(":")[0] for r in recs for l in r["lints"])
    fails = [r for r in recs if r["fails"]]
    lines = [f"# CLI corpus check ({len(recs)} inputs)", "", f"verdicts: {dict(verd)}",
             f"numerical re-verification of integral answers: {dict(num)}", f"lints: {dict(lint)}",
             f"inputs with failures: {len(fails)}", ""]
    for r in fails:
        lines.append(f"- {r['id']} `{r['input']}`: " + "; ".join(r["fails"]))
    lines.append("")
    lines.append("## Lints")
    for r in recs:
        if r["lints"]:
            lines.append(f"- {r['id']} `{r['input']}`: " + "; ".join(r["lints"]))
    (out / "summary.md").write_text("\n".join(lines) + "\n")
    print("\n".join(lines[:8]))
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
