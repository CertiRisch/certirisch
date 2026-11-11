"""UNTRUSTED triage of Rubi's trigonometric test files (section 4) for planning (lead, 2026-11-11).

Usage:
    ~/venvs/risch/bin/python -I notes/research/rubi-trig-triage.py sources/rubi-trig [--json OUT]
        [--jobs N] [--timeout S]
    ~/venvs/risch/bin/python -I notes/research/rubi-trig-triage.py --selftest

Input: the 77 files of "4 Trig functions" of Rubi's test suite (MIT; sources/rubi-trig/,
sources/SOURCES.md). The files are untrusted data: parsed with sympy.parsing.mathematica, never
run. Not a checker and not trusted: nothing here is a proof, only planning counts.

Entries: every line {f, x, steps, F} whose integrand f and antiderivative F have no symbol but x
(parameter-free, as in scripts/make_expcorpus.py and notes/research/adr11-rubi-alg-triage.py).
Each is put in the first class that applies:

  no result        Rubi's antiderivative is 0 or contains Unintegrable/CannotIntegrate (Rubi
                   gave no result; scripts/make_expcorpus.py).
  radicals         the integrand has a non-integer power of an x-dependent base (sqrt(sin x),
                   x^(1/2), ...), or an inverse trig function with no exp/log form without
                   radicals (asin, acos, asec, acsc): the mixed case, out of scope.
  not exp/log      the integrand has a function outside exp, log, sin, cos, tan, cot, sec, csc,
                   atan, atanh, acot, acoth (e.g. a special function, Abs, a hyperbolic
                   function is accepted through exp).
  constants        the integrand has a constant outside Q(i) (sqrt(2), pi, ...; pi inside a
                   trig argument gives roots of unity, e.g. e^{i pi/6}, an algebraic K). Since every
                   trig integrand needs i (sin a = (e^{ia} - e^{-ia})/(2i)), the only quadratic
                   constant field is Q(i): sqrt(d) with i gives Q(i, sqrt d), degree 4.
  full M2          Rubi's antiderivative uses a special function (presumed notElementary):
                   ADR 0018's F1 (full M2 over K), no algebraic step in the integrand.
  M2-I reach       Rubi's antiderivative is elementary and ADR 0018's producer
                   (scripts/trig_frontend.py: from_sympy and check, the prototype's rewriting
                   with combined log parts) finds a certificate: exact D(G) = e in its tower,
                   the numeric check, no log relation flagged, and e equal to Rubi's integrand
                   numerically. Not run in Lean.
  elementary, no certificate   Rubi elementary, but the producer refuses Rubi's antiderivative
                   as written; sub-reason recorded (constants outside Q(i) in G, radicals in G,
                   a log relation flagged, exact or numeric check failed, no rewriting, time).

Negative controls (--selftest): one hand-made line per class, plus forged antiderivatives
(Rubi's G doubled, G = 0) that must not land in "M2-I reach".
"""

import json
import multiprocessing as mpr
import re
import signal
import sys
from collections import Counter, defaultdict
from pathlib import Path

import sympy as sp
from sympy.parsing.mathematica import parse_mathematica

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from make_expcorpus import split_top  # noqa: E402
import trig_frontend as tf  # noqa: E402

x = tf.x
EXPLOG = (sp.exp, sp.log, sp.sin, sp.cos, sp.tan, sp.cot, sp.sec, sp.csc, sp.atan, sp.atanh,
          sp.acot, sp.acoth, sp.sinh, sp.cosh, sp.tanh, sp.coth, sp.sech, sp.csch)
RADICAL_FNS = (sp.asin, sp.acos, sp.asec, sp.acsc, sp.asinh, sp.acosh, sp.asech, sp.acsch)
ELEM_NAMES = {"exp", "log", "sin", "cos", "tan", "cot", "sec", "csc", "atan", "atanh", "acot",
              "acoth", "sinh", "cosh", "tanh", "coth", "sech", "csch", "asin", "acos", "asec",
              "acsc", "asinh", "acosh", "asech", "acsch", "Abs"}


NO_RESULT = {"Unintegrable", "CannotIntegrate", "Int", "Integrate"}


class Timeout(Exception):
    pass


def _alarm(*_):
    raise Timeout()


def has_x_radical(e):
    return any(isinstance(p, sp.Pow) and not p.exp.is_Integer and p.base.has(x)
               for p in e.atoms(sp.Pow)) or bool(e.atoms(*RADICAL_FNS))


def bad_constants(e):
    """Constants of e outside Q(i): surds and number symbols (pi, E as a constant, ...)."""
    out = set()
    for p in e.atoms(sp.Pow):
        if not p.has(x) and not p.exp.is_Integer:
            out.add(sp.sstr(p))
    for s in e.atoms(sp.NumberSymbol):
        out.add(sp.sstr(s))
    return sorted(out)


def rewrite_hyp(e):
    """sinh etc. through exp (the producer rewrites only trig and atan/atanh)."""
    return e.rewrite(sp.exp) if e.atoms(sp.sinh, sp.cosh, sp.tanh, sp.coth, sp.sech, sp.csch) \
        else e


def acot_rw(e):
    return e.replace(sp.acot, lambda z: sp.atan(1 / z)).replace(sp.acoth, lambda z: sp.atanh(1 / z))


def classify(fs, Fs, timeout=60):
    f, F = parse_mathematica(fs), parse_mathematica(Fs)
    if F == 0 or any(type(g).__name__ in NO_RESULT for g in F.atoms(sp.Function)):
        return "no result", {}
    if has_x_radical(f):
        return "radicals", {}
    funcs = {type(g) for g in f.atoms(sp.Function)}
    if any(not issubclass(t, EXPLOG) for t in funcs):
        return "not exp/log", {"fns": sorted(t.__name__ for t in funcs if not issubclass(t, EXPLOG))}
    bc = bad_constants(f)
    if bc:
        return "constants", {"consts": bc}
    special = sorted({type(g).__name__ for g in F.atoms(sp.Function)} - ELEM_NAMES)
    if special:
        return "full M2", {"special": special}
    # elementary: the producer's certificate
    if has_x_radical(F):
        return "elementary, no certificate", {"why": "radicals in G"}
    bG = bad_constants(F)
    if bG:
        return "elementary, no certificate", {"why": "constants outside Q(i) in G", "consts": bG}
    old = signal.signal(signal.SIGALRM, _alarm)
    signal.alarm(timeout)
    try:
        f1, F1 = acot_rw(rewrite_hyp(f)), acot_rw(rewrite_hyp(F))
        e, G = tf.from_sympy(f1), tf.from_sympy(F1)
        res = tf.check(e, G)
        ef = tf.numeric_vs_sympy(e, f)
    except tf.Reject as ex:
        return "elementary, no certificate", {"why": "producer: " + re.sub(r"\d+", "N", str(ex))[:60]}
    except Timeout:
        return "elementary, no certificate", {"why": f"time > {timeout} s"}
    except Exception as ex:  # noqa: BLE001
        return "elementary, no certificate", {"why": f"error {type(ex).__name__}"}
    finally:
        signal.alarm(0)
        signal.signal(signal.SIGALRM, old)
    if res["flagged"]:
        return "elementary, no certificate", {"why": "log relation flagged"}
    if not res["exact_ok"]:
        return "elementary, no certificate", {"why": "exact check fails" +
                                              (": " + res["reject"][:40] if "reject" in res else "")}
    if not res["numeric_ok"] or not ef < 1e-15:
        return "elementary, no certificate", {"why": "numeric check fails"}
    return "M2-I reach", {"size": tf.size(e) + tf.size(G)}


def entries(rubi_dir):
    for path in sorted(Path(rubi_dir).glob("*.m")):
        for lineno, ln in enumerate(open(path, encoding="utf-8"), start=1):
            ln = ln.strip()
            if not (ln.startswith("{") and ln.endswith("}")):
                continue
            p = split_top(ln)
            if len(p) != 4 or p[1] != "x":
                continue
            yield path.name, lineno, p[0], p[3]


def is_param_free(fs, Fs):
    try:
        f, F = parse_mathematica(fs), parse_mathematica(Fs)
    except Exception:  # noqa: BLE001
        return None
    return f.free_symbols <= {x} and F.free_symbols <= {x} and f.has(x)


def work(args):
    fname, lineno, fs, Fs, timeout = args
    pf = is_param_free(fs, Fs)
    if pf is None:
        return fname, lineno, fs, "parse error", {}
    if not pf:
        return fname, lineno, fs, None, {}
    try:
        k, d = classify(fs, Fs, timeout)
    except Exception as ex:  # noqa: BLE001
        k, d = "parse error", {"err": type(ex).__name__}
    return fname, lineno, fs, k, d


CLASSES = ["M2-I reach", "elementary, no certificate", "constants", "full M2", "radicals",
           "not exp/log", "no result"]


def selftest():
    cases = [
        ("Cos[x]*Log[Sin[x]]", "-Sin[x] + Log[Sin[x]]*Sin[x]", "M2-I reach"),
        ("Cot[x]*Log[Sin[x]]", "Log[Sin[x]]^2/2", "M2-I reach"),
        ("Sin[x]/x", "SinIntegral[x]", "full M2"),
        ("Sqrt[Sin[x]]", "2*EllipticE[(x - Pi/2)/2, 2]", "radicals"),
        ("ArcSin[x]", "Sqrt[1 - x^2] + x*ArcSin[x]", "radicals"),
        ("Sin[Sqrt[2]*x]", "-(Cos[Sqrt[2]*x]/Sqrt[2])", "constants"),
        ("Sin[x]^2*Gamma[x]", "0", "no result"),
        ("Sin[x]*Gamma[x]", "Gamma[x]", "not exp/log"),
        ("Sin[x]^x", "Unintegrable[Sin[x]^x, x]", "no result"),
        # forgeries: G doubled, G = 1 (nonzero e), G with sqrt(2) constants
        ("Cos[x]*Log[Sin[x]]", "2*(-Sin[x] + Log[Sin[x]]*Sin[x])", "elementary, no certificate"),
        ("Cos[x]", "1", "elementary, no certificate"),
        ("1/(2 + Sin[x])", "x + 1/Sqrt[3]", "elementary, no certificate"),
        # the log-relation flag (point 2): G + log(2 sin x) - log(sin x)
        ("Cos[x]*Log[Sin[x]]", "-Sin[x] + Log[Sin[x]]*Sin[x] + Log[2*Sin[x]] - Log[Sin[x]]",
         "elementary, no certificate"),
    ]
    bad = 0
    for fs, Fs, want in cases:
        got, d = classify(fs, Fs)
        ok = got == want
        bad += not ok
        print(("ok   " if ok else "FAIL ") + f"{fs} | {Fs}: {got} {d} (want {want})")
    print(f"selftest: {len(cases)} cases, {bad} failure(s)")
    return bad


def section(fname):
    return ".".join(fname.split()[0].split(".")[:2])


def main(argv):
    if argv[1:2] == ["--selftest"]:
        return 1 if selftest() else 0
    rubi_dir = argv[1]
    out_json = argv[argv.index("--json") + 1] if "--json" in argv else None
    jobs = int(argv[argv.index("--jobs") + 1]) if "--jobs" in argv else 4
    timeout = int(argv[argv.index("--timeout") + 1]) if "--timeout" in argv else 60
    todo = [(f, ln, fs, Fs, timeout) for f, ln, fs, Fs in entries(rubi_dir)]
    with mpr.Pool(jobs) as pool:
        res = pool.map(work, todo, chunksize=4)
    total = len(res)
    rows = [r for r in res if r[3] is not None]
    by = defaultdict(Counter)
    why = Counter()
    for fname, ln, fs, k, d in rows:
        by[section(fname)][k] += 1
        if k == "elementary, no certificate":
            why[d.get("why", "?")] += 1
    print(f"entries: {total}; parameter-free: {len(rows)}")
    cols = CLASSES + ["parse error"]
    print("| section | " + " | ".join(cols) + " | total |")
    print("|---" * (len(cols) + 2) + "|")
    tot = Counter()
    for s in sorted(by):
        tot.update(by[s])
        print(f"| {s} | " + " | ".join(str(by[s][c]) for c in cols) + f" | {sum(by[s].values())} |")
    print("| all | " + " | ".join(str(tot[c]) for c in cols) + f" | {sum(tot.values())} |")
    print("elementary, no certificate, by reason:")
    for w, n in why.most_common():
        print(f"  {n:5d}  {w}")
    if out_json:
        Path(out_json).write_text(json.dumps(
            [dict(file=f, line=ln, f=fs, kind=k, **d) for f, ln, fs, k, d in rows],
            indent=1, default=str))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
