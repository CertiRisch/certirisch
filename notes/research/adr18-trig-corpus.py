"""UNTRUSTED RESEARCH COMPUTATION (ADR 0018 scoping, number-field constants).

Not part of the Risch formalization, not a checker, not trusted. It rewrites
32 trigonometric Rubi entries (from ~/scratch/m2spike/trig33.txt; R-log-369 is
skipped as algebraic) into pure exp/log form over the constant field Q(i):

  sin a = (T^k - T^-k)/(2i), cos a = (T^k + T^-k)/2, with T = exp(i*a0), k = a/a0,
  tan/cot/sec/csc via sin/cos, atanh z = 1/2 log((1+z)/(1-z)),
  atan z = (i/2) log((i+z)/(i-z)), and real exponentials exp(b) = E^(b/u).

For the 21 Rubi-elementary entries it verifies G' = f for the rewritten
antiderivative (symbolically, with generator symbols and log atoms replaced by
symbols; and numerically with mpmath at 30 digits at 3 complex points), checks
that f_exp and G_exp agree with Rubi's f and G (f equal, G' equal), and reports
the log part of G_exp: its new log terms, their irreducible arguments over Q(i),
the residue field (field of the combined coefficients) and the argument field.

Deviations (by request): R-log-354 treats Log[E^Sin[x]] as sin x and uses
G = -csc x, since Rubi's antiderivative divides by Sin[x] - Log[E^Sin[x]] = 0.

Run: ~/venvs/risch/bin/python -I ~/scratch/adr18/trig_corpus.py
Outputs: trig_corpus.json and trig_corpus.md next to this script.
"""

import json
import os
import sys

import mpmath
import sympy as sp
from sympy.parsing.mathematica import parse_mathematica

HERE = os.path.dirname(os.path.abspath(__file__))
INPUT = os.path.expanduser("~/scratch/m2spike/trig33.txt")
x = sp.Symbol("x")
I = sp.I
mpmath.mp.dps = 30
POINTS = [mpmath.mpc("0.7", "0.1"), mpmath.mpc("1.3", "-0.2"), mpmath.mpc("2.1", "0.05")]

T = sp.Symbol("T")    # T = exp(I*a0)
E = sp.Symbol("E_")   # E = exp(u)

# generator specs: ('trig', symbol, a0) means symbol = exp(I*a0);
#                  ('exp', symbol, u)   means symbol = exp(u)
X1 = [("trig", T, x)]
X1E = [("trig", T, x), ("exp", E, x)]
GENS = {
    "R-exp-1097": [("trig", T, 7 * x**3), ("exp", E, 4 * x**3)],
    "R-exp-1124": X1E,
    "R-exp-1127": X1E,
    "R-exp-1130": [("trig", T, 3 * x + 4), ("exp", E, x)],
    "R-exp-1137": [("trig", T, sp.exp(x) - 1), ("exp", E, x)],
    "R-exp-1182": X1E,
    "R-log-282": [("trig", T, sp.log(x))],
    "R-log-531": [("trig", T, x * sp.log(x))],
    "R-log-605": X1E, "R-log-606": X1E, "R-log-607": X1E,
    "R-log-608": X1E, "R-log-609": X1E,
}
ELEMENTARY = ["R-exp-1097", "R-exp-1124", "R-exp-1127", "R-exp-1130", "R-exp-1137",
              "R-exp-1182", "R-log-282", "R-log-320", "R-log-531", "R-log-352",
              "R-log-354", "R-log-355", "R-log-356", "R-log-357", "R-log-359",
              "R-log-362", "R-log-363", "R-log-364", "R-log-366", "R-log-368",
              "R-log-370"]
SPECIAL = ["R-log-367", "R-log-598", "R-log-599", "R-log-600", "R-log-601", "R-log-602",
           "R-log-605", "R-log-606", "R-log-607", "R-log-608", "R-log-609"]


class Log(sp.Function):
    """Unevaluated natural log: keeps log(sin x) etc. as one log of its argument
    (sympy's log would split off positive constant factors such as 1/2)."""
    nargs = 1

    def fdiff(self, argindex=1):
        return 1 / self.args[0]


def to_Log(e):
    return e.replace(lambda z: isinstance(z, sp.log), lambda z: Log(z.args[0]))


def read_entries():
    out = {}
    for line in open(INPUT):
        ident, rest = line.split(" :: ")
        body = rest.strip()[1:-1]
        f, tail = body.split(", x, ", 1)
        _steps, G = tail.split(", ", 1)
        out[ident] = (f, G)
    return out


def gen_desc(gens):
    return ", ".join(
        f"{s}=exp(I*({sp.sstr(a)}))" if k == "trig" else f"{s}=exp({sp.sstr(a)})"
        for k, s, a in gens)


def trig_power(a, gens):
    for kind, s, a0 in gens:
        if kind == "trig":
            k = sp.simplify(a / a0)
            if k.is_Rational and k.is_integer:
                return s**k
    raise ValueError(f"no trig generator for angle {a}")


def exp_power(b, gens):
    for kind, s, a0 in gens:
        u = a0 if kind == "exp" else I * a0
        q = sp.simplify(b / u)
        if q.is_Rational and q.is_integer:
            return s**q
    raise ValueError(f"no exp generator for exp({b})")


def rewrite(expr, gens):
    """Rewrite trig/atanh/atan/exp into the generator symbols; normalise log args."""
    def rw(e):
        if e.is_Atom:
            return e
        args = [rw(a) for a in e.args]
        if isinstance(e, (sp.sin, sp.cos, sp.tan, sp.cot, sp.sec, sp.csc)):
            t = trig_power(e.args[0], gens)  # angle taken from the ORIGINAL arg
            s = (t - 1 / t) / (2 * I)
            c = (t + 1 / t) / 2
            return {sp.sin: s, sp.cos: c, sp.tan: s / c, sp.cot: c / s,
                    sp.sec: 1 / c, sp.csc: 1 / s}[type(e)]
        if isinstance(e, sp.atanh):
            z = args[0]
            return Log(sp.cancel(sp.together((1 + z) / (1 - z)))) / 2
        if isinstance(e, sp.atan):
            z = args[0]
            return I / 2 * Log(sp.cancel(sp.together((I + z) / (I - z))))
        if isinstance(e, sp.exp):
            return exp_power(e.args[0], gens)
        if isinstance(e, sp.log):
            return Log(sp.cancel(sp.together(args[0])))
        return e.func(*args)
    return rw(expr)


def back_subst(expr, gens):
    """Generator symbols -> their exp values (functions of x)."""
    return expr.xreplace({s: (sp.exp(I * a0) if k == "trig" else sp.exp(a0))
                          for k, s, a0 in gens})


def total_derivative(expr, gens):
    d = sp.diff(expr, x)
    for kind, s, a0 in gens:
        dlog = I * sp.diff(a0, x) if kind == "trig" else sp.diff(a0, x)
        d += sp.diff(expr, s) * dlog * s
    return d


def log_atoms(expr):
    return sorted(expr.atoms(Log), key=sp.default_sort_key)


def freeze_logs(expr):
    """Replace every log atom (outermost first) by a fresh symbol."""
    m = {}
    expr = to_Log(expr)
    # canonical arguments (bottom-up), so equal logs written differently share a symbol
    expr = expr.replace(lambda z: isinstance(z, Log),
                        lambda z: Log(sp.cancel(sp.together(z.args[0]))))
    for i, L in enumerate(sorted(expr.atoms(Log), key=lambda L: -sp.count_ops(L))):
        m[L] = sp.Symbol(f"L{i}")
    return expr.xreplace(m), m


def symbolic_zero(expr, gens):
    # exp(...) values introduced by derivatives of a0 (e.g. exp(x) in 1137) -> symbols
    e = expr
    for kind, s, a0 in gens:
        if kind == "exp":
            e = e.xreplace({sp.exp(a0): s})
    e = e.replace(lambda z: isinstance(z, sp.exp), lambda z: exp_power(z.args[0], gens))
    fz, _ = freeze_logs(e)
    return sp.cancel(sp.together(fz)) == 0


def mpfun(expr):
    return sp.lambdify(x, expr, modules=[{"Log": mpmath.log}, "mpmath"])


def numeric_residual(G_x, f_x):
    g, f = mpfun(G_x), mpfun(f_x)
    absr, relr = 0, 0
    for z in POINTS:
        r = abs(mpmath.diff(g, z) - f(z))
        absr = max(absr, r)
        relr = max(relr, r / max(1, abs(f(z))))
    return float(absr), float(relr)


def numeric_equal(a_x, b_x):
    a, b = mpfun(a_x), mpfun(b_x)
    return float(max(abs(a(z) - b(z)) / max(1, abs(b(z))) for z in POINTS))


def numeric_deriv_equal(a_x, b_x):
    a, b = mpfun(a_x), mpfun(b_x)
    return float(max(abs(mpmath.diff(a, z) - mpmath.diff(b, z)) / max(1, abs(mpmath.diff(b, z)))
                     for z in POINTS))


def has_i(expr):
    return any(sp.im(c) != 0 for c in sp.Poly(expr, *sorted(expr.free_symbols, key=str)).coeffs()) \
        if expr.free_symbols else sp.im(expr) != 0


def same_log(L1, L2):
    return sp.cancel(L1.args[0] - L2.args[0]) == 0


def log_part(G, f):
    """New log terms of G (logs not already in f), linear with constant coefficients."""
    f_logs = log_atoms(f)
    new = [L for L in log_atoms(G) if not any(same_log(L, M) for M in f_logs)]
    # only outermost new logs count (e.g. log(log(cos)) where log(cos) is in f)
    terms, problems = [], []
    S = sp.Dummy("S")
    for L in new:
        g = G.xreplace({L: S})
        c = sp.simplify(sp.diff(g, S))
        if c.free_symbols or c.atoms(sp.log) or c.atoms(sp.Dummy):
            problems.append(f"log {L} has non-constant or nonlinear coefficient {c}")
            continue
        terms.append((c, L.args[0]))
    return terms, problems


def conj_expr(e):
    return e.xreplace({I: -I})


def analyse_logs(terms, gens):
    """Factor each new log argument over Q(i); combine coefficients per monic factor."""
    combined = {}  # monic factor -> coefficient
    for c, arg in terms:
        fa, fm = freeze_logs(arg)
        inv = {v: k for k, v in fm.items()}
        num, den = sp.fraction(sp.cancel(sp.together(fa)))
        for part, sgn in ((num, 1), (den, -1)):
            syms = sorted(part.free_symbols, key=str)
            if not syms:
                continue
            _, facs = sp.factor_list(part, *syms, extension=I)
            for p, e in facs:
                P = sp.Poly(p, *syms, extension=I)
                pm = sp.expand(P.monic().as_expr()).xreplace(inv)
                combined[pm] = sp.nsimplify(sp.expand(combined.get(pm, 0) + sgn * e * c))
    combined = {p: c for p, c in combined.items() if c != 0}
    coeffs = list(combined.values())
    residue_Q = all(sp.im(c) == 0 for c in coeffs)
    factor_i = {p: has_i(freeze_logs(p)[0]) for p in combined}
    # argument field Q iff every factor with i-coefficients has the same coefficient
    # as its conjugate (then c log p + c log pbar = c log(p*pbar), p*pbar over Q).
    arg_Q = True
    for p, c in combined.items():
        if factor_i[p]:
            pc = sp.expand(conj_expr(p))
            cc = next((c2 for p2, c2 in combined.items() if sp.expand(p2 - pc) == 0), 0)
            if sp.simplify(cc - c) != 0:
                arg_Q = False
    return combined, residue_Q, arg_Q, factor_i


def short(e, n=150):
    s = sp.sstr(e)
    return s if len(s) <= n else s[: n - 3] + "..."


def main():
    entries = read_entries()
    results = {"elementary": [], "special": [], "negative_controls": []}
    for ident in ELEMENTARY:
        fs, Gs = entries[ident]
        gens = GENS.get(ident, X1)
        f0 = parse_mathematica(fs)
        notes = []
        if ident == "R-log-354":
            f0 = f0.xreplace({sp.log(sp.exp(sp.sin(x))): sp.sin(x)})
            G0 = -sp.csc(x)
            notes.append("Log[E^Sin[x]] treated as sin x; Rubi's G divides by "
                         "Sin[x]-Log[E^Sin[x]] = 0, so G = -csc x used instead")
            G_rubi = None
        else:
            G0 = parse_mathematica(Gs)
            G_rubi = G0
        f_exp = rewrite(f0, gens)
        G_exp = rewrite(G0, gens)
        dG = total_derivative(G_exp, gens)
        sym_ok = symbolic_zero(dG - f_exp, gens)
        fx, Gx = back_subst(f_exp, gens), back_subst(G_exp, gens)
        absr, relr = numeric_residual(Gx, fx)
        f_match = numeric_equal(fx, f0)
        G_match = numeric_deriv_equal(Gx, G_rubi) if G_rubi is not None else None
        terms, problems = log_part(G_exp, f_exp)
        combined, resQ, argQ, factor_i = analyse_logs(terms, gens)
        num_ok = relr < 1e-15
        rec = {
            "id": ident, "integrand_rubi": fs, "antiderivative_rubi": Gs,
            "generators": gen_desc(gens),
            "f_exp": sp.sstr(f_exp), "G_exp": sp.sstr(G_exp),
            "symbolic_ok": bool(sym_ok),
            "numeric_max_abs_residual": absr, "numeric_max_rel_residual": relr,
            "numeric_ok": bool(num_ok),
            "f_exp_vs_rubi_f_max_rel_diff": f_match,
            "G_exp_prime_vs_rubi_G_prime_max_rel_diff": G_match,
            "log_terms_as_written": [[sp.sstr(c), sp.sstr(a)] for c, a in terms],
            "log_terms_irreducible": [[sp.sstr(c), sp.sstr(p), bool(factor_i[p])]
                                      for p, c in combined.items()],
            "no_log_part": len(combined) == 0,
            "residue_field": None if not combined else ("Q" if resQ else "Q(i)"),
            "argument_field": None if not combined else ("Q" if argQ else "Q(i)"),
            "log_problems": problems, "notes": notes,
        }
        results["elementary"].append(rec)
        print(ident, "sym", sym_ok, "num", f"{absr:.2e}/{relr:.2e}", "fmatch", f"{f_match:.1e}",
              "Gmatch", G_match, "logs", rec["log_terms_irreducible"], rec["residue_field"],
              rec["argument_field"], problems, file=sys.stderr)

    # negative controls: perturbed G must fail both checks
    def perturb(ident, how):
        rec = next(r for r in results["elementary"] if r["id"] == ident)
        gens = GENS.get(ident, X1)
        loc = {"T": T, "E_": E, "x": x, "I": I, "Log": Log}
        G = sp.sympify(rec["G_exp"], locals=loc)
        f = sp.sympify(rec["f_exp"], locals=loc)
        new = [L for L in log_atoms(G) if not any(same_log(L, M) for M in log_atoms(f))]
        L = new[0]
        if how == "double":
            Gp = G.xreplace({L: 2 * L})
            desc = f"new log {L} doubled"
        else:
            Gp = G.xreplace({L: Log(conj_expr(L.args[0]))})
            desc = f"i -> -i in argument of {L}"
        sym = symbolic_zero(total_derivative(Gp, gens) - f, gens)
        absr, relr = numeric_residual(back_subst(Gp, gens), back_subst(f, gens))
        results["negative_controls"].append({
            "id": ident, "perturbation": desc, "symbolic_zero": bool(sym),
            "numeric_max_abs_residual": absr, "numeric_max_rel_residual": relr,
            "rejected": (not sym) and relr > 1e-6})
    perturb("R-log-364", "double")
    perturb("R-exp-1137", "conj")
    perturb("R-log-364", "conj")
    perturb("R-log-368", "double")
    perturb("R-log-282", "double")

    for ident in SPECIAL:
        fs, _ = entries[ident]
        gens = GENS.get(ident, X1)
        f0 = parse_mathematica(fs)
        f_exp = rewrite(f0, gens)
        results["special"].append({
            "id": ident, "integrand_rubi": fs, "generators": gen_desc(gens),
            "f_exp": sp.sstr(f_exp),
            "f_exp_vs_rubi_f_max_rel_diff": numeric_equal(back_subst(f_exp, gens), f0)})

    with open(os.path.join(HERE, "trig_corpus.json"), "w") as fh:
        json.dump(results, fh, indent=1)
    write_md(results)


def write_md(results):
    L = ["# Trig corpus in exp/log form over Q(i) (untrusted research)", "",
         "Elementary entries (21):", "",
         "| id | integrand (Rubi) | exp generators | G (exp/log form, short) | log terms | "
         "residue field | argument field | check (symbolic/numeric) |",
         "|---|---|---|---|---|---|---|---|"]
    for r in results["elementary"]:
        logs = "; ".join(f"{c}·log({p}){' [i]' if hi else ''}"
                         for c, p, hi in r["log_terms_irreducible"]) or "none"
        G = r["G_exp"]
        G = G if len(G) <= 110 else G[:107] + "..."
        chk = (f"{'ok' if r['symbolic_ok'] else 'FAIL'} / "
               f"{'ok' if r['numeric_ok'] else 'FAIL'} ({r['numeric_max_abs_residual']:.1e})")
        L.append(f"| {r['id']} | `{r['integrand_rubi']}` | {r['generators']} | `{G}` | {logs} | "
                 f"{r['residue_field'] or '-'} | {r['argument_field'] or '-'} | {chk} |")
    L += ["", "`[i]`: the monic irreducible factor has a coefficient in Q(i)\\Q.", "",
          "Negative controls:", "", "| id | perturbation | symbolic zero | numeric max abs residual | rejected |",
          "|---|---|---|---|---|"]
    for n in results["negative_controls"]:
        L.append(f"| {n['id']} | {n['perturbation']} | {n['symbolic_zero']} | "
                 f"{n['numeric_max_abs_residual']:.2e} | {n['rejected']} |")
    L += ["", "Rubi-special entries (11), integrand only:", "",
          "| id | integrand exp form | generators |", "|---|---|---|"]
    for r in results["special"]:
        L.append(f"| {r['id']} | `{r['f_exp']}` | {r['generators']} |")
    with open(os.path.join(HERE, "trig_corpus.md"), "w") as fh:
        fh.write("\n".join(L) + "\n")


if __name__ == "__main__":
    main()
