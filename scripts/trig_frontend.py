"""ADR 0018 S4: the trigonometric front end and producer (UNTRUSTED).

Usage:
    ~/venvs/risch/bin/python -I scripts/trig_frontend.py [--rubi-dir DIR] [--out FILE]
    ~/venvs/risch/bin/python -I scripts/trig_frontend.py --selftest

For each of the 21 Rubi-elementary trigonometric entries of `corpus/explog_excluded.json` (ADR
0018, "Corpus impact"), it reads the entry's line from Rubi's test suite (RUBI_DIR, default
~/scratch/exit/rubi, sha256-checked as in scripts/make_expcorpus.py), parses Rubi's integrand `f`
and antiderivative (SymPy's Mathematica parser; the files are data, never run) and rewrites both
into ADR 0018's `ExprK (QF (-1))` (E1) homomorphically:

    sin a = (exp(i a) - exp(-(i a)))/(2 i),   cos a = (exp(i a) + exp(-(i a)))/2,
    tan = sin/cos, cot = cos/sin, sec = 1/cos, csc = 1/sin,
    ArcTanh z = 1/2 log((1 + z)/(1 - z)),     ArcTan z = (i/2) log((i + z)/(i - z)).

Each log part is printed **combined**, as Rubi writes it (one `ArcTanh` is one log; ADR 0018
point 2): nothing is factored or split. The integrand is `e`, the rewritten antiderivative is the
certificate `G` (a witness, rule 9c: the Lean run builds the tower of `e + G` itself).

Deviation (the ADR's corpus table): R-log-354's antiderivative is Rubi's own divided by
`Sin[x] - Log[E^Sin[x]] = 0`, so `G = -csc x` is used (the integrand is unchanged).

Checks before writing (ADR 0009 rule 3, as the prototype `notes/research/adr18-trig-corpus.py`),
all on the very ExprK trees that are printed:
  * exact: `e` and `G` are evaluated into one tower of symbols over Q(i)(x) (each new exp or log
    a fresh symbol with its derivative; `exp(a)` with `a` a rational multiple of an earlier
    argument is a power of one symbol; `log(exp a) = a`, ADR 0008's `Lg_E`), and `D(G) - e`
    must cancel to 0. Treating the symbols as independent only makes the test stricter;
  * numeric: |G'(z) - e(z)| / max(1, |e(z)|) < 1e-15 at 3 complex points (mpmath, 30 digits),
    and `e` equals Rubi's integrand there (and `G'` Rubi's antiderivative's derivative);
  * the log-relation flag (point 2): the derivatives `w` of the tower's arguments (1 for x,
    `a'` for exp(a), `u'/u` for log(u)) are tested for Q-linear dependence (exact rational
    evaluation at random points, real and imaginary parts as separate equations). A dependence
    involving a log is a relation among the logs of `e + G` (kappa-type: Lean's builder rewrites or
    reports); an entry with one is flagged and not written.
An entry failing any check is not written. `--selftest` runs the negative controls (perturbed and
forged certificates) and honest controls, and prints the count.

Nothing here is trusted: only the Lean run's `integral` (ADR 0018 K17) is.
"""

import argparse
import hashlib
import json
import os
import random
import sys
from fractions import Fraction
from itertools import combinations
from pathlib import Path

import mpmath
import sympy as sp
from sympy.parsing.mathematica import parse_mathematica

ROOT = Path(__file__).resolve().parent.parent
EXCLUDED = ROOT / "corpus" / "explog_excluded.json"
DEFAULT_RUBI = Path(os.path.expanduser("~/scratch/exit/rubi"))
DEFAULT_OUT = Path(os.path.expanduser("~/scratch/m2i/trig/frontend.json"))
RUBI_FILES = {
    "R-exp": ("2.3 Exponential functions.m",
              "5c9cc0d2b01435384ddb325a81abae1b5114b87d9540a92ab6019e6b13539849"),
    "R-log": ("3.5 Logarithm functions.m",
              "7b93cdd748a4a52e456851dc9a05bf984b84e80182ee99a402042f7b431ae1a3"),
}
ELEMENTARY = ["R-exp-1097", "R-exp-1124", "R-exp-1127", "R-exp-1130", "R-exp-1137",
              "R-exp-1182", "R-log-282", "R-log-320", "R-log-352", "R-log-354",
              "R-log-355", "R-log-356", "R-log-357", "R-log-359", "R-log-362", "R-log-363",
              "R-log-364", "R-log-366", "R-log-368", "R-log-370", "R-log-531"]
# Rubi-special (full M2): never produced (rule 14; ADR 0018 T5)
SPECIAL = ["R-log-367", "R-log-598", "R-log-599", "R-log-600", "R-log-601", "R-log-602",
           "R-log-605", "R-log-606", "R-log-607", "R-log-608", "R-log-609"]

x = sp.Symbol("x")
I = sp.I
mpmath.mp.dps = 30
POINTS = [mpmath.mpc("0.7", "0.1"), mpmath.mpc("1.3", "-0.2"), mpmath.mpc("2.1", "0.05")]
NUM_TOL = 1e-15


class Reject(Exception):
    pass


# ---------------------------------------------------------------- ExprK trees (E1)
# ("x",) | ("cst", re: Fraction, im: Fraction) | ("add", a, b) | ("mul", a, b) | ("neg", a)
# | ("inv", a) | ("zpow", a, n) | ("exp", a) | ("log", a)

def cst(re, im=0):
    return ("cst", Fraction(re), Fraction(im))


# ADR 0021 S2: the constant field ℚ(i, √D) (D a squarefree integer, not −1); None: ℚ(i) (ADR 0018).
# A constant u₀ + u₁i + u₂√D + u₃i√D is ("cst", u₀, u₁, u₂, u₃); with u₂ = u₃ = 0 it is the
# 3-tuple ("cst", u₀, u₁), so every ℚ(i) tree and its printing are unchanged.
D = None


def set_field(d):
    global D
    D = d


def cst4(u0, u1, u2, u3):
    u = [Fraction(v) for v in (u0, u1, u2, u3)]
    return ("cst", u[0], u[1]) if u[2] == 0 and u[3] == 0 else ("cst", *u)


def cst_parts(t):
    """(u₀, u₁, u₂, u₃) of a constant node."""
    return (t[1], t[2], t[3], t[4]) if len(t) == 5 else (t[1], t[2], Fraction(0), Fraction(0))


def cst_sympy(t):
    u0, u1, u2, u3 = (sp.Rational(v.numerator, v.denominator) for v in cst_parts(t))
    r = sp.sqrt(D) if D is not None else 0
    return u0 + I * u1 + (u2 + I * u3) * r


X = ("x",)
ONE, TWO, II = cst(1), cst(2), cst(0, 1)


def add(a, b): return ("add", a, b)
def mul(a, b): return ("mul", a, b)
def neg(a): return ("neg", a)
def inv(a): return ("inv", a)
def sub(a, b): return add(a, neg(b))
def dv(a, b): return mul(a, inv(b))


def sinT(a):
    ia = mul(II, a)
    return dv(sub(("exp", ia), ("exp", neg(ia))), mul(TWO, II))


def cosT(a):
    ia = mul(II, a)
    return dv(add(("exp", ia), ("exp", neg(ia))), TWO)


def atanhT(z):
    return mul(cst(Fraction(1, 2)), ("log", dv(add(ONE, z), sub(ONE, z))))


def atanT(z):
    return mul(cst(0, Fraction(1, 2)), ("log", dv(add(II, z), sub(II, z))))


def fold(op, xs):
    acc = xs[0]
    for t in xs[1:]:
        acc = (op, acc, t)
    return acc


def number(e):
    """An exact element of Q(i) (or of Q(i, √D) when D is set), or None."""
    if e.free_symbols or e.atoms(sp.Function):
        return None
    re_, im_ = sp.re(e), sp.im(e)
    if re_.is_Rational and im_.is_Rational:
        return cst(Fraction(int(re_.p), int(re_.q)), Fraction(int(im_.p), int(im_.q)))
    if D is not None:
        S = sp.Symbol("_sqrtD")
        v = sp.expand(sp.radsimp(e).subs(sp.sqrt(D), S))
        v = sp.expand(sp.rem(sp.Poly(v, S), sp.Poly(S ** 2 - D, S)).as_expr()) \
            if v.has(S) and v.is_polynomial(S) else v
        if not v.has(S) or v.is_polynomial(S):
            c0, c1 = v.coeff(S, 0), v.coeff(S, 1)
            parts = [sp.re(c0), sp.im(c0), sp.re(c1), sp.im(c1)]
            if all(p.is_Rational for p in parts) and \
                    sp.simplify(c0 + c1 * sp.sqrt(D) - e) == 0:
                return cst4(*(Fraction(int(p.p), int(p.q)) for p in parts))
        raise Reject(f"constant {e} is not in Q(i, sqrt({D}))")
    raise Reject(f"constant {e} is not in Q(i)")


def from_sympy(e):
    """SymPy expression (Rubi's, parsed) -> ExprK tree, homomorphically."""
    c = number(e)
    if c is not None:
        return c
    if e == x:
        return X
    if isinstance(e, sp.Add):
        return fold("add", [from_sympy(a) for a in e.args])
    if isinstance(e, sp.Mul):
        coeff, rest = e.as_coeff_Mul()
        if coeff != 1:
            r = from_sympy(rest)
            return neg(r) if coeff == -1 else mul(number(coeff), r)
        nums, dens = [], []
        for f in e.args:
            if isinstance(f, sp.Pow) and f.exp == -1:
                dens.append(from_sympy(f.base))
            else:
                nums.append(from_sympy(f))
        if not nums:
            return fold("mul", [inv(d) for d in dens])
        out = fold("mul", nums)
        return dv(out, fold("mul", dens)) if dens else out
    if isinstance(e, sp.Pow):
        n = e.exp
        if not (n.is_Integer):
            raise Reject(f"non-integer power {e} (algebraic: out of scope)")
        b = from_sympy(e.base)
        return inv(b) if n == -1 else ("zpow", b, int(n))
    if isinstance(e, sp.exp):
        return ("exp", from_sympy(e.args[0]))
    if isinstance(e, sp.log):
        return ("log", from_sympy(e.args[0]))
    f1 = {sp.sin: lambda a: sinT(a), sp.cos: lambda a: cosT(a),
          sp.tan: lambda a: dv(sinT(a), cosT(a)), sp.cot: lambda a: dv(cosT(a), sinT(a)),
          sp.sec: lambda a: inv(cosT(a)), sp.csc: lambda a: inv(sinT(a)),
          sp.atanh: atanhT, sp.atan: atanT}
    for head, tr in f1.items():
        if isinstance(e, head):
            return tr(from_sympy(e.args[0]))
    raise Reject(f"no rewriting for {type(e).__name__}: {e}")


# ---------------------------------------------------------------- printing (Lean)

def frac_lean(q):
    return str(q.numerator) if q.denominator == 1 else f"{q.numerator}/{q.denominator}"


def to_lean(t):
    k = t[0]
    if k == "x":
        return "X"
    if k == "cst":
        re_, im_ = t[1], t[2]
        if len(t) == 3 and im_ == 0:
            return f"(q ({frac_lean(re_)}))"
        if len(t) == 3 and re_ == 0 and im_ == 1:
            return "I"
        if D is None:
            return f"(c ⟨{frac_lean(re_)}, {frac_lean(im_)}⟩)"
        return "(c (BQ.mk4 " + " ".join(f"({frac_lean(u)})" for u in cst_parts(t)) + "))"
    if k in ("add", "mul"):
        return f"(.{k} {to_lean(t[1])} {to_lean(t[2])})"
    if k in ("neg", "inv", "exp", "log"):
        return f"(.{k} {to_lean(t[1])})"
    if k == "zpow":
        return f"(.zpow {to_lean(t[1])} ({t[2]}))"
    raise ValueError(k)


def size(t):
    return 1 + sum(size(a) for a in t[1:] if isinstance(a, tuple))


# ---------------------------------------------------------------- exact check (a tower of symbols)

class Restart(Exception):
    pass


class Tower:
    """Symbols over Q(i)(x): ("exp", arg, sym) and ("log", arg, sym) with D(sym) known."""

    def __init__(self, seeds=None):
        self.gens = []          # (kind, arg, sym, dsym)
        self.seeds = seeds if seeds is not None else {}   # srepr(arg) -> divisor q
        self.memo = {}
        self.roots = {}         # exp symbol -> the argument first seen

    def D(self, v):
        d = sp.diff(v, x)
        for _k, _a, s, ds in self.gens:
            d += sp.diff(v, s) * ds
        return sp.cancel(sp.together(d))

    def is_const(self, v):
        return not (v.free_symbols & ({x} | {g[2] for g in self.gens}))

    def ev(self, t):
        if t in self.memo:
            return self.memo[t]
        v = self._ev(t)
        self.memo[t] = v
        return v

    def _ev(self, t):
        k = t[0]
        if k == "x":
            return x
        if k == "cst":
            return cst_sympy(t)
        if k == "add":
            return sp.cancel(self.ev(t[1]) + self.ev(t[2]))
        if k == "mul":
            return sp.cancel(self.ev(t[1]) * self.ev(t[2]))
        if k == "neg":
            return -self.ev(t[1])
        if k == "inv":
            v = self.ev(t[1])
            if v == 0:
                raise Reject("division by zero")
            return sp.cancel(1 / v)
        if k == "zpow":
            v = self.ev(t[1])
            if v == 0 and t[2] < 0:
                raise Reject("zero to a negative power")
            return sp.cancel(v ** t[2])
        if k == "exp":
            a = sp.cancel(self.ev(t[1]))
            if a == 0:
                return sp.Integer(1)
            if self.is_const(a):
                raise Reject(f"exp of a constant {a} (not in Q(i))")
            for kind, b, s, _ in self.gens:
                if kind != "exp":
                    continue
                r = sp.cancel(a / b)
                if r.is_Rational:
                    if r.q == 1:
                        return s ** int(r)
                    root = self.roots[s]       # b = root/q_old: refine the divisor, restart
                    self.seeds[sp.srepr(root)] = self.seeds.get(sp.srepr(root), 1) * int(r.q)
                    raise Restart()
            q = self.seeds.get(sp.srepr(a), 1)
            base = sp.cancel(a / q)
            s = sp.Symbol(f"t{len(self.gens)}")
            self.gens.append(("exp", base, s, sp.cancel(self.D(base) * s)))
            self.roots[s] = a
            return s ** q
        if k == "log":
            if t[1][0] == "exp":            # Lg_E: log(exp a) = a
                return self.ev(t[1][1])
            u = sp.cancel(self.ev(t[1]))
            if u == 0:
                raise Reject("log of zero")
            if self.is_const(u):
                if u == 1:
                    return sp.Integer(0)
                raise Reject(f"log of a constant {u} (not in Q(i))")
            for kind, b, s, _ in self.gens:
                if kind == "log" and sp.cancel(u - b) == 0:
                    return s
            s = sp.Symbol(f"t{len(self.gens)}")
            self.gens.append(("log", u, s, sp.cancel(self.D(u) / u)))
            return s
        raise ValueError(k)


def evaluate(e, G):
    seeds = {}
    for _ in range(20):
        T = Tower(seeds)
        try:
            ve, vG = T.ev(e), T.ev(G)
            return T, ve, vG
        except Restart:
            seeds = T.seeds
    raise Reject("exp arguments: too many restarts")


def exact_ok(e, G):
    T, ve, vG = evaluate(e, G)
    r = sp.cancel(sp.together(T.D(vG) - ve))
    if r != 0 and D is not None:      # reduce sqrt(D) and i algebraically (ADR 0021 S2)
        r = sp.cancel(sp.together(r), extension=[sp.sqrt(D), I])
    return r == 0, T


def log_relations(T, rng=None):
    """Q-linear relations among w = (1 for x, a' for exp(a), u'/u for log(u)) that involve a log
    (exact rational evaluation at random points; a true relation is always found)."""
    rng = rng or random.Random(18)
    ws = [sp.Integer(1)] + [ds / s if k == "exp" else ds for k, _a, s, ds in T.gens]
    ws = [sp.cancel(w) for w in ws]
    labels = ["x"] + [f"{k} {sp.sstr(a)}" for k, a, _s, _d in T.gens]
    syms = [x] + [g[2] for g in T.gens]
    rows = []
    npts = len(ws) + 4
    tries = 0
    while len(rows) < 2 * npts and tries < 50 * npts:
        tries += 1
        pt = {s: sp.Rational(rng.randint(-97, 97), rng.randint(1, 31)) +
              I * sp.Rational(rng.randint(-97, 97), rng.randint(1, 31)) for s in syms}
        try:
            vals = [sp.nsimplify(sp.expand(w.xreplace(pt))) for w in ws]
        except ZeroDivisionError:
            continue
        if any(v.has(sp.zoo, sp.nan) for v in vals):
            continue
        if D is None:
            rows.append([sp.re(v) for v in vals])
            rows.append([sp.im(v) for v in vals])
        else:
            # v = A + B·√D with A, B ∈ ℚ(i), by conjugation √D ↦ −√D (v̄ evaluated at the same
            # point): A = (v + v̄)/2, B = (v − v̄)/(2√D); four rational rows per point
            # exact evaluation (sp.nsimplify, a numeric heuristic, returned 0 for a nonzero value
            # in ℚ(i, √195); ADR 0021 S2, B-4.7.7-1380)
            r = sp.sqrt(D)
            exact = lambda u: sp.expand(sp.radsimp(sp.together(u)))
            try:
                vs = [exact(w.xreplace(pt)) for w in ws]
                bars = [exact(w.subs(r, -r).xreplace(pt)) for w in ws]
            except ZeroDivisionError:
                continue
            if any(v.has(sp.zoo, sp.nan) for v in vs + bars):
                continue
            As = [exact((v + vb) / 2) for v, vb in zip(vs, bars)]
            Bs = [exact((v - vb) / (2 * r)) for v, vb in zip(vs, bars)]
            parts = [[sp.re(u) for u in As], [sp.im(u) for u in As],
                     [sp.re(u) for u in Bs], [sp.im(u) for u in Bs]]
            if not all(q.is_Rational for row in parts for q in row):
                raise Reject("log relation test: a value is not in Q(i, sqrt(D))")
            rows.extend(parts)
    M = sp.Matrix(rows)
    rels = []
    for vec in M.nullspace():
        if any(vec[j] != 0 and T.gens[j - 1][0] == "log" for j in range(1, len(ws))):
            rels.append({labels[j]: str(vec[j]) for j in range(len(ws)) if vec[j] != 0})
    return rels


# ---------------------------------------------------------------- numeric check

def mp_eval(t, z):
    k = t[0]
    if k == "x":
        return z
    if k == "cst":
        u = [mpmath.mpf(v.numerator) / v.denominator for v in cst_parts(t)]
        r = mpmath.sqrt(D) if D is not None else 0
        return mpmath.mpc(u[0], u[1]) + mpmath.mpc(u[2], u[3]) * r
    if k == "add":
        return mp_eval(t[1], z) + mp_eval(t[2], z)
    if k == "mul":
        return mp_eval(t[1], z) * mp_eval(t[2], z)
    if k == "neg":
        return -mp_eval(t[1], z)
    if k == "inv":
        return 1 / mp_eval(t[1], z)
    if k == "zpow":
        return mp_eval(t[1], z) ** t[2]
    if k == "exp":
        return mpmath.exp(mp_eval(t[1], z))
    if k == "log":
        return mpmath.log(mp_eval(t[1], z))
    raise ValueError(k)


def numeric_residual(e, G):
    worst = 0.0
    for z in POINTS:
        try:
            r = abs(mpmath.diff(lambda w: mp_eval(G, w), z) - mp_eval(e, z))
            worst = max(worst, float(r / max(1, abs(mp_eval(e, z)))))
        except ZeroDivisionError:
            return float("inf")
    return worst


def numeric_vs_sympy(t, f, deriv=False):
    """max relative difference between the tree t and the SymPy function f (or their derivatives)."""
    fl = sp.lambdify(x, f, modules=["mpmath"])
    worst = 0.0
    for z in POINTS:
        a = mpmath.diff(lambda w: mp_eval(t, w), z) if deriv else mp_eval(t, z)
        b = mpmath.diff(fl, z) if deriv else fl(z)
        worst = max(worst, float(abs(a - b) / max(1, abs(b))))
    return worst


# ---------------------------------------------------------------- the producer

def check(e, G):
    """All of the producer's checks on (e, G). Returns a dict; `ok` iff written."""
    out = {}
    try:
        ok, T = exact_ok(e, G)
        out["exact_ok"] = bool(ok)
        out["log_relations"] = log_relations(T)
        out["generators"] = [f"{k} {sp.sstr(a)}" for k, a, _s, _d in T.gens]
    except Reject as ex:
        out["exact_ok"] = False
        out["reject"] = str(ex)
        out["log_relations"] = []
    out["numeric_max_rel_residual"] = numeric_residual(e, G)
    out["numeric_ok"] = out["numeric_max_rel_residual"] < NUM_TOL
    out["flagged"] = bool(out["log_relations"])
    out["ok"] = out["exact_ok"] and out["numeric_ok"] and not out["flagged"]
    return out


def rubi_lines(rubi_dir):
    lines = {}
    for tag, (fname, sha) in RUBI_FILES.items():
        p = Path(rubi_dir) / fname
        data = p.read_bytes()
        if hashlib.sha256(data).hexdigest() != sha:
            raise SystemExit(f"sha256 mismatch: {p}")
        lines[tag] = data.decode("utf-8").splitlines()
    return lines


def split_top(s):
    s = s.strip()[1:-1]
    parts, depth, cur = [], 0, ""
    for ch in s:
        depth += ch in "([{"
        depth -= ch in ")]}"
        if ch == "," and depth == 0:
            parts.append(cur.strip())
            cur = ""
        else:
            cur += ch
    return parts + [cur.strip()]


def entry_source(eid, lines):
    tag, ln = eid.rsplit("-", 1)
    p = split_top(lines[tag][int(ln) - 1])
    assert len(p) == 4 and p[1] == "x", (eid, p)
    return p[0], p[3]


def produce(eid, lines):
    if eid in SPECIAL or eid not in ELEMENTARY:
        raise SystemExit(f"{eid}: not one of the 21 Rubi-elementary entries; never produced")
    excl = {d["id"]: d for d in json.loads(EXCLUDED.read_text())}
    if eid not in excl:
        raise SystemExit(f"{eid} not in {EXCLUDED}")
    fs, Gs = entry_source(eid, lines)
    f0 = parse_mathematica(fs)
    if sp.simplify(f0 - sp.sympify(excl[eid]["f_sympy"], locals={"x": x})) != 0:
        raise SystemExit(f"{eid}: Rubi line differs from the corpus's f_sympy")
    notes = []
    if eid == "R-log-354":
        G0 = -sp.csc(x)
        notes.append("Rubi's antiderivative divides by Sin[x] - Log[E^Sin[x]] = 0; G = -csc x "
                     "used (ADR 0018 corpus table)")
        G_rubi = None
    else:
        G0 = parse_mathematica(Gs)
        G_rubi = G0
    e, G = from_sympy(f0), from_sympy(G0)
    res = check(e, G)
    res["e_vs_rubi_f"] = numeric_vs_sympy(e, f0)
    res["G_prime_vs_rubi_G_prime"] = (numeric_vs_sympy(G, G_rubi, deriv=True)
                                      if G_rubi is not None else None)
    res["ok"] = res["ok"] and res["e_vs_rubi_f"] < 1e-15 and \
        (G_rubi is None or res["G_prime_vs_rubi_G_prime"] < 1e-15)
    return {"id": eid, "rubi_integrand": fs, "rubi_antiderivative": Gs, "notes": notes,
            "e_tree": e, "G_tree": G,
            "e_lean": to_lean(e), "G_lean": to_lean(G), "size_e": size(e), "size_G": size(G),
            **res}


# ---------------------------------------------------------------- self-test

def conj(t):
    """i -> -i in every constant outside exp arguments (conjugating everything, exp arguments
    included, gives the same function for a real antiderivative: no perturbation)."""
    if t[0] == "cst":
        return ("cst", t[1], -t[2])
    if t[0] == "exp":
        return t
    return (t[0],) + tuple(conj(a) if isinstance(a, tuple) else a for a in t[1:])


def bump_first_cst(t):
    """A wrong coefficient: the first constant outside exp arguments, plus 1."""
    done = [False]

    def go(u):
        if done[0] or u[0] == "exp":
            return u
        if u[0] == "cst":
            done[0] = True
            return ("cst", u[1] + 1, u[2])
        return (u[0],) + tuple(go(a) if isinstance(a, tuple) else a for a in u[1:])
    return go(t)


def split_log(t):
    """Rewrite each ArcTanh-shaped log(N/D) as log N - log D after factoring N, D over Q(i) in
    exp(i a): the split form (the ADR's table), a correct antiderivative with a log relation."""
    if t[0] == "mul" and t[2][0] == "log" and t[1][0] == "cst" and t[2][1][0] == "mul" \
            and t[2][1][2][0] == "inv":
        num, den = t[2][1][1], t[2][1][2][1]
        return add(mul(t[1], ("log", num)), neg(mul(t[1], ("log", den))))
    return (t[0],) + tuple(split_log(a) if isinstance(a, tuple) else a for a in t[1:])


def selftest(lines):
    cases, fails = [], []
    prod = {eid: produce(eid, lines) for eid in
            ["R-log-364", "R-log-368", "R-exp-1137", "R-log-356", "R-log-282", "R-exp-1124",
             "R-log-359"]}

    def expect(name, e, G, want_ok):
        r = check(e, G)
        why = ("exact" if not r["exact_ok"] else "") + (" numeric" if not r["numeric_ok"] else "") \
            + (" flagged" if r["flagged"] else "") + (f" ({r['reject']})" if "reject" in r else "")
        good = r["ok"] == want_ok
        cases.append((name, "accepted" if r["ok"] else f"rejected:{why}", good))
        if not good:
            fails.append(name)

    for eid, P in prod.items():
        e, G = P["e_tree"], P["G_tree"]
        expect(f"{eid} honest", e, G, True)
        expect(f"{eid} honest G + 7 (another antiderivative)", e, add(G, cst(7)), True)
        expect(f"{eid} G doubled", e, mul(TWO, G), False)
        expect(f"{eid} wrong coefficient (first constant + 1)", e, bump_first_cst(G), False)
        if conj(G) != G:
            expect(f"{eid} i -> -i in G only (outside exp arguments)", e, conj(G), False)
        expect(f"{eid} G = 0", e, cst(0), False)
        expect(f"{eid} G + x", e, add(G, X), False)
        # adversarial: G' + h' with h' = prod (x - p) vanishing at the 3 numeric points (in Q(i)):
        # passes the numeric check, only the exact check rejects
        ps = [cst(Fraction(7, 10), Fraction(1, 10)), cst(Fraction(13, 10), Fraction(-2, 10)),
              cst(Fraction(21, 10), Fraction(5, 100))]
        # h = integral of (x-p1)(x-p2)(x-p3) = x^4/4 - s1 x^3/3 + s2 x^2/2 - s3 x
        def sym(k):
            tot = [Fraction(0), Fraction(0)]
            for comb in combinations(ps, k):
                a = [Fraction(1), Fraction(0)]
                for p in comb:
                    a = [a[0] * p[1] - a[1] * p[2], a[0] * p[2] + a[1] * p[1]]
                tot = [tot[0] + a[0], tot[1] + a[1]]
            return tot
        s1, s2, s3 = sym(1), sym(2), sym(3)
        h = fold("add", [mul(cst(Fraction(1, 4)), ("zpow", X, 4)),
                         mul(cst(-s1[0] / 3, -s1[1] / 3), ("zpow", X, 3)),
                         mul(cst(s2[0] / 2, s2[1] / 2), ("zpow", X, 2)),
                         mul(cst(-s3[0], -s3[1]), X)])
        expect(f"{eid} forged G + h, h' = 0 at the numeric points", e, add(G, h), False)
        # adversarial: a kappa = 2 relation with zero derivative: log(2 sin x) - log(sin x)
        s = sinT(X)
        expect(f"{eid} forged G + log(2 sin x) - log(sin x) (kappa = 2, G' unchanged)", e,
               add(G, sub(("log", mul(TWO, s)), ("log", s))), False)
        expect(f"{eid} forged G + log(-sin x) - log(sin x) (kappa = -1)", e,
               add(G, sub(("log", neg(s)), ("log", s))), False)
        expect(f"{eid} G = 1/0", e, inv(cst(0)), False)
        sp_ = split_log(G)
        if sp_ != G:
            # 364, 368: log(1 + z), log(1 - z) and the integrand's log(cos x) or log(sin x) are
            # related (flagged). 1137: the integrand has no log and log(1 + z), log(1 - z) are
            # unrelated: a correct certificate with no relation (an honest control).
            want = eid == "R-exp-1137"
            expect(f"{eid} {'honest ' if want else ''}split log part (log(1+z) - log(1-z))",
                   e, sp_, want)
    # the ADR's split forms over irreducible factors (Test/M2ISplit364.lean, M2ISplit368.lean;
    # the review's Probe/C0.lean G364b, G368b, G1137b)
    th = ("exp", mul(II, X))
    sinE, cosE = sinT(X), cosT(X)
    G364b = add(sub(("log", add(th, II)), ("log", sub(th, II))),
                add(neg(sinE), mul(("log", cosE), sinE)))
    expect("R-log-364 split over irreducible factors (the ADR's; Lean refuses: kappa = 2)",
           prod["R-log-364"]["e_tree"], G364b, False)
    rest368 = add(mul(cst(Fraction(2, 3)), cosE),
                  add(mul(cst(Fraction(-1, 9)), ("zpow", cosE, 3)),
                      add(neg(mul(cosE, ("log", sinE))),
                          mul(cst(Fraction(1, 3)), mul(("zpow", cosE, 3), ("log", sinE))))))
    G368b = add(add(mul(cst(Fraction(-2, 3)), ("log", add(th, ONE))),
                    mul(cst(Fraction(2, 3)), ("log", sub(th, ONE)))), rest368)
    expect("R-log-368 split over irreducible factors (the ADR's; Lean refuses: kappa = 2)",
           prod["R-log-368"]["e_tree"], G368b, False)
    TT = ("exp", mul(II, sub(("exp", X), ONE)))
    TTi = ("exp", neg(mul(II, sub(("exp", X), ONE))))
    cosY = dv(add(TT, TTi), TWO)
    s1 = neg(dv(sub(TT, TTi), mul(TWO, II)))
    G1137b = add(add(mul(cst(Fraction(1, 2)), ("log", add(TT, II))),
                     mul(cst(Fraction(-1, 2)), ("log", sub(TT, II)))),
                 mul(cst(Fraction(-1, 2)), mul(inv(cosY), dv(s1, cosY))))
    expect("R-exp-1137 honest split over irreducible factors (no relation; Lean unverified)",
           prod["R-exp-1137"]["e_tree"], G1137b, True)
    # the comparison with Rubi's own f and antiderivative (an encoding bug would show here)
    for name, val, want_small in [
            ("e(sin x) vs Rubi sin x (honest)", numeric_vs_sympy(sinT(X), sp.sin(x)), True),
            ("e(sin x) vs Rubi cos x", numeric_vs_sympy(sinT(X), sp.cos(x)), False),
            ("e(i -> -i outside exp: -sin x) vs Rubi sin x", numeric_vs_sympy(conj(sinT(X)),
                                                                            sp.sin(x)), False),
            ("G(2 sin x)' vs Rubi (sin x)'", numeric_vs_sympy(mul(TWO, sinT(X)), sp.sin(x),
                                                              deriv=True), False),
            ("G(atanh form)' vs Rubi ArcTanh(sin x)' (honest)",
             numeric_vs_sympy(atanhT(sinT(X)), sp.atanh(sp.sin(x)), deriv=True), True)]:
        good = (val < 1e-15) == want_small
        cases.append((f"rubi comparison {name}" if not want_small else f"honest rubi comparison {name}",
                      f"rel diff {val:.1e}", good))
        if not good:
            fails.append(name)
    # rule 14 / T5: the 11 Rubi-special entries are never produced
    for eid in SPECIAL:
        try:
            produce(eid, lines)
            cases.append((f"{eid} (Rubi-special) produced", "produced", False))
            fails.append(eid)
        except SystemExit:
            cases.append((f"{eid} (Rubi-special) never produced", "refused", True))
    ok = not fails
    for name, res, good in cases:
        print(f"{'ok  ' if good else 'FAIL'} {name}: {res}")
    neg_ = [c for c in cases if "honest" not in c[0]]
    print(f"selftest: {len(cases)} cases ({len(cases) - len(neg_)} honest controls, "
          f"{len(neg_)} negative controls); {len(cases) - len(fails)} as expected; "
          f"{'PASS' if ok else 'FAIL ' + ', '.join(fails)}")
    return ok


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--rubi-dir", default=str(DEFAULT_RUBI))
    ap.add_argument("--out", default=str(DEFAULT_OUT))
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("ids", nargs="*")
    a = ap.parse_args()
    lines = rubi_lines(a.rubi_dir)
    if a.selftest:
        sys.exit(0 if selftest(lines) else 1)
    out, bad = [], []
    for eid in a.ids or ELEMENTARY:
        P = produce(eid, lines)
        print(f"{eid}: exact {P['exact_ok']} numeric {P['numeric_max_rel_residual']:.1e} "
              f"e~f {P['e_vs_rubi_f']:.1e} G'~F' {P['G_prime_vs_rubi_G_prime']} "
              f"flags {P['log_relations']} size {P['size_e']}+{P['size_G']} "
              f"{'OK' if P['ok'] else 'NOT WRITTEN'}", file=sys.stderr)
        P.pop("e_tree"), P.pop("G_tree")
        (out if P["ok"] else bad).append(P)
    Path(a.out).parent.mkdir(parents=True, exist_ok=True)
    Path(a.out).write_text(json.dumps({"written": out, "not_written": bad}, indent=1))
    print(f"{len(out)} written, {len(bad)} not written -> {a.out}")
    sys.exit(0 if not bad else 1)


if __name__ == "__main__":
    main()
