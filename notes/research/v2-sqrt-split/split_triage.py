"""Untrusted planning triage (lead, 2026-11-10): Rubi's algebraic-file entries with several square
roots, split by the symmetries y_i -> -y_i into single-radical components.

Usage: ~/venvs/risch/bin/python -I split_triage.py ROOT [--selftest] [--json OUT] [--workers N]

For each parameter-free entry whose fractional powers all have exponent denominator 2 and whose
radicands are not all one field (sup_triage.py's "several radical fields"):
1. Radicands. sqrt(B) = (s/D)*sqrt(Q), Q = the squarefree part of num(B)*den(B) with its integer
   content's squarefree part (sign included); formal, branch-insensitive (as ADR 0009's rule 1 is
   not). A basis Q_1..Q_k by Gaussian elimination over F_2 on factor sets (irreducible factors,
   primes of the content, -1); a radicand in the span is written through the basis:
   sqrt(Q) = (1/r) * prod_{i in S} sqrt(Q_i), r^2 = prod Q_i / Q ("dependent").
2. The integrand in the multiquadratic algebra: sum_S c_S(x) * Y_S, Y_S = prod_{i in S} sqrt(Q_i),
   computed exactly (products; inverses through the 2^k conjugates and the norm).
3. Components: c_S * Y_S = c_S * s_S * sqrt(Q'_S), Q'_S the squarefree part of prod_{i in S} Q_i.
   Routed: S = {} -> rational (v1: integral); Q'_S constant -> a rational integrand times a
   constant sqrt (needs the constant field Q(sqrt c)); deg Q'_S <= 2 -> genus 0 (G0-Q's front end
   scripts/g0q_frontend.py; if it refuses, ADR 0012's scripts/g0k_frontend.py); deg >= 3 -> y^2 = P
   (stage 2a's producer, then ADR 0013's log producer). Each component's answer: integral,
   notElementary, or refused (with the reason).
4. Predicted answer for the entry (the splitting lemma): notElementary if some component is;
   integral if every component is; else refused. Compared with Rubi's (special -> presumed
   notElementary).
"""
import json, sys, signal
from collections import Counter
from pathlib import Path
from itertools import combinations
import sympy as sp

ROOT = Path(sys.argv[1]).resolve()
sys.path.insert(0, str(ROOT / "scripts"))
from make_expcorpus import ELEMENTARY, split_top  # noqa: E402
from sympy.parsing.mathematica import parse_mathematica  # noqa: E402

x = sp.Symbol("x")


class Out(Exception):
    pass


# ------------------------------------------------------------------ radicands and the basis

def sqf_radicand(B):
    """sqrt(B) = m * sqrt(Q): (m, Q, factor set of Q)."""
    num, den = sp.fraction(sp.cancel(B))
    nd = sp.Poly(sp.expand(num * den), x)
    cont, prim = nd.primitive()
    cont = sp.Rational(cont)
    if nd.LC() < 0:
        cont, prim = -cont, -prim
    # content: p/q -> squarefree integer part
    cn, cd = sp.fraction(cont)
    ci = sp.Integer(cn * cd)
    sgn = -1 if ci < 0 else 1
    fi = sp.factorint(abs(ci))
    csf = sgn * sp.Mul(*[p for p, e in fi.items() if e % 2])
    csq = sp.sqrt(sp.Rational(abs(ci)) / abs(csf)) / cd
    sq = sp.sqf_list(prim)
    Qp, Sp = sp.Integer(1), sp.Integer(1)
    facs = set()
    for fac, mult in sq[1]:
        fe = fac.as_expr()
        if mult % 2:
            Qp *= fe
            for g, _ in sp.factor_list(fe, x)[1]:
                facs.add(("poly", str(sp.Poly(g, x).monic().as_expr())))
        Sp *= fe ** (mult // 2)
    Q = sp.expand(csf * Qp)
    if sgn < 0:
        facs.add(("sign", -1))
    for p, e in fi.items():
        if e % 2:
            facs.add(("prime", int(p)))
    m = csq * Sp / den            # sqrt(num/den) = sqrt(num*den)/den
    return sp.cancel(m), Q, frozenset(facs)


class Basis:
    def __init__(self):
        self.Q, self.F = [], []           # basis radicands, their factor sets
        self.rows = []                    # (pivot factor, reduced set, combination subset)

    def express(self, F):
        """Reduce F against the basis: (residual set, subset S with F = xor of F_i over S)."""
        cur, S = set(F), set()
        for piv, red, comb in self.rows:
            if piv in cur:
                cur ^= red
                S ^= comb
        return cur, S

    def add(self, Q, F):
        cur, S = self.express(F)
        if not cur:
            return S, False
        i = len(self.Q)
        self.Q.append(Q); self.F.append(F)
        piv = min(cur, key=str)
        S2 = S | {i}
        # new row: xor of F_j (j in S2) == cur
        self.rows.append((piv, frozenset(cur), frozenset(S2)))
        return {i}, True


# ------------------------------------------------------------------ the multiquadratic algebra

class MQ:
    def __init__(self, Qs, terms):
        self.Qs, self.t = Qs, {k: v for k, v in terms.items() if v != 0}

    @staticmethod
    def const(Qs, c):
        return MQ(Qs, {frozenset(): c})

    def __add__(self, o):
        t = dict(self.t)
        for k, v in o.t.items():
            t[k] = sp.cancel(t.get(k, 0) + v)
        return MQ(self.Qs, t)

    def __neg__(self):
        return MQ(self.Qs, {k: -v for k, v in self.t.items()})

    def __mul__(self, o):
        t = {}
        for S, a in self.t.items():
            for T, b in o.t.items():
                f = a * b
                for i in S & T:
                    f = f * self.Qs[i]
                K = S ^ T
                t[K] = t.get(K, 0) + f
        return MQ(self.Qs, {k: sp.cancel(v) for k, v in t.items()})

    def conj(self, J):
        return MQ(self.Qs, {S: (-v if len(S & J) % 2 else v) for S, v in self.t.items()})

    def inv(self):
        k = len(self.Qs)
        Js = [frozenset(c) for r in range(1, k + 1) for c in combinations(range(k), r)]
        prod = MQ.const(self.Qs, sp.Integer(1))
        for J in Js:
            prod = prod * self.conj(J)
        N = self * prod
        if set(N.t) - {frozenset()} or not N.t:
            raise Out("norm not rational (a bug) or zero")
        n = N.t[frozenset()]
        return MQ(self.Qs, {S: sp.cancel(v / n) for S, v in prod.t.items()})

    def __pow__(self, e):
        if e < 0:
            return self.inv() ** (-e)
        r = MQ.const(self.Qs, sp.Integer(1))
        for _ in range(e):
            r = r * self
        return r


def to_mq(e, Qs, sqrt_of):
    if e == x or e.is_Number:
        return MQ.const(Qs, e)
    if e.is_Add:
        r = MQ.const(Qs, sp.Integer(0))
        for a in e.args:
            r = r + to_mq(a, Qs, sqrt_of)
        return r
    if e.is_Mul:
        r = MQ.const(Qs, sp.Integer(1))
        for a in e.args:
            r = r * to_mq(a, Qs, sqrt_of)
        return r
    if e.is_Pow:
        b, p = e.base, e.exp
        if p.is_Integer:
            return to_mq(b, Qs, sqrt_of) ** int(p)
        if p.is_Rational and p.q == 2:
            # b^(a/2) = b^((a-1)/2) * sqrt(b)
            base = MQ.const(Qs, sp.cancel(b)) ** ((int(p.p) - 1) // 2)
            return base * sqrt_of(b)
    raise Out("not a square-root expression")


# ------------------------------------------------------------------ routing a component

def route(text, deg, timeout=240):
    """(answer, reason) for one single-radical component integrand (SymPy text)."""
    def al(*_):
        raise TimeoutError
    signal.signal(signal.SIGALRM, al); signal.alarm(timeout)
    try:
        if deg <= 2:
            import g0q_frontend as G
            try:
                G.translate(text)
                return "integral", "G0-Q"
            except G.Refuse as r:
                import g0k_frontend as GK
                try:
                    P = GK.translate_k(text)
                    return "integral", f"G0K over Q(sqrt {P.d})" if hasattr(P, "d") else "G0K"
                except Exception as ex:  # noqa: BLE001
                    return "refused", "genus 0: " + str(r)[:50] + " / G0K: " + str(ex)[:40]
        import hyp_frontend as H
        import hyp_log_producer as HL
        try:
            pr = H.translate(H.g0.parse(text))
        except H.Refuse as r:
            return "refused", "Hyp front end: " + str(r)[:60]
        try:
            c, cr = H.produce(pr)
            exp = H.expected(pr, c, cr)
            if exp in ("integral", "notElementary"):
                return exp, "stage 2a"
        except H.Refuse:
            pass
        k, cert, why = HL.certify(pr.P, pr.B)
        if k == "integral":
            return "integral", "stage 2b-1 (log)"
        if k == "notElementary":
            return "notElementary", "stage 2b-1 (log + remainder)"
        return "refused", "Hyp: " + why[:50]
    except TimeoutError:
        return "refused", f"timeout {timeout} s"
    except Exception as ex:  # noqa: BLE001
        return "refused", "error " + type(ex).__name__
    finally:
        signal.alarm(0)


def split(f):
    pows = [p for p in f.atoms(sp.Pow) if not p.exp.is_Integer]
    if not pows or any(not (p.exp.is_Rational and p.exp.q == 2) for p in pows):
        raise Out("not square roots only")
    for p in pows:
        if any(not q.exp.is_Integer for q in p.base.atoms(sp.Pow)):
            raise Out("nested radical")
    if f.atoms(sp.Function) or f.has(sp.E, sp.pi, sp.I):
        raise Out("not algebraic")
    basis, rep, dependent, branch = Basis(), {}, False, False
    for p in sorted({q.base for q in pows}, key=str):
        m, Q, F = sqf_radicand(p)
        if not m.is_constant():
            branch = True
        if not F:                         # a perfect square: sqrt(B) = m (branch-sensitive)
            rep[p] = (m, frozenset(), sp.Integer(1)); branch = True
            continue
        S, new = basis.add(Q, F)
        if not new:
            dependent = True
        rep[p] = (m, frozenset(S), Q)
    Qs = basis.Q
    if len(Qs) < 1:
        raise Out("no radical after reduction")

    def sqrt_of(b):
        m, S, Q = rep[b]
        prodQ = sp.Mul(*[Qs[i] for i in S]) if S else sp.Integer(1)
        r2 = sp.cancel(prodQ / Q) if S else sp.Integer(1)
        r = sp.sqrt(r2)
        r = sp.cancel(sp.factor(r))
        if not sp.cancel(r ** 2 - r2) == 0 or r.has(sp.sqrt(sp.Symbol("_")).func):
            raise Out("dependent radicand: square root not rational")
        return MQ(Qs, {S: sp.cancel(m / r)})
    g = to_mq(f, Qs, sqrt_of)
    comps = []
    for S, c in sorted(g.t.items(), key=lambda kv: sorted(kv[0])):
        if not S:
            comps.append(dict(S=[], kind="rational", text=str(c)))
            continue
        prodQ = sp.Mul(*[Qs[i] for i in S])
        _, Qp, F = sqf_radicand(prodQ)
        mp_, _, _ = sqf_radicand(prodQ)
        deg = 0 if not F else int(sp.degree(Qp, x))
        if all(t[0] != "poly" for t in F):
            comps.append(dict(S=sorted(S), kind="constant sqrt", text=f"({c})*sqrt({Qp})"))
            continue
        comps.append(dict(S=sorted(S), kind="genus 0" if deg <= 2 else "y^2 = P",
                          deg=deg, text=f"({sp.cancel(c * mp_)})*sqrt({Qp})"))
    return dict(k=len(Qs), Q=[str(q) for q in Qs], dependent=dependent, branch=branch, comps=comps)


def predict(answers):
    if any(a == "notElementary" for a in answers):
        return "notElementary"
    if all(a == "integral" for a in answers):
        return "integral"
    return "refused"


def one(item):
    fname, line, text, ftxt, rubi = item
    row = dict(file=fname, line=line, mathematica=text, rubi=rubi)
    try:
        f = sp.sympify(ftxt)
        sp_ = split(f)
        row.update(k=sp_["k"], Q=sp_["Q"], dependent=sp_["dependent"], branch=sp_["branch"])
        ans = []
        for c in sp_["comps"]:
            if c["kind"] == "rational":
                c["answer"], c["by"] = "integral", "v1 (rational)"
            elif c["kind"] == "constant sqrt":
                c["answer"], c["by"] = "refused", "constant sqrt: needs Q(sqrt c) constants"
            else:
                c["answer"], c["by"] = route(c["text"], c["deg"])
            ans.append(c["answer"])
        row["comps"] = sp_["comps"]
        row["predicted"] = predict(ans)
    except Out as o:
        row["predicted"], row["why"] = "out", str(o)
    except Exception as ex:  # noqa: BLE001
        row["predicted"], row["why"] = "out", "error " + type(ex).__name__
    return row


def entries():
    for path in sorted((ROOT / "sources" / "rubi-algebraic").glob("*.m")):
        for lineno, ln in enumerate(open(path, encoding="utf-8"), start=1):
            ln = ln.strip()
            if not (ln.startswith("{") and ln.endswith("}")):
                continue
            p = split_top(ln)
            if len(p) != 4 or p[1] != "x":
                continue
            try:
                f, F = parse_mathematica(p[0]), parse_mathematica(p[3])
            except Exception:  # noqa: BLE001
                continue
            if f.free_symbols != {x}:
                continue
            yield path.name, lineno, p[0], f, F


def selftest():
    bad = 0
    def chk(name, got, want):
        nonlocal bad
        print(("ok   " if got == want else "FAIL ") + f"{name}: {got} (want {want})")
        bad += got != want
    # splitting is exact: recombine numerically
    import random
    for s in ["sqrt(x)/sqrt(x+1)", "1/(sqrt(x)+sqrt(x+1))", "sqrt(x**3+1)*sqrt(x) + 1/sqrt(x**2+1)",
              "1/(sqrt(1-x)*sqrt(1+x))", "sqrt(2)*sqrt(x)/(sqrt(3)+sqrt(x))"]:
        f = sp.sympify(s); sp_ = split(f)
        tot = sum(sp.sympify(c["text"].replace("sqrt", "sqrt")) for c in sp_["comps"])
        v = random.uniform(0.3, 0.7)
        chk("recombine " + s, abs(complex(tot.subs(x, v)) - complex(f.subs(x, v))) < 1e-10, True)
    chk("dependent sqrt(x**2+x)", split(sp.sympify("sqrt(x)*sqrt(x+1)+sqrt(x**2+x)"))["dependent"], True)
    f = sp.sympify("sqrt(x)/sqrt(x+1)+1/sqrt(x**2+x)"); tot = sum(sp.sympify(c["text"]) for c in split(f)["comps"])
    chk("recombine dependent", abs(complex(tot.subs(x, 0.4)) - complex(f.subs(x, 0.4))) < 1e-10, True)
    chk("independent sqrt(x),sqrt(x+1)", split(sp.sympify("sqrt(x)*sqrt(x+1)"))["k"], 2)
    # 1/(sqrt(1-x)*sqrt(1+x)): one component sqrt(1-x^2) (genus 0): integral
    r = one(("t", 0, "", "1/(sqrt(1-x)*sqrt(1+x))", "elementary"))
    chk("predict 1/(sqrt(1-x)sqrt(1+x))", r["predicted"], "integral")
    # negative control: a component of genus 1 with no elementary integral -> notElementary
    r = one(("t", 0, "", "sqrt(x)*sqrt(x**2+1)/(x**3+x) + 1/sqrt(x+1)", "special"))
    chk("predict sqrt(x)sqrt(x^2+1)/(x^3+x)+...", r["predicted"], "notElementary")
    return bad


def main():
    if "--selftest" in sys.argv:
        return 1 if selftest() else 0
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    sel = json.load(open(sys.argv[sys.argv.index("--sel") + 1]))
    keys = {(r["file"], r["line"]) for r in sel}
    items = []
    for fname, line, text, f, F in entries():
        if (fname, line) not in keys:
            continue
        funcs = {fn.func.__name__ for fn in F.find(lambda e: e.is_Function)}
        items.append((fname, line, text, str(f), "special" if funcs - ELEMENTARY else "elementary"))
    nw = int(sys.argv[sys.argv.index("--workers") + 1]) if "--workers" in sys.argv else 4
    from multiprocessing import Pool
    with Pool(nw) as pool:
        rows = pool.map(one, items, chunksize=1)
    Path(sys.argv[sys.argv.index("--json") + 1]).write_text(json.dumps(rows, indent=1))
    print(len(rows), "entries")
    print(Counter((r["predicted"], r["rubi"]) for r in rows))


if __name__ == "__main__":
    sys.exit(main())
