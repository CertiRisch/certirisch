"""ADR 0020 S4 (signed off 2026-11-11): the torsion-certificate producer (untrusted), from the
spike's scratch producer (~/scratch/adr20/cubic_certs.py) and PARI checks (not used here).

For an integrand on y^2 = P (deg P = 3) that stage 2a and ADR 0013/0015 refuse because the
remainder c_r/y has residues in Q(sqrt d) of rank 1, produce a `TorCert`:
  - stage 2a's curve part (Bezout s, t for P), the Hermite part h = 0 (milestone 1's entries have
    simple poles off the branch points; anything else is refused), the remainder c_r = B*P = G/Dn;
  - Dn's Bezout pair (sD, tD); the places (alpha, beta) over the rational roots alpha of Dn, with
    beta = k*sqrt(d), and the residues n_i * e (rank 1);
  - the smallest odd prime p (up to 10^4, T7) with p not dividing d, d a square mod p (s), the
    model p-integral, and the smallest m <= p + 1 + 2 sqrt(p) with m*S in E_1(p) (exact
    arithmetic in Q(sqrt d), the same double-and-add as Lean's `nsmulPt`).
Lean decides: every certificate is re-checked by `checkTor` (Test/TorCorpus.lean).

Milestone 2 (route S, ADR 0020 amendment, signed off 2026-11-21 as draft v2b), `--half`: for the
43 even quartics `y^2 = P(x) = Q(x^2)` with integrand `B(x)*y`, `B = B~(x^2)`, `A = 0`, produce a
`TorHCert`: the quartic's curve part (Bezout s, t for P) and milestone 1's certificate for the
cubic `w^2 = u*Q(u)` with integrand `B~(u)/(2u) * w` (here with a Hermite part h, from
`hyp_log_producer.hermite_simple`). Lean computes that cubic itself (`halve`) and checks
everything (`checkHalf`, Test/TorHalfCorpus.lean).

Usage: ~/venvs/risch/bin/python -I scripts/tor_producer.py --selftest
       ~/venvs/risch/bin/python -I scripts/tor_producer.py --write   (writes Test/TorCorpus.lean)
       ~/venvs/risch/bin/python -I scripts/tor_producer.py --half --selftest
       ~/venvs/risch/bin/python -I scripts/tor_producer.py --half --write
                                                              (writes Test/TorHalfCorpus.lean)
"""
import math
import sys
from fractions import Fraction
from pathlib import Path

import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import hyp_frontend as H  # noqa: E402
from make_expcorpus import ELEMENTARY, split_top  # noqa: E402
from sympy.parsing.mathematica import parse_mathematica  # noqa: E402

x = H.x
RUBI = ROOT / "sources" / "rubi-algebraic"
PMAX = 10 ** 4          # T7: no certificate from primes <= 10^4 means stop and report
# milestone 1's corpus (ADR 0020, Scope): Rubi 1.3.2 Algebraic functions.m, lines 44-47, 311-314
CORPUS = [("1.3.2 Algebraic functions.m", n) for n in (44, 45, 46, 47, 311, 312, 313, 314)]


class Refuse(Exception):
    pass


# ---------------------------------------------------------------------------------------------
# Q(sqrt d), exactly
# ---------------------------------------------------------------------------------------------

class Q2:
    __slots__ = ("a", "b", "d")

    def __init__(self, a, b, d):
        self.a, self.b, self.d = Fraction(a), Fraction(b), Fraction(d)

    def __add__(self, o):
        return Q2(self.a + o.a, self.b + o.b, self.d)

    def __sub__(self, o):
        return Q2(self.a - o.a, self.b - o.b, self.d)

    def __neg__(self):
        return Q2(-self.a, -self.b, self.d)

    def __mul__(self, o):
        return Q2(self.a * o.a + self.d * self.b * o.b, self.a * o.b + self.b * o.a, self.d)

    def inv(self):
        n = self.a * self.a - self.d * self.b * self.b
        return Q2(self.a / n, -self.b / n, self.d)

    def __truediv__(self, o):
        return self * o.inv()

    def __eq__(self, o):
        return self.a == o.a and self.b == o.b

    def iszero(self):
        return self.a == 0 and self.b == 0


def c2(q, d):
    return Q2(q, 0, d)


# ---------------------------------------------------------------------------------------------
# The model and its group law: Lean's `addPt`, `nsmulPt`, `zsmulPt`, `pointS`, step for step
# ---------------------------------------------------------------------------------------------

def model(P):
    c = sp.Poly(P, x).all_coeffs()            # [c3, c2, c1, c0]
    c3, cc2, c1, c0 = (Fraction(int(sp.Rational(v).p), int(sp.Rational(v).q)) for v in c)
    return dict(a2=cc2, a4=c1 * c3, a6=c0 * c3 * c3, c3=c3)


def addPt(M, d, P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    (x1, y1), (x2, y2) = P1, P2
    if x1 == x2:
        if (y1 + y2).iszero():
            return None
        l = (c2(3, d) * x1 * x1 + c2(2 * M["a2"], d) * x1 + c2(M["a4"], d)) / (c2(2, d) * y1)
    else:
        l = (y2 - y1) / (x2 - x1)
    x3 = l * l - c2(M["a2"], d) - x1 - x2
    return (x3, -(y1 + l * (x3 - x1)))


def nsmulPt(M, d, P, k):
    if k == 0:
        return None
    Q = nsmulPt(M, d, addPt(M, d, P, P), k // 2)
    return Q if k % 2 == 0 else addPt(M, d, Q, P)


def negPt(P):
    return None if P is None else (P[0], -P[1])


def zsmulPt(M, d, P, n):
    return nsmulPt(M, d, P, n) if n >= 0 else negPt(nsmulPt(M, d, P, -n))


def pointS(M, d, places):
    acc = None
    for (al, be, n) in places:
        psi = (c2(M["c3"], d) * al, c2(M["c3"], d) * be)
        acc = addPt(M, d, acc, zsmulPt(M, d, psi, 2 * n))
    return acc


def pint(p, q):
    return q.denominator % p != 0


def modp(p, q):
    return (q.numerator * pow(q.denominator, -1, p)) % p


def inE1(p, s, R):
    """Lean's `inE1`: R != O, z = 1/x(R) = u + v sqrt d with u, v p-integral, u + v s = 0 mod p."""
    if R is None:
        return False
    xx = R[0]
    if xx.iszero():
        return False
    z = xx.inv()
    return pint(p, z.a) and pint(p, z.b) and (modp(p, z.a) + modp(p, z.b) * s) % p == 0


def is_prime(n):
    return n >= 2 and all(n % k for k in range(2, int(math.isqrt(n)) + 1))


def red_point(p, s, R):
    """The reduction of R mod the prime over p with sqrt d -> s (None: R reduces to O)."""
    if R is None:
        return None
    xx, yy = R
    if not all(pint(p, q) for q in (xx.a, xx.b, yy.a, yy.b)):
        return None
    return ((modp(p, xx.a) + modp(p, xx.b) * s) % p, (modp(p, yy.a) + modp(p, yy.b) * s) % p)


def add_mod(p, a2, a4, P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    (x1, y1), (x2, y2) = P1, P2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        l = (3 * x1 * x1 + 2 * a2 * x1 + a4) * pow(2 * y1, -1, p) % p
    else:
        l = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (l * l - a2 - x1 - x2) % p
    return (x3, (-(y1 + l * (x3 - x1))) % p)


def find_prime(M, d, S, pmax=PMAX):
    """The smallest odd prime (and s, m) passing Lean's `checkPrime`: the order m of S mod p in
    E(F_p) (fast), then the exact check m*S in E_1 (Lean's computation)."""
    for p in range(3, pmax + 1, 2):
        if not is_prime(p):
            continue
        if not pint(p, d) or modp(p, d) == 0:
            continue
        if not all(pint(p, M[k]) for k in ("a2", "a4", "a6")):
            continue
        roots = [r for r in range(p) if (r * r - modp(p, d)) % p == 0]
        if not roots:
            continue
        s = roots[0]
        a2, a4 = modp(p, M["a2"]), modp(p, M["a4"])
        Sb = red_point(p, s, S)
        m, R = 1, Sb
        bound = p + 1 + 2 * math.isqrt(p) + 2
        while R is not None and m <= bound:
            R = add_mod(p, a2, a4, R, Sb)
            m += 1
        if R is not None:
            continue                      # singular reduction or a bug: try the next prime
        if inE1(p, s, nsmulPt(M, d, S, m)):
            return (p, s, m)
    raise Refuse(f"producer: no odd prime <= {pmax} certifies (T7)")


# ---------------------------------------------------------------------------------------------
# The certificate
# ---------------------------------------------------------------------------------------------

def frac(v):
    v = sp.Rational(v)
    return Fraction(int(v.p), int(v.q))


def sqfree_part(q):
    """q = d * k^2 with d a squarefree integer (sign kept)."""
    q = frac(q)
    num, den = q.numerator * q.denominator, q.denominator   # q = num / den^2
    sgn = -1 if num < 0 else 1
    num = abs(num)
    d, k = 1, 1
    for pr, e in sp.factorint(num).items():
        d *= pr ** (e % 2)
        k *= pr ** (e // 2)
    return sgn * d, Fraction(k, den)


def produce(pr):
    P = sp.expand(pr.P)
    if sp.degree(P, x) != 3:
        raise Refuse("producer: deg P != 3 (milestone 2)")
    s, t, g = sp.gcdex(sp.Poly(P, x), sp.Poly(sp.diff(P, x), x))
    if g.degree() != 0:
        raise Refuse("producer: P not squarefree")
    s, t = s.as_expr() / g.LC(), t.as_expr() / g.LC()
    cr = sp.cancel(pr.B * P)                     # crOf with h = 0: (B - 0) * P
    G, Dn = sp.fraction(cr)
    Dn_p = sp.Poly(Dn, x)
    if Dn_p.degree() <= 0:
        raise Refuse("producer: no finite pole (stage 2a's class)")
    lc = Dn_p.LC()
    G, Dn = sp.expand(G / lc), sp.expand(Dn / lc)
    if sp.gcd(sp.Poly(Dn, x), sp.Poly(P, x)).degree() > 0 or \
            sp.gcd(sp.Poly(Dn, x), sp.Poly(sp.diff(Dn, x), x)).degree() > 0:
        raise Refuse("producer: a multiple pole or a pole at a branch point (Hermite part needed)")
    roots = sp.roots(sp.Poly(Dn, x), filter="Q")
    if sum(roots.values()) != sp.degree(Dn, x):
        raise Refuse("producer: an irrational pole (milestone 1 needs rational poles)")
    sD, tD, gD = sp.gcdex(sp.Poly(Dn, x), sp.Poly(sp.diff(Dn, x), x))
    sD, tD = sD.as_expr() / gD.LC(), tD.as_expr() / gD.LC()
    d = None
    rows = []
    for al in sorted(roots, key=lambda r: sp.Rational(r)):
        Pa = frac(P.subs(x, al))
        da, k = sqfree_part(Pa)
        if da == 1:
            raise Refuse("producer: a rational residue (ADR 0013's class)")
        if d is None:
            d = da
        elif da != d:
            raise Refuse("producer: residues in two quadratic fields (rank >= 2)")
        # residue G(al)/(Dn'(al) * k sqrt d) = rho * sqrt d, rho = G(al)/(Dn'(al) k d)
        rho = frac(G.subs(x, al)) / (frac(sp.diff(Dn, x).subs(x, al)) * k * d)
        rows.append((frac(al), k, rho))
    nums = [r[2].numerator for r in rows]
    dens = [r[2].denominator for r in rows]
    e = Fraction(math.gcd(*nums), math.lcm(*dens))
    places = [(al, k, int(rho / e)) for (al, k, rho) in rows]
    assert all(Fraction(n) * e == rho for (_, _, n), (_, _, rho) in zip(places, rows))
    M = model(P)
    qplaces = [(c2(al, d), Q2(0, k, d), n) for (al, k, n) in places]
    S = pointS(M, d, qplaces)
    prime = find_prime(M, d, S)
    return dict(s=s, t=t, sD=sD, tD=tD, d=d, places=places, e=e, prime=prime, S=S, M=M,
                qplaces=qplaces)


# ---------------------------------------------------------------------------------------------
# Lean text
# ---------------------------------------------------------------------------------------------

def lq(q):
    q = Fraction(q)
    return f"({q.numerator}/{q.denominator} : ℚ)" if q.denominator != 1 else f"({q.numerator} : ℚ)"


def lean_cert(c):
    pl = ", ".join(f"⟨⟨{lq(al)}, 0⟩, ⟨0, {lq(k)}⟩, {n}⟩" for (al, k, n) in c["places"])
    p, s, m = c["prime"]
    return (f"(⟨⟨{H.lean_lvl(c['s'])}, {H.lean_lvl(c['t'])}, 0, .sol 0⟩, {H.lean_lvl(c['sD'])}, "
            f"{H.lean_lvl(c['tD'])}, {lq(c['d'])},\n      [{pl}], ⟨0, {lq(c['e'])}⟩, ⟨{p}, {s}, {m}⟩⟩ : TorCert)")


HEADER = """import Risch

/-! Generated by scripts/tor_producer.py --write (ADR 0020 S4); do not edit by hand.
The 8 cubic entries of milestone 1 (Rubi 1.3.2 Algebraic functions.m, lines 44–47 and 311–314):
each certificate is the producer's (untrusted); `rischTor` with no other certificate decides. -/

open Risch Risch.G0 Risch.Hyp Risch.HypK Risch.Tor

local notation "X" => Lvl.x 0

def tkind {K : Type} [Field K] [DecidableEq K] [CharZero K] {i : HypInput} :
    TorResult K i → String
  | .base _ => "base"
  | .notElementaryTor .. => "notElementaryTor"
  | .refused _ _ _ w => s!"refused {repr w}"

/-- `rischTor` with no stage-2a, ADR 0013 or ADR 0015 certificate. -/
def trun (i : HypInput) (c : TorCert) : String :=
  tkind (rischTor (K := ℚ) (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => some c) i)
"""


def rubi_line(fname, n):
    ln = open(RUBI / fname, encoding="utf-8").read().splitlines()[n - 1].strip()
    p = split_top(ln)
    return p[0], parse_mathematica(p[0]), parse_mathematica(p[3])


def run_corpus():
    out, diffs = [], []
    for fname, n in CORPUS:
        text, f, F = rubi_line(fname, n)
        funcs = {type(a).__name__ for a in F.atoms(sp.Function)} | \
            {str(a.func) for a in F.atoms(sp.Function)}
        rubi = "special" if funcs - ELEMENTARY else "elementary"
        pr = H.translate(H.g0.parse(str(f)))
        c = produce(pr)
        if rubi == "elementary":
            diffs.append((fname, n, text))
        out.append((fname, n, text, pr, c, rubi))
        p, s, m = c["prime"]
        print(f"{fname}:{n}  {text}  d={c['d']} e={c['e']}√d places={c['places']} "
              f"prime=({p},{s},{m}) rubi={rubi}")
    return out, diffs


def write(rows):
    body = [HEADER]
    for fname, n, text, pr, c, _ in rows:
        body.append(f"\n-- {fname}:{n}  {text}\n#guard trun {H.lean_input(pr)}\n    "
                    f"{lean_cert(c)} == \"notElementaryTor\"")
    path = ROOT / "Test" / "TorCorpus.lean"
    path.write_text("".join(body) + "\n", encoding="utf-8")
    print(f"wrote {path.relative_to(ROOT)} ({len(rows)} guards)")


def selftest():
    """Negative controls (rule 9): the producer refuses what is out of milestone 1, and its own
    E_1 test rejects a wrong multiple; the 8 certificates pass its mirror of `checkPrime`."""
    bad = 0

    def chk(name, ok):
        nonlocal bad
        print(("ok   " if ok else "FAIL ") + name)
        bad += not ok

    rows, diffs = run_corpus()
    chk("8 corpus entries produce certificates", len(rows) == 8)
    chk("no rule-14 difference (Rubi special everywhere)", not diffs)
    for fname, n, _, _, c, _ in rows:
        p, s, m = c["prime"]
        M, d, S = c["M"], c["d"], c["S"]
        chk(f"{n}: m*S in E_1 at p = {p}", inE1(p, s, nsmulPt(M, d, S, m)))
        wrong = [k for k in range(1, m) if inE1(p, s, nsmulPt(M, d, S, k))]
        chk(f"{n}: no smaller multiple in E_1 (m minimal)", not wrong)
    # controls: out of the class
    for name, f, want in [
            ("rational residue (ADR 0013's class) refused", "1/((x - 2)*sqrt(x**3 + 1))", "rational"),
            ("quartic refused (milestone 2)", "1/((x + 3)*sqrt(x**4 + 1))", "deg P"),
            ("no finite pole refused (stage 2a)", "1/sqrt(x**3 + 1)", "no finite pole")]:
        try:
            produce(H.translate(H.g0.parse(f)))
            chk(name, False)
        except Refuse as ex:
            chk(name + f" ({ex})", want in str(ex))
    # control: a torsion point has no certificate (Q = (2, 3) on y^2 = x^3 + 1 has order 6)
    M = model(x ** 3 + 1)
    Q = (c2(2, -26), c2(3, -26))
    try:
        find_prime(M, Fraction(-26), Q, pmax=200)
        chk("torsion point refused", False)
    except Refuse:
        chk("torsion point refused", True)
    # control: the E_1 test rejects a wrong m (entry 44: m = 2 at p = 5)
    c0 = rows[0][4]
    chk("wrong m rejected by inE1", not inE1(5, 2, nsmulPt(c0["M"], c0["d"], c0["S"], 2)))
    print(f"{bad} failures")
    return 1 if bad else 0


# ---------------------------------------------------------------------------------------------
# Milestone 2 (route S): the halving u = x^2, w = x*y
# ---------------------------------------------------------------------------------------------

# the 43 quartic entries (ADR 0020, "Milestone 2 amendment: route S"; problems A-E)
HALF_CORPUS = (
    [("1.2.2.3 (d+e x^2)^m (a+b x^2+c x^4)^p.m", n) for n in
     (642, 643, 650, 663, 664, 665, 675, 676, 692, 693, 694, 702, 703, 704, 715, 716, 717, 726, 727,
      728, 744, 745, 746, 754, 756, 767, 768, 769, 778, 779, 780)] +
    [("1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m", n) for n in
     (611, 612, 613, 624, 625, 626, 639, 640, 641, 642, 643)] +
    [("1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m", 118)])


def even_sub(r):
    """r(x) even -> r~ with r(x) = r~(x^2); not even -> None."""
    n, dd = sp.fraction(sp.cancel(r))
    out = []
    for q in (n, dd):
        pp = sp.Poly(q, x)
        if any(k % 2 for (k,), c in pp.terms() if c != 0):
            return None
        out.append(sum(c * x ** (k // 2) for (k,), c in pp.terms()))
    return sp.cancel(out[0] / out[1])


def bezout(P):
    s, t, g = sp.gcdex(sp.Poly(P, x), sp.Poly(sp.diff(P, x), x))
    if g.degree() != 0:
        raise Refuse("producer: P not squarefree")
    return s.as_expr() / g.LC(), t.as_expr() / g.LC()


def produce_cubic(P3, B3, want_prime=True):
    """Milestone 1's certificate for `w^2 = P3`, integrand `B3*w`, with a Hermite part."""
    from hyp_log_producer import hermite_simple
    P3 = sp.expand(P3)
    if sp.degree(P3, x) != 3:
        raise Refuse("producer: the halved curve is not a cubic (deg P != 4)")
    s, t = bezout(P3)
    c = sp.cancel(B3 * P3)
    h, _ = hermite_simple(c, P3)
    if h is None:
        raise Refuse("producer: no Hermite part")
    cr = sp.cancel(c - (2 * P3 * sp.diff(h, x) + sp.diff(P3, x) * h) / 2)
    G, Dn = sp.fraction(cr)
    if sp.Poly(Dn, x).degree() <= 0:
        raise Refuse("producer: no finite pole (stage 2a's class)")
    lc = sp.Poly(Dn, x).LC()
    G, Dn = sp.expand(G / lc), sp.expand(Dn / lc)
    roots = sp.roots(sp.Poly(Dn, x), filter="Q")
    if sum(roots.values()) != sp.degree(Dn, x):
        raise Refuse("producer: an irrational pole")
    sD, tD, gD = sp.gcdex(sp.Poly(Dn, x), sp.Poly(sp.diff(Dn, x), x))
    sD, tD = sD.as_expr() / gD.LC(), tD.as_expr() / gD.LC()
    d, rows = None, []
    for al in sorted(roots, key=sp.Rational):
        da, k = sqfree_part(frac(P3.subs(x, al)))
        if da == 1:
            raise Refuse("producer: a rational residue (ADR 0013's class)")
        if d is None:
            d = da
        elif da != d:
            raise Refuse("producer: residues in two quadratic fields (rank >= 2)")
        rho = frac(G.subs(x, al)) / (frac(sp.diff(Dn, x).subs(x, al)) * k * d)
        rows.append((frac(al), k, rho))
    e = Fraction(math.gcd(*[r[2].numerator for r in rows]),
                 math.lcm(*[r[2].denominator for r in rows]))
    places = [(al, k, int(rho / e)) for (al, k, rho) in rows]
    assert all(Fraction(n) * e == rho for (_, _, n), (_, _, rho) in zip(places, rows))
    M = model(P3)
    qplaces = [(c2(al, d), Q2(0, k, d), n) for (al, k, n) in places]
    S = pointS(M, d, qplaces)
    prime = find_prime(M, d, S) if want_prime else None
    return dict(s=s, t=t, h=h, sD=sD, tD=tD, d=d, places=places, e=e, prime=prime, S=S, M=M)


def produce_half(pr):
    """The halved certificate for an even quartic (route S); refuses outside the class."""
    P, A, B = sp.expand(pr.P), sp.cancel(pr.A), sp.cancel(pr.B)
    if sp.degree(P, x) != 4:
        raise Refuse("producer: deg P != 4 (route S is for quartics)")
    if A != 0:
        raise Refuse("producer: a rational part A != 0")
    Q, Bt = even_sub(P), even_sub(B)
    if Q is None or Bt is None:
        raise Refuse("producer: P or B not even")
    curve = bezout(P)
    c = produce_cubic(sp.expand(x * Q), sp.cancel(Bt / (2 * x)))
    c["curve"] = curve
    return c


def lean_hcert(c):
    pl = ", ".join(f"⟨⟨{lq(al)}, 0⟩, ⟨0, {lq(k)}⟩, {n}⟩" for (al, k, n) in c["places"])
    p, s, m = c["prime"]
    s0, t0 = c["curve"]
    return (f"(⟨⟨{H.lean_lvl(s0)}, {H.lean_lvl(t0)}, 0, .sol 0⟩,\n    "
            f"(⟨⟨{H.lean_lvl(c['s'])}, {H.lean_lvl(c['t'])}, {H.lean_lvl(c['h'])}, .sol 0⟩, "
            f"{H.lean_lvl(c['sD'])}, {H.lean_lvl(c['tD'])}, {lq(c['d'])},\n      [{pl}], "
            f"⟨0, {lq(c['e'])}⟩, ⟨{p}, {s}, {m}⟩⟩ : TorCert)⟩ : TorHCert)")


HALF_HEADER = """import Risch

/-! Generated by scripts/tor_producer.py --half --write (ADR 0020 milestone 2, route S, S6); do
not edit by hand. The 43 even quartic entries (Rubi 1.2.2.3, 1.2.2.4, 1.2.2.7): each certificate
is the producer's (untrusted); `rischTorH` computes the cubic `halve inp` and decides. -/

open Risch Risch.G0 Risch.Hyp Risch.HypK Risch.Tor

local notation "X" => Lvl.x 0

def thkindC {K : Type} [Field K] [DecidableEq K] [CharZero K] {i : HypInput} :
    TorHResult K i → String
  | .base _ => "base"
  | .notElementaryTorH .. => "notElementaryTorH"
  | .refused _ _ _ w h => s!"refused {repr w} {repr h}"

/-- `rischTorH` with no stage-2a, ADR 0013 or ADR 0015 certificate; the quartic's `tor` part is
offered to milestone 1's `prodT` too (which refuses it: `deg P = 4`). -/
def trunHC (i : HypInput) (c : TorHCert) : String :=
  thkindC (rischTorH (K := ℚ) (fun _ => none) (fun _ => none) (fun _ => none)
    (fun _ => some c.tor) (fun _ => some c) i)
"""


def run_half():
    out, diffs = [], []
    for fname, n in HALF_CORPUS:
        text, f, F = rubi_line(fname, n)
        funcs = {type(a).__name__ for a in F.atoms(sp.Function)} | \
            {str(a.func) for a in F.atoms(sp.Function)}
        rubi = "special" if funcs - ELEMENTARY else "elementary"
        pr = H.translate(H.g0.parse(str(f)))
        c = produce_half(pr)
        if rubi == "elementary":
            diffs.append((fname, n, text))
        out.append((fname, n, text, pr, c, rubi))
        p, s, m = c["prime"]
        print(f"{fname.split()[0]}:{n}  {text}  d={c['d']} prime=({p},{s},{m}) rubi={rubi}",
              flush=True)
    return out, diffs


def write_half(rows):
    body = [HALF_HEADER]
    for fname, n, text, pr, c, _ in rows:
        p, _, m = c["prime"]
        body.append(f"\n-- {fname.split()[0]}:{n}  {text}   (d = {c['d']}, p = {p}, m = {m})\n"
                    f"#guard trunHC {H.lean_input(pr)}\n    {lean_hcert(c)} == \"notElementaryTorH\"")
    path = ROOT / "Test" / "TorHalfCorpus.lean"
    path.write_text("".join(body) + "\n", encoding="utf-8")
    print(f"wrote {path.relative_to(ROOT)} ({len(rows)} guards)")


def selftest_half():
    """Negative controls (rule 9) for `--half`: the 43 produce, `m` minimal at the certificate
    prime; out-of-class inputs are refused; a torsion divisor through the halving gets no prime."""
    bad = 0

    def chk(name, ok):
        nonlocal bad
        print(("ok   " if ok else "FAIL ") + name)
        bad += not ok

    rows, diffs = run_half()
    chk("43 corpus entries produce halved certificates", len(rows) == 43)
    chk("no rule-14 difference (Rubi special everywhere)", not diffs)
    ds = sorted({int(c["d"]) for *_, c, _ in rows})
    chk(f"the residue fields are the five of the ADR ({ds})", ds == [-385, -15, 51, 210, 1190])
    for fname, n, _, _, c, _ in rows:
        p, s, m = c["prime"]
        M, d, S = c["M"], c["d"], c["S"]
        ok = inE1(p, s, nsmulPt(M, d, S, m)) and \
            not any(inE1(p, s, nsmulPt(M, d, S, k)) for k in range(1, m))
        chk(f"{fname.split()[0]}:{n}: m = {m} minimal with m*S in E_1 at p = {p}", ok)
    for name, f, want in [
            ("P not even refused", "sqrt(x**4 + x + 2)/(5*x**2 + 7)**2", "not even"),
            ("B not even refused", "sqrt(x**4 + 3*x**2 + 2)/(5*x**2 + x + 7)**2", "not even"),
            ("a rational part refused", "x + sqrt(x**4 + 3*x**2 + 2)/(5*x**2 + 7)**2", "A != 0"),
            ("a cubic refused (milestone 1's class)", "1/((x + 3)*sqrt(x**3 + 1))", "deg P != 4"),
            ("degree 6 refused", "1/((x**2 + 3)*sqrt(x**6 + 1))", "deg P != 4")]:
        try:
            produce_half(H.translate(H.g0.parse(f)))
            chk(name, False)
        except Refuse as ex:
            chk(name + f" ({ex})", want in str(ex))
    # control: a torsion divisor through the halving (ADR 0020 Appendix D's iTor: the cubic u^3 + u,
    # S of order 2 in Q(sqrt 2)) gets no certificate
    pr = H.translate(H.g0.parse("sqrt(x**4 + 1)/(x**2 - 1)"))
    try:
        P, B = sp.expand(pr.P), sp.cancel(pr.B)
        c = produce_cubic(sp.expand(x * even_sub(P)), sp.cancel(even_sub(B) / (2 * x)),
                          want_prime=False)
        find_prime(c["M"], c["d"], c["S"], pmax=200)
        chk("torsion divisor through the halving refused", False)
    except Refuse as ex:
        chk(f"torsion divisor through the halving refused ({ex})", True)
    # control: the E_1 test rejects a wrong m (the first entry, m - 1)
    c0 = rows[0][4]
    p, s, m = c0["prime"]
    chk("wrong m rejected by inE1", m == 1 or not inE1(p, s, nsmulPt(c0["M"], c0["d"], c0["S"], m - 1)))
    print(f"{bad} failures")
    return 1 if bad else 0


def main(argv):
    if "--half" in argv:
        if "--selftest" in argv:
            return selftest_half()
        rows, diffs = run_half()
        if diffs:
            print("DIFFERENCE (rule 14): notElementaryTorH against a Rubi elementary answer:", diffs)
            return 1
        if "--write" in argv:
            write_half(rows)
        return 0
    if "--selftest" in argv:
        return selftest()
    rows, diffs = run_corpus()
    if diffs:
        print("DIFFERENCE (rule 14): notElementaryTor against a Rubi elementary answer:", diffs)
        return 1
    if "--write" in argv:
        write(rows)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
