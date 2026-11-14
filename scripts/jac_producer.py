"""ADR 0023 J5i (signed off 2026-11-12, v3 final): the residue-witness producer for genus g >= 2
(untrusted), from ADR 0020's `tor_producer.py`.

For an integrand on y^2 = P (deg P odd, >= 5) whose remainder c_r/y has residues in Q(sqrt d) of
rank 1 (or rational residue data, with `d = -1`: `ratRes`), produce ADR 0020's residue witnesses `TorCert` in `canonRes` form:
  - stage 2a's curve part (Bezout s, t for P), the Hermite part h = 0 (simple poles off the branch
    points only; anything else is refused), the remainder c_r = B*P = G/Dn;
  - Dn's Bezout pair (sD, tD); the places (alpha, beta) over the rational roots alpha of Dn, with
    beta = k*sqrt(d), d the squarefree integer of the field, and the residues n_i * e (rank 1),
    gcd(n_i) = 1 (`canonRes`);
  - no prime: the genus-g step computes everything else itself (`torsionOrder`, `searchJac`; rule
    9c), with the default bounds `defaultJacBounds` (the lead's answer 1: maxP = 31, maxK = 12,
    maxN = 60).
Lean decides: `rischJac` re-checks the witnesses (`checkRes`) and runs the search
(Test/JacCorpus.lean, generated here; its expected answers are Lean's, recorded once).

The inputs are synthetic (ADR 0023, "Corpus impact": no corpus entry is a genus >= 2 hyperelliptic
integrand that needs a refutation): the path test, an irrational residue, a torsion control and a
genus-3 curve.

Usage: ~/venvs/risch/bin/python -I scripts/jac_producer.py --selftest
       ~/venvs/risch/bin/python -I scripts/jac_producer.py --write   (writes Test/JacCorpus.lean)
"""
import math
import sys
from fractions import Fraction
from pathlib import Path

import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import hyp_frontend as H  # noqa: E402
from tor_producer import Refuse, frac, sqfree_part, lq  # noqa: E402

x = H.x

# (name, integrand, the answer Lean gives with `defaultJacBounds`, recorded once from Lean)
INPUTS = [
    ("path test, genus 2, rational residue data", "1/((x - 1)*sqrt(x**5 - x + 1))", "notElementaryJac"),
    ("irrational residue, genus 2, d = -29", "1/((x + 2)*sqrt(x**5 - x + 1))", "notElementaryJac"),
    ("torsion control, genus 2: D of order 5", "1/(x*sqrt(x**5 + 1))",
     "refused Risch.Jac.JacRefuse.torsion 5"),
    ("genus 3 (t8 g3-3), rational residue data",
     "1/(x*sqrt(x**7 - 2*x**6 + 2*x**5 - 2*x**4 + x**3 + x**2 + 2*x + 4))", "notElementaryJac"),
]


def produce(pr):
    P = sp.expand(pr.P)
    n = sp.degree(P, x)
    if n % 2 == 0 or n < 5:
        raise Refuse("producer: deg P must be odd and >= 5 (genus >= 2; genus 1 is ADR 0020's)")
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
        raise Refuse("producer: an irrational pole (rational poles only)")
    sD, tD, gD = sp.gcdex(sp.Poly(Dn, x), sp.Poly(sp.diff(Dn, x), x))
    sD, tD = sD.as_expr() / gD.LC(), tD.as_expr() / gD.LC()
    d = None
    rows = []
    for al in sorted(roots, key=lambda r: sp.Rational(r)):
        da, k = sqfree_part(frac(P.subs(x, al)))
        if d is None:
            d = da
        elif da != d:
            raise Refuse("producer: residues in two quadratic fields (rank >= 2)")
        if da == 1:      # rational residue data: rho = G(al)/(Dn'(al) k), real
            rho = frac(G.subs(x, al)) / (frac(sp.diff(Dn, x).subs(x, al)) * k)
        else:            # residue rho * sqrt d, rho = G(al)/(Dn'(al) k d)
            rho = frac(G.subs(x, al)) / (frac(sp.diff(Dn, x).subs(x, al)) * k * d)
        rows.append((frac(al), k, rho))
    rational = d == 1
    if rational:
        d = -1           # `ratRes`: d plays no role; any squarefree non-square integer (canonRes)
    nums = [r[2].numerator for r in rows]
    dens = [r[2].denominator for r in rows]
    e = Fraction(math.gcd(*nums), math.lcm(*dens))
    places = [(al, k, int(rho / e)) for (al, k, rho) in rows]
    assert all(Fraction(n) * e == rho for (_, _, n), (_, _, rho) in zip(places, rows))
    return dict(s=s, t=t, sD=sD, tD=tD, d=d, places=places, e=e, rational=rational)


def canon_ok(c):
    """The producer's mirror of `canonRes`: d a squarefree integer, gcd(n_i) = 1."""
    d = Fraction(c["d"])
    sqf = d.denominator == 1 and all(e == 1 for e in sp.factorint(abs(d.numerator)).values())
    return sqf and math.gcd(*[abs(n) for (_, _, n) in c["places"]]) == 1


def lean_cert(c):
    if c["rational"]:
        pl = ", ".join(f"⟨⟨{lq(al)}, 0⟩, ⟨{lq(k)}, 0⟩, {n}⟩" for (al, k, n) in c["places"])
        e = f"⟨{lq(c['e'])}, 0⟩"
    else:
        pl = ", ".join(f"⟨⟨{lq(al)}, 0⟩, ⟨0, {lq(k)}⟩, {n}⟩" for (al, k, n) in c["places"])
        e = f"⟨0, {lq(c['e'])}⟩"
    return (f"(⟨⟨{H.lean_lvl(c['s'])}, {H.lean_lvl(c['t'])}, 0, .sol 0⟩, {H.lean_lvl(c['sD'])}, "
            f"{H.lean_lvl(c['tD'])}, {lq(c['d'])},\n      [{pl}], {e}, ⟨0, 0, 0⟩⟩ : TorCert)")


HEADER = """import Risch

/-! Generated by scripts/jac_producer.py --write (ADR 0023 J5i); do not edit by hand.
Synthetic genus-`g` inputs (ADR 0023, "Corpus impact"): the residue witnesses are the producer's
(untrusted); `rischJac` with no other certificate and the default bounds `defaultJacBounds`
decides: it re-checks the witnesses (`checkRes`), enumerates torsion and searches. -/

open Risch Risch.G0 Risch.Hyp Risch.HypK Risch.Tor Risch.Jac

local notation "X" => Lvl.x 0

def jkind {K : Type} [Field K] [DecidableEq K] [CharZero K] {i : HypInput} :
    JacResult K i → String
  | .base _ => "base"
  | .notElementaryJac .. => "notElementaryJac"
  | .refused _ w => s!"refused {repr w}"

/-- `rischJac` with no stage-2a, ADR 0013, ADR 0015 or ADR 0020 certificate. -/
def jrun (i : HypInput) (c : TorCert) : String :=
  jkind (rischJac (K := ℚ) (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none)
    (fun _ => some c) defaultJacBounds i)
"""


def run_inputs():
    out = []
    for name, f, want in INPUTS:
        pr = H.translate(H.g0.parse(f))
        c = produce(pr)
        out.append((name, f, pr, c, want))
        print(f"{name}: d={c['d']} e={c['e']}√d places={c['places']} canon={canon_ok(c)}")
    return out


def write(rows):
    body = [HEADER]
    for name, f, pr, c, want in rows:
        body.append(f"\n-- {name}: ∫ {f}\n#guard jrun {H.lean_input(pr)}\n    "
                    f"{lean_cert(c)} == \"{want}\"")
    path = ROOT / "Test" / "JacCorpus.lean"
    path.write_text("".join(body) + "\n", encoding="utf-8")
    print(f"wrote {path.relative_to(ROOT)} ({len(rows)} guards)")


def selftest():
    """Negative controls (rule 9): the producer refuses what is out of the class, and its
    witnesses are canonical."""
    bad = 0

    def chk(name, ok):
        nonlocal bad
        print(("ok   " if ok else "FAIL ") + name)
        bad += not ok

    rows = run_inputs()
    chk(f"{len(INPUTS)} inputs produce witnesses", len(rows) == len(INPUTS))
    for name, _, _, c, _ in rows:
        chk(f"{name}: canonical (canonRes mirror)", canon_ok(c))
    chk("canonRes mirror rejects d = -18", not canon_ok(dict(d=-18, places=[(0, 1, 1)])))
    chk("canonRes mirror rejects gcd 2", not canon_ok(dict(d=-2, places=[(0, 1, 2), (1, 1, 4)])))
    for name, f, want in [
            ("residues in two fields refused (rank 2)", "1/((x - 1)*(x + 2)*sqrt(x**5 + 1))", "two quadratic"),
            ("genus 1 refused (ADR 0020's class)", "1/((x + 3)*sqrt(x**3 + 1))", "deg P"),
            ("even degree refused", "1/((x + 3)*sqrt(x**6 + 1))", "deg P"),
            ("no finite pole refused (stage 2a)", "1/sqrt(x**5 - x + 1)", "no finite pole")]:
        try:
            produce(H.translate(H.g0.parse(f)))
            chk(name, False)
        except Refuse as ex:
            chk(name + f" ({ex})", want in str(ex))
    print(f"{bad} failures")
    return 1 if bad else 0


def main(argv):
    if "--selftest" in argv:
        return selftest()
    rows = run_inputs()
    if "--write" in argv:
        write(rows)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
