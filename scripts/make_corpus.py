"""Generate corpus/rational.json: the task-11 corpus of 50 rational integrands.

Each entry records its source (printed page numbers of the editions in
sources/SOURCES.md), the numerator and denominator *as given* (no common
factors are cancelled, so unreduced inputs stay unreduced), and the outcome
class the source implies, where it implies one:
  "integral"                 every residue is rational,
  "needsAlgebraicExtension"  some residue is irrational,
  null                       not stated by the source.

SymPy is used here only to expand the expressions into exact coefficient
lists (lowest degree first). Run with ~/venvs/risch/bin/python.
"""

import json
from pathlib import Path

from sympy import Poly, Rational as Q, symbols, sympify

x = symbols("x")

B = "Bronstein, Symbolic Integration I, 2nd ed."
T = "Bronstein, Symbolic Integration Tutorial"
G = "Geddes-Czapor-Labahn, Algorithms for Computer Algebra"
S = "SymPy 1.14.0 sympy/integrals/tests/test_rationaltools.py"
H = "hand-written edge case"

INT, EXT = "integral", "needsAlgebraicExtension"

# (id, source, numerator, denominator, expected class)
ENTRIES = [
    # Bronstein, Chapter 2
    ("B-2.1.3", f"{B}, Ex. 2.1.3, p.38; also {G}, Ex. 11.2, p.481", "1", "x**3 + x", INT),
    ("B-2.2.1", f"{B}, Ex. 2.2.1, pp.40-41; also {S}",
     "x**7 - 24*x**4 - 4*x**2 + 8*x - 8", "x**8 + 6*x**6 + 12*x**4 + 8*x**2", INT),
    ("B-2.4.1", f"{B}, Ex. 2.4.1, p.48; also {G}, Exercise 16, p.509, and {S}",
     "x**4 - 3*x**2 + 6", "x**6 - 5*x**4 + 5*x**2 + 4", EXT),
    ("B-2.5.2", f"{B}, Ex. 2.5.2, p.53, and Ex. 2.7.2, p.58; also {S}",
     "36", "x**5 - 2*x**4 - 2*x**3 + 4*x**2 + x - 2", INT),
    ("B-Exc2.1", f"{B}, Exercise 2.1, p.72; also {G}, Exercise 4, p.508, and {S}",
     "x**5 - x**4 + 4*x**3 + x**2 - x + 5", "x**4 - 2*x**3 + 5*x**2 - 4*x + 4", EXT),
    ("B-Exc2.2", f"{B}, Exercise 2.2, p.72; also {G}, Exercise 12, p.509",
     "8*x**9 + x**8 - 12*x**7 - 4*x**6 - 26*x**5 - 6*x**4 + 30*x**3 + 23*x**2 - 2*x - 7",
     "x**10 - 2*x**8 - 2*x**7 - 4*x**6 + 7*x**4 + 10*x**3 + 3*x**2 - 4*x - 2", None),
    ("B-Exc2.3", f"{B}, Exercise 2.3, p.72",
     "72*x**7 + 256*x**6 - 192*x**5 - 1280*x**4 - 312*x**3 + 1440*x**2 + 576*x - 96",
     "9*x**8 + 36*x**7 - 32*x**6 - 252*x**5 - 78*x**4 + 468*x**3 + 288*x**2 - 108*x + 9", None),
    ("B-Exc2.4", f"{B}, Exercise 2.4, p.72", "1", "1 + x**4", EXT),
    ("B-Exc2.8", f"{B}, Exercise 2.8, p.73 (3/(5 - 4 cos x) after u = tan(x/2))",
     "6", "1 + 9*x**2", EXT),
    # Geddes-Czapor-Labahn, Chapter 11
    ("G-11.1", f"{G}, Ex. 11.1, p.481", "-1", "x**2 + 2*x + 1", INT),
    ("G-11.3", f"{G}, Ex. 11.3, p.481, and Ex. 11.9, p.500", "1", "x**2 - 2", EXT),
    ("G-11.4", f"{G}, Ex. 11.4, pp.485-486, and Ex. 11.6, p.490",
     "441*x**7 + 780*x**6 - 2861*x**5 + 4085*x**4 + 7695*x**3 + 3713*x**2 - 43253*x + 24500",
     "9*x**6 + 6*x**5 - 65*x**4 + 20*x**3 + 135*x**2 - 154*x + 49", INT),
    ("G-11.5", f"{G}, Ex. 11.5, p.486, Ex. 11.7, p.491, Ex. 11.10, p.502",
     "36*x**6 + 126*x**5 + 183*x**4 + 13807*x**3/6 - 407*x**2 - 3242*x/5 + 3044/15",
     "(x**2 + 7*x/6 + 1/3)**2*(x - 2/5)**3", INT),
    ("G-11.11", f"{G}, Ex. 11.11 (Tobey), pp.502-503",
     "7*x**13 + 10*x**8 + 4*x**7 - 7*x**6 - 4*x**3 - 4*x**2 + 3*x + 3",
     "x**14 - 2*x**8 - 2*x**7 - 2*x**4 - 4*x**3 - x**2 + 2*x + 1", EXT),
    ("G-11.12", f"{G}, Ex. 11.12, pp.505-507",
     "6*x**5 + 6*x**4 - 8*x**3 - 18*x**2 + 8*x + 8",
     "x**6 - 5*x**4 - 8*x**3 - 2*x**2 + 2*x + 1", EXT),
    ("G-11.13", f"{G}, Ex. 11.13, p.507",
     "2*x**5 - 19*x**4 + 60*x**3 - 159*x**2 + 50*x + 11",
     "x**6 - 13*x**5 + 58*x**4 - 85*x**3 - 66*x**2 - 17*x + 1", EXT),
    ("G-Exc13", f"{G}, Exercise 13, p.509",
     "6*x**7 + 7*x**6 - 38*x**5 - 53*x**4 + 40*x**3 + 96*x**2 - 38*x - 39",
     "x**8 - 10*x**6 - 8*x**5 + 23*x**4 + 42*x**3 + 11*x**2 - 10*x - 5", None),
    # SymPy test_rationaltools.py (test_ratint, test_ratint_logpart, test_issue_*)
    ("S-zero", f"{S}, test_ratint", "0", "1", INT),
    ("S-const", f"{S}, test_ratint", "7", "1", INT),
    ("S-x", f"{S}, test_ratint", "x", "1", INT),
    ("S-poly", f"{S}, test_ratint", "8*x**7 + 2*x + 1", "1", INT),
    ("S-log1", f"{S}, test_ratint", "1", "x + 1", INT),
    ("S-cancel", f"{S}, test_ratint (unreduced (x^3 - x)/(x - 1))", "x**3 - x", "x - 1", INT),
    ("S-atan", f"{S}, test_ratint", "1", "x**2 + 1", EXT),
    ("S-2.2.1-scaled", f"{S}, test_ratint (x^3 f/(x g) for Bronstein Ex. 2.2.1, unreduced)",
     "x**3*(x**7 - 24*x**4 - 4*x**2 + 8*x - 8)", "x*(x**8 + 6*x**6 + 12*x**4 + 8*x**2)", EXT),
    ("S-cyclo3", f"{S}, test_ratint", "1", "x**2 + x + 1", EXT),
    ("S-cube", f"{S}, test_ratint", "1", "x**3 + 1", EXT),
    ("S-sign", f"{S}, test_ratint", "x", "1 - x**2", INT),
    ("S-deriv", f"{S}, test_ratint (derivative of x/4 - 4/(1 - x))",
     "(1 - x)**2 - 16", "4*(1 - x)**2", INT),
    ("S-5414", f"{S}, test_issue_5414", "1", "x**2 + 16", EXT),
    ("S-25896a", f"{S}, test_issue_25896 ((2x + 1)/(x^2 + x + 1) + 1/x)",
     "(2*x + 1)*x + (x**2 + x + 1)", "x*(x**2 + x + 1)", INT),
    ("S-25896b", f"{S}, test_issue_25896 ((4x + 7)/(x^2 + 4x + 6) + 2/x)",
     "(4*x + 7)*x + 2*(x**2 + 4*x + 6)", "x*(x**2 + 4*x + 6)", EXT),
    ("S-logpart1", f"{S}, test_ratint_logpart", "x", "x**2 - 9", INT),
    ("S-logpart2", f"{S}, test_ratint_logpart", "x**2", "x**3 - 5", INT),
    # Hand-written edge cases
    ("H-const-frac", H, "3/5", "1", INT),
    ("H-poly-frac", H, "x**2 - 2*x/3 + 1/7", "1", INT),
    ("H-unreduced", f"{H}: (x^2 - 1)/((x - 1)(x + 2)) = (x + 1)/(x + 2)",
     "x**2 - 1", "(x - 1)*(x + 2)", INT),
    ("H-pole5", f"{H}: a pole of order 5", "1", "x**5", INT),
    ("H-mixed-mult", f"{H}: poles of orders 3 and 2", "1", "(x - 1)**3*(x + 1)**2", INT),
    ("H-signs", f"{H}: residues of mixed sign", "x", "(x - 1)*(x + 1)*(x - 2)", INT),
    ("H-frac-res", f"{H}: fractional residue", "1", "2*x + 3", INT),
    ("H-mixed-res", f"{H}: one rational and two irrational residues", "1", "(x - 1)*(x**2 + 1)", EXT),
    ("H-cuberoot", f"{H}: residues involving 2^(1/3)", "1", "x**3 - 2", EXT),
    ("H-big1", f"{H}: large rational residues (primes near 10^6)",
     "1", "(x - 999983)*(x + 1000003)", INT),
    ("H-big2", f"{H}: large rational residues (primes near 10^9)",
     "1", "(x - 1000000007)*(x - 998244353)*(x + 999999937)", INT),
    ("H-rational-only", f"{H}: derivative of (x^3 + 2x - 5)/(3x^4 - x + 7)",
     "(3*x**2 + 2)*(3*x**4 - x + 7) - (x**3 + 2*x - 5)*(12*x**3 - 1)", "(3*x**4 - x + 7)**2", INT),
    ("H-deg29", f"{H}: the degree-29 certificate's integrand (ADR 0003 §6)",
     "(3*x**2 + 2)*(3*x**4 - x + 7) - (x**3 + 2*x - 5)*(12*x**3 - 1)", None, INT),
    ("H-repeated-quad", f"{H}: a repeated irreducible quadratic", "1", "(x**2 + 1)**3", EXT),
    ("H-scaled-log", f"{H}: (3/7) d/dx log(x^3 - 2x + 11/3)",
     "3*(3*x**2 - 2)", "7*(x**3 - 2*x + Rational(11, 3))", INT),
    ("H-family", f"{H}: a member of the Test/HermiteReduce family",
     "x**4 - 3*x + 7", "x**2*(x + 1)**2*(x**2 + x + 5)", None),
]


def deg29_den():
    """f = v' + 3/7 G1'/G1 - 2/5 G2'/G2 with the data of Test/Checker.lean."""
    vn = sympify("x**3 + 2*x - 5")
    vd = sympify("3*x**4 - x + 7")
    g1 = x**3 - 2 * x + Q(11, 3)
    g2 = x**4 + x**2 - Q(5, 2)
    f = (vn / vd).diff(x) + Q(3, 7) * g1.diff(x) / g1 - Q(2, 5) * g2.diff(x) / g2
    n, d = f.together().as_numer_denom()
    return n, d


def coeffs(expr):
    """Exact coefficients, lowest degree first, as strings "p" or "p/q"."""
    p = Poly(expr, x, domain="QQ")
    cs = list(reversed(p.all_coeffs())) if not p.is_zero else [Q(0)]
    return [str(c) for c in cs]


def main():
    out = []
    for ident, source, num, den, expected in ENTRIES:
        if ident == "H-deg29":
            n, d = deg29_den()
            num_e, den_e = n, d
        else:
            num_e = sympify(num, locals={"Rational": Q})
            den_e = sympify(den, locals={"Rational": Q})
        out.append({
            "id": ident,
            "source": source,
            "num": coeffs(num_e),
            "den": coeffs(den_e),
            "expected": expected,
        })
    assert len(out) == 50, len(out)
    assert len({e["id"] for e in out}) == 50
    path = Path(__file__).resolve().parent.parent / "corpus" / "rational.json"
    path.parent.mkdir(exist_ok=True)
    path.write_text(json.dumps(out, indent=1) + "\n")
    print(f"wrote {len(out)} integrands to {path}")


if __name__ == "__main__":
    main()
