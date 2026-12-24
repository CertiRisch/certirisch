import Tool.RealRoots

/-!
# Decimals followed by "…" are cut off, not rounded (the lead, 2026-12-23)

`RealRoots.approx` prints a root's first four decimals, cut off toward zero: the roots of x⁴ + 10x² − 96x − 70 are
−0.67893… and 4.14838…, printed −0.6789… and 4.1483… (rounding gave 4.1484…); those of x⁴ + 10x² − 96x − 71,
−0.68795… and 4.15205…, printed −0.6879… and 4.1520… (rounding gave −0.6880… and 4.1521…).
-/

open Risch Risch.Tool

def quartic (c : ℚ) : Poly ℚ :=
  CompPoly.CPolynomial.X ^ 4 + CompPoly.CPolynomial.C 10 * CompPoly.CPolynomial.X ^ 2 -
    CompPoly.CPolynomial.C 96 * CompPoly.CPolynomial.X + CompPoly.CPolynomial.C c

#guard (RealRoots.realRoots (quartic (-70))).map RealRoots.approx == ["-0.6789…", "4.1483…"]
#guard (RealRoots.realRoots (quartic (-71))).map RealRoots.approx == ["-0.6879…", "4.1520…"]
-- negative controls: the rounded texts are not printed
#guard !((RealRoots.realRoots (quartic (-70))).map RealRoots.approx).contains "4.1484…"
#guard !((RealRoots.realRoots (quartic (-71))).map RealRoots.approx).contains "-0.6880…"
#guard !((RealRoots.realRoots (quartic (-71))).map RealRoots.approx).contains "4.1521…"
-- direct cases: toward zero on both sides, and a value just under a digit boundary
#guard RealRoots.approx (414838 / 100000) == "4.1483…"
#guard RealRoots.approx (-(687971 / 1000000)) == "-0.6879…"
#guard RealRoots.approx (199999 / 100000) == "1.9999…"
