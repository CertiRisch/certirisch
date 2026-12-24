import Tool.Run

/-!
# ADR 0070 U3b: quartic root sums split over a real quadratic field

`∫ 1/(x⁴ + 1)` and its relatives are written out with `log` and `arctan` over `ℚ(√2)` (Ferrari's resolvent, then
each quadratic factor's complex roots `p ± iq`), passing U3c's numerical self-check before they are shown. Products
of quadratics with roots in one `ℚ(√−d)` (`x⁴ + 4`) are now certified through the factor-wise roots.

**Controls:** a split pair with its arctangent coefficient's sign flipped fails the self-check (so the shown display
is not accepted unchecked); quartics outside the reach (`x⁴ + 2`: the resolvent cubic has no positive rational root) stay a compact `Σ`; a
non-quartic input is refused.
-/

open Risch Risch.Tool Risch.Build Risch.Tool.QuarticSplit

namespace Risch.Tool.TestU3b

def r (s : String) : Outcome := run s

#guard (r "1/(x^4+1)").display = some
  "(sqrt(2)/8)*log(x^2 + sqrt(2)*x + 1) - (sqrt(2)/8)*log(x^2 - sqrt(2)*x + 1) + (sqrt(2)/4)*arctan(sqrt(2)*x + 1) + (sqrt(2)/4)*arctan(sqrt(2)*x - 1)"
#guard ((r "x^2/(x^4+1)").display.map (·.contains 'Σ')) == some false
#guard ((r "(x^3+1)/(x^4+1)").display.map (·.contains 'Σ')) == some false
-- out of reach: a compact Σ (honest fallback)
#guard ((r "1/(x^4+2)").display.map (·.contains 'Σ')) == some true
-- x⁴ + 4 = (x² + 2x + 2)(x² − 2x + 2): certified now
-- (rule 14, the final claim (the lead, 2026-12-24): the certificate's theorem among the readings; ADR 0078's
-- checker's first where it proves the shown formula)
#guard ((r "1/(x^4+4)").main.toList ++ (r "1/(x^4+4)").also).any (·.thm == "Risch.Analytic.A6r.integrateExpr_lineQ")

-- the split itself on 256α⁴ + 1 made monic (S = 4α, a stand-in coefficient; the run's own S is pinned above)
def F : List ℚ := [1/256, 0, 0, 0, 1]
#guard (split F [0, CompPoly.CPolynomial.C 4]).isSome
-- α⁴ + 1/2048 (from 1/(x⁴ + 2)): no positive rational root of the resolvent, so no split over a real ℚ(√d)
#guard (split [1/2048, 0, 0, 0, 1] [0, CompPoly.CPolynomial.C 8]).isNone
-- a non-monic or non-quartic input is refused
#guard (split [1, 0, 1] [0]).isNone

-- control: the display with one arctangent coefficient's sign flipped fails the self-check
open SelfCheck in
def ex (s : String) : Expr := match read s with | .ok l => l.expr | .error _ => .x
open SelfCheck in
def d (neg : Bool) : SelfCheck.Disp :=
  { terms := ex "(sqrt(2)/8)*log(x^2 + sqrt(2)*x + 1) - (sqrt(2)/8)*log(x^2 - sqrt(2)*x + 1)", absArgs := [],
    atans := [(false, some (ex "sqrt(2)/4"), ex "sqrt(2)*x + 1"), (neg, some (ex "sqrt(2)/4"), ex "sqrt(2)*x - 1")] }
#guard SelfCheck.check (ex "1/(x^4+1)") (d false) (fun _ => true)
#guard !SelfCheck.check (ex "1/(x^4+1)") (d true) (fun _ => true)

end Risch.Tool.TestU3b
