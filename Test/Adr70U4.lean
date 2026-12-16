import Tool.Run

/-!
# ADR 0070 U4: trigonometric input

`sin`, `cos`, `tan`, `cot`, `sec`, `csc` of `q·x` go through the library's trig route (`routeTrig3`, no producers).
An answer on a rational `e_t` whose real form holds on all of `ℝ` is printed as `H(tan(qx/2)) + P·⌊(qx + π)/(2π)⌋`
and cites `trig_floor`; `c·arctan(tan(qx/2)) + c·π·⌊…⌋` is written `c·qx/2`, and a rational part over a power of
`1 + t²` is written back in `sin`/`cos` of multiples of `qx` (checked numerically).

**Controls:** a wrong back-substitution fails its numerical check; a denominator that is not a power of `1 + t²` is
not rewritten; inputs outside the route's scope are refused with the scope sentence; an integrand with real
singularities is refused (its answer exists but this version prints only whole-line answers).
-/

open Risch Risch.Tool Risch.Build

namespace Risch.Tool.TestU4

def r (s : String) : Outcome := run s

-- the lead's U4 target: the A6d-1b form with P = 2π/√3
#guard (r "1/(2+cos(x))").display ==
  some "(2/sqrt(3))*arctan(tan(x/2)/sqrt(3)) + (2π/sqrt(3))·⌊(x + π)/(2π)⌋"
#guard (r "1/(2+cos(x))").main.map (·.thm) == some "Risch.Analytic.A6r.trig_floor"
#guard (r "1/(2+cos(x))").verdict == "integral"
-- textbook forms
#guard (r "sin(x)^2").display == some "x/2 − (1/4)·sin(2x)"
#guard (r "sin(x)*cos(x)").display == some "−(1/4)·cos(2x)"
#guard (r "cos(x)").display == some "sin(x)"
#guard (r "cos(x)^4").display == some "3x/8 + (1/4)·sin(2x) + (1/32)·sin(4x)"
#guard (r "1/(5+3*sin(2*x))").display ==
  some "(1/4)*arctan((5*tan(x) + 3)/4) + (π/4)·⌊(2x + π)/(2π)⌋"
-- refusals: outside the scope; real singularities (the answer exists, not printed in this version)
#guard (r "x*sin(x)").verdict == "notAnswered" && (r "x*sin(x)").kind == "unsupported"
#guard ((r "tan(x)").plainReason.map (·.contains "whole real line")) == some true
#guard (r "tan(x)").verdict == "notAnswered"
-- honest control: a non-trig input is unchanged by the trig path
#guard (r "1/(x^2+1)").display == some "arctan(x)"

-- the back-substitution: N/D at t = tan y against the trig polynomial
open TrigBack in
def one : Poly ℚ := CompPoly.CPolynomial.C 1 + CompPoly.CPolynomial.X ^ 2
-- 2t/(1+t²) = sin 2y
#guard match TrigBack.back (CompPoly.CPolynomial.C 2 * CompPoly.CPolynomial.X) one with
  | some f => f.const == 0 && f.terms == [(1, 0, 1)]
  | none => false
-- control: a denominator t² + 3 is not rewritten
#guard (TrigBack.back 1 (CompPoly.CPolynomial.C 3 + CompPoly.CPolynomial.X ^ 2)).isNone
-- control: the check rejects a wrong rewrite (sign flipped)
#guard TrigBack.check (.mul (.mul (.rat 2) .x) (.inv (.add (.rat 1) (.zpow .x 2)))) ⟨0, [(1, 0, 1)]⟩
#guard !TrigBack.check (.mul (.mul (.rat 2) .x) (.inv (.add (.rat 1) (.zpow .x 2)))) ⟨0, [(1, 0, -1)]⟩

end Risch.Tool.TestU4
