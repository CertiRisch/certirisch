import Tool.Run
import Risch.C7a.Reads

/-!
# ADR 0065 C7a, milestone B: the tool's front end for the class runs

- **Readings:** each names a theorem of the library (checked: `example := @name`).
- **Form 3** (a radical the routes do not answer):
  - a printed integral over a linear `μ`, and one over a quadratic `μ` (real form, half-angle arctangent), each
    shown only after `DispCheck` and the round trip;
  - a notElementary answer;
  - the reducible control `(x²)^(1/2)`, whose factorization is checked by multiplying it back.
- **Forms 1–2:**
  - `r where F = 0`: notElementary on `y² = x³ − x`;
  - `RootOf`: proved, not printed;
  - the reducible control `y³ + y² − x³ − x²` with its checked factor `y − x`;
  - rule 9d: an unreduced integrand answers as the reduced one.
- **Checklist item 11 (conservativity):** inputs answered today through a producer keep their verdict and route
  (stage 2a's notElementary, `hypK`'s integral), and an input `integrateExpr` answers never reaches C7a.
- **Negative controls:** not a typed curve (no `where`, no `RootOf`), a curve linear in `y`, and a refusal printing no
  factorization when no factor is checked.
-/

open Risch Risch.Tool

namespace Risch.Tool.TestC7aTool

-- the readings name library theorems
example := @Risch.C7a.runC7a_reads
example := @Risch.C7a.runC7a_germ
example := @Risch.C7a.toXY_g0_root
example := @Risch.C7a.monic_reads
example := @Risch.C7a.rOfXY_value
#guard [C7a.rC7aReads.thm, C7a.rC7aGerm.thm, C7a.rC7aRoot.thm, C7a.rC7aMonic.thm, C7a.rC7aValue.thm] ==
  ["Risch.C7a.runC7a_reads", "Risch.C7a.runC7a_germ", "Risch.C7a.toXY_g0_root", "Risch.C7a.monic_reads",
   "Risch.C7a.rOfXY_value"]

/-! ## Form 3 -/

-- a printed integral (linear μ): ∫ x²/(x³+1)^(2/3) = (x³+1)^(1/3)
#guard (let o := run "x^2/(x^3+1)^(2/3)"
  o.verdict == "integral" && o.route == "runC7a" && o.display == some "(x^3 + 1)^(1/3)" &&
  o.main.map (·.thm) == some C7a.rC7aGerm.thm)
-- a printed integral over a quadratic μ (z² + z + 1): real logs and a half-angle arctangent, checked before shown
#guard (let o := run "1/(x*(x^3+1)^(1/3))"
  o.verdict == "integral" && o.route == "runC7a" && (o.display.map (·.contains "arctan")) == some true)
-- notElementary, with §29.5's sentence naming the principal root
#guard (let o := run "1/(x^2+1)^(1/3)"
  o.verdict == "notElementary" && o.route == "runC7a" &&
  o.notes.head? == some (C7a.neSentence "y³ = x² + 1" "(x² + 1)^(1/3)"))
-- the reducible control: the factorization (y = ±x) is printed only after it is multiplied back
#guard (let o := run "(x^2)^(1/2)"
  o.verdict == "notAnswered" &&
  o.plainReason == some "Not answered: y² = x² factors (y = ±x), so it is not a single curve; simplify the radical first.")

/-! ## Forms 1–2 -/

#guard (let o := run "y/x where y^2 = x^3 - x"
  o.verdict == "notElementary" && o.route == "runC7a" &&
  o.notes.head? == some (C7a.neSentenceF "y² = x³ − x"))
#guard (let o := run "x*RootOf(y^3 - x - 1)"
  o.kind == "unsupported" && o.route == "runC7a" && o.plainReason == some C7a.notPrinted)
#guard (let o := run "y/x where y^3 + y^2 - x^3 - x^2 = 0"
  o.kind == "refused" && (o.plainReason.map (·.contains "= (y − x)·(y² + (x + 1)·y + x² + x)")) == some true)
-- rule 9d: an unreduced integrand (y³ = y·(x³ − x) on the curve) answers as the reduced one
#guard (run "y^3/x where y^2 = x^3 - x").verdict == (run "(x^2 - 1)*y where y^2 = x^3 - x").verdict
#guard (run "y^3/x where y^2 = x^3 - x").verdict == "notElementary"

/-! ## Conservativity (checklist item 11) -/

-- answered today through producers: verdict and route unchanged
#guard (let o := run "1/sqrt(x^3+1)"
  o.verdict == "notElementary" && o.route != "runC7a" && o.main.map (·.thm) == some rRouteNE.thm)
#guard (let o := run "x*sqrt(2*x^4+3)"
  o.verdict == "integral" && o.route == "routeExpr6")
-- an input integrateExpr answers never reaches C7a
#guard (let o := run "x^2 + 1/x"
  o.verdict == "integral" && o.route == "integrateExpr")

/-! ## Negative controls -/

-- not a typed curve: the usual run reads it
#guard (C7a.typedOutcome? "x^2 + 1").isNone
-- a curve linear in y is not taken by the class runs (monicModel needs degree ≥ 2)
#guard ((run "y where y - x = 0").plainReason.map (·.contains "degree 2 or more")) == some true
-- an irreducible curve's refusal prints no factorization (none is checked)
#guard (C7a.linFactor? [CompPoly.CPolynomial.C (-1) * CompPoly.CPolynomial.X ^ 3 - 1, 0, 1]).isNone

end Risch.Tool.TestC7aTool
