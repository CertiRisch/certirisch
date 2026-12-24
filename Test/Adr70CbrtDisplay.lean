import Tool.Run

/-!
# ADR 0070 §28.18: answers to `∛` inputs printed with `∛` (the lead, 2026-12-21)

`Tool/CbrtDisplay.lean` rewrites a printed answer to an input with `∛U` in `t = ∛U` (the real cube root): radicals
`(κ³U²)^(k/3)` become `κ^k·t^(2k)`, and each algebraic piece is reduced in `ℚ(x)[t]/(t³ − U)`. Failing that, the
principal twin's printed formula is read on the real branch. Either is shown only after DispCheck passes against the
input on both signs of `U`.

**Negative controls:** a principal `x^(1/3)` answer never prints as `∛`; a principal-form radical is not rewritten
outside the twin; a formula of the right shape but the wrong derivative is refused by the two-sided check.
-/

open Risch.Tool Risch.Build

namespace Risch.Tool.TestCbrtDisplay

def r (s : String) : Outcome := run s
def disp (s : String) : String := (r s).display.getD ""
def has (hay needle : String) : Bool := (hay.splitOn needle).length ≥ 2

-- the lead's target, and answers on both routes, each with no radical of `U²` left
#guard disp "∛x" == "(3/4)*x*cbrt(x)"
#guard disp "x*∛x" == "(3/7)*x^2*cbrt(x)"
#guard (let d := disp "∛(x+1)/x"; has d "log|cbrt(x + 1) - 1|" && !has d "^(1/3)")
#guard (let d := disp "x^2*∛(1-x^3)"; has d "cbrt(1 - x^3)" && !has d "^(1/3)")
-- the earlier print is kept as the proved form (`--details`, JSON's `checked_form`)
#guard (r "∛x").provedForm.isSome
-- proved but not printed before (its radicand-squared form failed the numeric check): printed now, from the
-- principal twin's formula read on the real branch and checked on both signs
#guard (let o := r "1/(x*∛(x^3+1))"; let d := o.display.getD ""
  o.verdict == "integral" && has d "cbrt(x^3 + 1)" && !has d "^(1/3)" &&
  -- the twin's formula is found separately (the principal twin), checked numerically against the input: only the
  -- existence is claimed proved, and no line says the proved form is under --details (the lead, 2026-12-21)
  o.displayFrom == "separate" && o.holds == Risch.Tool.Explain.existsProved &&
  o.notes == [Risch.Tool.Explain.separateChecked] && o.claimsOk)
-- control: an outcome shaped like Preview.3's first build of this answer (a display, no proved form, a note saying the
-- proved form is under --details) fails the display-claims rule
def twinBefore : Risch.Tool.Outcome :=
  { input := "1/(x*cbrt(x^3+1))", verdict := "integral", display := some "(1/6)·log|…|",
    notes := [Risch.Tool.Explain.provedCompact] }
#guard !twinBefore.claimsOk
-- and a printed answer with its proved form passes it
def printedWithForm : Risch.Tool.Outcome :=
  { input := "x", verdict := "integral", display := some "x²/2", answer := some "x^2/2", theoremForm := some "x^2/2",
    notes := [Risch.Tool.Explain.provedCompact] }
#guard printedWithForm.claimsOk

-- negative controls: principal inputs never print `∛`
#guard ["x^(1/3)", "(x+1)^(1/3)/x", "x^2*(1-x^3)^(1/3)"].all fun s =>
  let o := r s; o.verdict == "integral" && !has (o.display.getD "") "cbrt"
-- a principal radical `x^(1/3)` is not read as `∛x` outside the twin, even for a `∛` input
#guard (match (parseD "∛x").toOption with
  | some (src, _) => (CbrtDisplay.rewriteAnswer "(3/4)*(x^(1/3))^4" src "x").isNone &&
                     (CbrtDisplay.rewriteAnswer "(3/4)*(x^(1/3))^4" src "x" (principal := true)).isSome
  | none => false)
-- the right shape, the wrong derivative: `(3/4)·x·(x²)^(1/3)` rewrites to `(3/4)·x·∛x²`, which the check refuses
#guard (match (parseD "∛x").toOption with
  | some (src, _) => (CbrtDisplay.rewriteAnswer "(3/4)*x*(x^2)^(1/3)" src "x").isNone &&
                     (CbrtDisplay.rewriteAnswer "(3/4)*((x^2)^(1/3))^2" src "x").isSome
  | none => false)

-- the field arithmetic: `t·t⁻¹ = 1` and `t³ = U` (U = x + 1)
#guard (let U : RadDisplay.Q0 := RadDisplay.ofPQ (CompPoly.CPolynomial.X + 1)
  let t := CbrtDisplay.K.t
  let a : CbrtDisplay.K := ⟨1, 2, 3⟩
  (match CbrtDisplay.K.inv U a with
   | some b => let p := CbrtDisplay.K.mul U a b; decide (p.p0 = 1 ∧ p.p1 = 0 ∧ p.p2 = 0)
   | none => false) &&
  (let c := CbrtDisplay.K.pow U t 3; decide (c.p0 = U ∧ c.p1 = 0 ∧ c.p2 = 0)))

end Risch.Tool.TestCbrtDisplay
