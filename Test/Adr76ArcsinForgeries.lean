import Risch.Analytic.QI.ArcAffine

/-! # ADR 0076 §16: the adversarial review's inputs, as permanent tests -/

set_option autoImplicit false

namespace Risch.Analytic.ArcG0
open Risch Risch.Printed Risch.Display Risch.Analytic.QI Risch.M2I
def x : DExpr := .x
def r (q : ℚ) : DExpr := .rat q
def d1 : DExpr := .inv (.add (r 1) (.zpow x 2))
def as : DExpr := .arcsin x
def om : DExpr := .add (r 1) (.neg (.mul x x))
def Pas : DExpr := .add (.mul x as) (.rpow om (1/2))

/-! ## The review's forgeries (2026-12-23, `notes/reviews/2026-12-adr76-arcsin-review.md`): `checkQ` accepts, `checkArc` refuses -/
/-- (`checkQ` accepts in some order, `checkArc` accepts in some order), anchor 0, `u = x`. -/
def two (e P : DExpr) : Bool × Bool :=
  let (u, w) := (uAff 1 0, wAff 1 0 false)
  let qs := [true, false].filterMap fun b => match lowerQ ιI (diffQ ⟨fwd u w P, []⟩ (gOf u w e) b) with
    | some k => match buildK k with | .rep rc => some (⟨b, rc, 0⟩ : CheckQW) | _ => none
    | none => none
  (qs.any fun q => checkQ ⟨fwd u w P, []⟩ (gOf u w e) q, qs.any fun q => checkArc 1 0 false e P q)
def y1 : DExpr := .rpow om (1/2)
-- F1: `Plain` refuses each (`log|x|` with a wrong derivative, `floor`, a parameter read as 0)
#guard two (.inv (.mul x y1)) (.log (.abs x)) == (true, false)
#guard two (r 0) (.floor x) == (true, false)
#guard two (.arcsin (.add x (.param 0))) Pas == (true, false)
-- F2: arctan(2x√(1 − x²)/(1 − 2x²)) = 2·arcsin x only for |x| < 1/√2: `segAll` refuses
#guard two (.arctan (.mul (.mul (.mul (r 2) x) y1) (.inv (.add (r 1) (.neg (.mul (r 2) (.mul x x)))))))
  (.mul (r 2) (.add (.mul x as) y1)) == (true, false)
-- A1: arctan(1/x) jumps at 0, where the integrand is fine. Accepted: the claim is for intervals where P is defined
#guard two (.add as (.neg d1)) (.add Pas (.arctan (.inv x))) == (true, true)
-- A2: log(x − 2) is defined nowhere on (−1, 1). Accepted, and claims nothing: the tool refuses to print it
#guard two (.add as (.inv (.add x (r (-2))))) (.add Pas (.log (.add x (r (-2))))) == (true, true)
example : {t : ℝ | |((1 : ℚ) : ℝ) * t + ((0 : ℚ) : ℝ)| < 1 ∧ True ∧ (DExpr.log (.add x (r (-2)))).DefinedAt e0 t} = ∅ := by
  ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, DExpr.DefinedAt, DExpr.val, x, r]
  intro h _ h2; have := (abs_lt.1 h).2; push_cast at *; linarith [h2.2]
-- V2: arcsin and arccos together have no anchor
#guard [false, true].all fun k => [0, 1].all fun c => !AdmQAt c (gOf (uAff 1 0) (wAff 1 0 k) (.add as (.arccos x)))
-- M3: notElementary end to end; the check refuses sin(1/x) and a parameter
#guard checkArcNE 1 0 false (.mul as (.inv x)) 0 && !checkArcNE 1 0 false (.mul as (.sin (.inv x))) 0 &&
  !checkArcNE 1 0 false (.mul as (.param 0)) 0
#guard match runQ PE ιI (fun _ => ⟨[], []⟩) (gOf (uAff 1 0) (wAff 1 0 false) (.mul as (.inv x))) with
  | .ran _ _ _ _ .notElementary => true | _ => false
end Risch.Analytic.ArcG0
