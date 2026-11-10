import Risch.Route.Run

/-!
# ADR 0014, R2: the statements K2–K8 (stated; proofs in progress)
-/

universe u

namespace Risch.Route

open Risch Risch.Build Risch.G0 Risch.G0.Sub Risch.Hyp
open scoped Differential

section Statements

variable {L : Type u} [Field L] [Differential L]

variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]









end Statements



/-- **K8 (v2: no flip; included, on the routes K7 and K7-sub cover).** If a checked G0
certificate (K7's condition) or a checked G0.Sub certificate (K7-sub's) exists for `e`'s routed
input, no two producers' routed answers for `e` are `integral` and `notElementary`. -/
theorem routed_no_flip {e : Expr}
    (hmod : (∃ (p : XYProblem) (s : G0Stored) (c : ParamCert), toXY e = some p ∧
        p.kind = .g0 ∧ checkParam (p.toG0 s) c = true ∧ checkSrc (p.toG0 s) c = true ∧
        IsRegularTower s.T) ∨
      (∃ (p : XYProblem) (k : SubKind) (s : G0Stored) (c : ParamCert), toXY e = some p ∧
        p.kind = .sub k ∧ checkParamS (p.toSub k s) c = true ∧
        checkSrcS (p.toSub k s) c = true ∧ IsRegularTower s.T))
    (pr₁ pr₂ : Producers)
    (h₁ : (routeExpr pr₁ e).verdict = some true) (h₂ : (routeExpr pr₂ e).verdict = some false) :
    False := by
  sorry

end Risch.Route
