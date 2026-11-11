import Risch.Route.BridgeHypK
import Risch.Route.BridgeSq
import Risch.Route.ModelSq
import Risch.Route.NoFlip

/-!
# ADR 0017: N5, N5′ and N8, the routed run's soundness, its corollary, and no flip

Closed from the route lemmas of T1 (`base`, `hypB`), T2 (`g0k`), T3 (`sq`) and T3′ (`hypK`),
as scheduled (N8 after the last route; review N-2). The statements are ADR 0017's, verbatim.
-/

namespace Risch.Route

open Risch Risch.Run Risch.Build Risch.G0 Risch.G0K Risch.Hyp Risch.HypK Risch.Sqrt
open scoped Differential

universe u

variable {L : Type u} [Field L] [Differential L]
variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]

/-- **N5 (soundness).** Under ADR 0008's E2E hypotheses, the extended run's answer holds. -/
theorem routeExpr2_sound (pr : Producers) (pr2 : Producers2) (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) : (routeExpr2 pr pr2 e).Holds C S X := by
  generalize hr : routeExpr2 pr pr2 e = r
  cases r with
  | base r => exact routeExpr2_holds_base pr pr2 e hconst hC S X hX hgen hdef r hr
  | g0k p hp hk o r => exact routeExpr2_holds_g0k pr pr2 e hconst hC S X hX hgen hdef p hp hk o r hr
  | hypB p hp hk hn s r => exact routeExpr2_holds_hypB pr pr2 e hconst hC S X hX hgen hdef p hp hk hn s r hr
  | hypK p hp hk hn s o r => exact routeExpr2_holds_hypK pr pr2 e hconst hC S X hX hgen hdef p hp hk hn s o r hr
  | sq p hp s r => exact routeExpr2_holds_sq pr pr2 e hconst hC S X hX hgen hdef p hp s r hr

/-- **N5′ (a routed integral has an elementary integral).** The corollary of N5 on every
`integral`-kind answer, over `L` with constants `C`. -/
theorem routeExpr2_integral (pr : Producers) (pr2 : Producers2) (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (h : (routeExpr2 pr pr2 e).verdict = some true) :
    HasElementaryIntegralAnyConstants L (e.eval S X) := by
  generalize hr : routeExpr2 pr pr2 e = r at h
  cases r with
  | base r =>
    rw [routeExpr2_base_eq pr pr2 e r hr] at h
    exact (routeExpr_integral pr e hconst hC S X hX hgen hdef h).anyConstants
  | g0k p hp hk o r => exact routeExpr2_integral_g0k pr pr2 e hconst hC S X hX hgen hdef p hp hk o r hr h
  | hypB p hp hk hn s r => exact routeExpr2_integral_hypB pr pr2 e hconst hC S X hX hgen hdef p hp hk hn s r hr h
  | hypK p hp hk hn s o r => exact routeExpr2_integral_hypK pr pr2 e hconst hC S X hX hgen hdef p hp hk hn s o r hr h
  | sq p hp s r => exact routeExpr2_integral_sq pr pr2 e hconst hC S X hX hgen hdef p hp s r hr h

omit [IsAlgClosed C] in
/-- A `notElementary` verdict's meaning is the `L`-level claim (decision 7). -/
theorem verdict2_false_holds [IsAlgClosed C] {e : Expr} {S : ExpLog L} {X : L} (r : Routed2 e)
    (h : r.verdict = some false) (hH : r.Holds C S X) :
    ¬ HasElementaryIntegralAnyConstants L (e.eval S X) := by
  cases r with
  | base r => exact verdict_false_holds r h hH
  | g0k p hp hk o r => rcases r with _ | _ <;> simp [Routed2.verdict] at h
  | hypB p hp hk hn s r =>
    rcases r with (_ | _ | _) | _ | _ | _
    all_goals first | exact hH | (simp [Routed2.verdict] at h)
  | hypK p hp hk hn s o r => rcases r with _ | _ | _ <;> simp [Routed2.verdict] at h
  | sq p hp s r =>
    rcases r with _ | _ | _
    all_goals first | exact hH | (simp [Routed2.verdict] at h)

/-- **N8 (no flip).** Two extended runs (any producers) on the same `e`, where `e` has a model
of E2E's hypotheses, never answer `integral` and `notElementary`. -/
theorem routed2_no_flip {e : Expr}
    (hmod : ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra (AlgebraicClosure ℚ) L)
      (S : ExpLog L) (X : L), X′ = 1 ∧
      (∀ c : AlgebraicClosure ℚ, (algebraMap (AlgebraicClosure ℚ) L c)′ = 0) ∧
      (∀ y : L, y′ = 0 → y ∈ (algebraMap (AlgebraicClosure ℚ) L).range) ∧
      IntermediateField.adjoin (AlgebraicClosure ℚ)
        (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ ∧ e.Defined S X)
    (pr pr' : Producers) (pr2 pr2' : Producers2) :
    ¬ ((routeExpr2 pr pr2 e).verdict = some true ∧ (routeExpr2 pr' pr2' e).verdict = some false) := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨L', _, _, _, S, X, hX, hconst, hC, hgen, hdef⟩ := hmod
  have hI := routeExpr2_integral (C := AlgebraicClosure ℚ) pr pr2 e hconst hC S X hX hgen hdef h₁
  exact verdict2_false_holds (C := AlgebraicClosure ℚ) _ h₂
    (routeExpr2_sound pr' pr2' e hconst hC S X hX hgen hdef) hI

end Risch.Route
