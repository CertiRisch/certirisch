import Tool.Proved
import Risch.Display.CurvePoint
namespace Risch.Tool.Proved
open Risch.Printed Risch.Display Risch.Display.Curve Risch.Display.Atoms
/-- **The two checks together**: a real branch through `(x₀, y₀)`, every condition, and the formula `m` an antiderivative of `f` along it. -/
theorem byC_branch {m f : DExpr} {C : CurveC} {W : RElt} {wit : List RElt} {x₀ y₀ : ℚ}
    (h : byC ⟨m, []⟩ f C W wit = true) (hp : branchAt C x₀ y₀ m f = true) :
    ∃ p q : ℝ, p < x₀ ∧ x₀ < q ∧ ∃ yb : ℝ → ℝ, IsBranch C (Set.Ioo p q) yb ∧ yb x₀ = y₀ ∧
      (∀ t ∈ Set.Ioo p q, (∀ c ∈ defCondY m, Cond.HoldsY (penv []) yb t c) ∧
        ∀ c ∈ defCondY f, Cond.HoldsY (penv []) yb t c) ∧
      DForm.AntiderivAlongY (penv []) ⟨m, []⟩ f (Set.Ioo p q) yb :=
  let ⟨p, q, hp, hq, yb, hb, h0, hc⟩ := branchAt_sound hp
  ⟨p, q, hp, hq, yb, hb, h0, hc, byC_sound _ h hb hc⟩
end Risch.Tool.Proved
