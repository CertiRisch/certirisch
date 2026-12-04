import Risch.AlgC.M3.DS1Inf3

/-!
# ADR 0060 stage S4: D-S1 at infinity, identity (2) (`ds1inf_plan.md`)

At an affine point `(ξ, η)` with `ξ ≠ 0`, `η ≠ 0`: the `e` points `(ξ, ζⁱη)` over the auxiliary point
`(ξ⁻¹, ηᵉξ^{−β})` carry, in sum, the auxiliary curve's order of `c` there. The local variables are
related by the substitution `T − ξ⁻¹ = (ξ + t)⁻¹ − ξ⁻¹`, of order exactly `1` (Mathlib's
`PowerSeries.subst`, inverted by `substInvOfIsUnit`).
-/

namespace Risch.AlgC.M3

open Polynomial

section Subst

variable {L : Type} [Field L]

/-- **A substitution of order exactly `1` preserves orders.** -/
lemma order_subst_eq (φ : PowerSeries L) (h0 : PowerSeries.constantCoeff φ = 0)
    (h1 : IsUnit (PowerSeries.coeff 1 φ)) (f : PowerSeries L) :
    PowerSeries.order (PowerSeries.subst φ f : PowerSeries L) = f.order := by
  apply le_antisymm
  · set ψ := φ.substInvOfIsUnit h1
    have hψ0 : PowerSeries.constantCoeff ψ = 0 := PowerSeries.constantCoeff_substInvOfIsUnit φ h1
    have hback : PowerSeries.subst ψ (PowerSeries.subst φ f : PowerSeries L) = f := by
      rw [PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero' h0)
        (PowerSeries.HasSubst.of_constantCoeff_zero' hψ0), PowerSeries.subst_substInvOfIsUnit_right φ h0 h1,
        PowerSeries.X_subst]
    calc PowerSeries.order (PowerSeries.subst φ f : PowerSeries L)
        ≤ PowerSeries.order (PowerSeries.subst ψ (PowerSeries.subst φ f : PowerSeries L) : PowerSeries L) :=
          PowerSeries.le_order_subst_left' (f := ψ) (φ := (PowerSeries.subst φ f : PowerSeries L)) hψ0
      _ = f.order := by rw [hback]
  · exact PowerSeries.le_order_subst_left' (f := φ) (φ := f) h0

lemma shiftK_eq_eval₂ (P : L[X]) (c : L) :
    Risch.G5.shiftK P c = P.eval₂ PowerSeries.C (PowerSeries.X + PowerSeries.C c) := by
  rw [Risch.G5.shiftK, Polynomial.comp, ← Polynomial.coe_eval₂RingHom,
    show ((Polynomial.eval₂RingHom Polynomial.C (X + Polynomial.C c) P : L[X]) : PowerSeries L) =
      Polynomial.coeToPowerSeries.ringHom (Polynomial.eval₂RingHom Polynomial.C (X + Polynomial.C c) P) from rfl,
    Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂]
  congr 1
  · ext a; simp
  · simp

lemma subst_shiftK (φ : PowerSeries L) (h0 : PowerSeries.constantCoeff φ = 0) (P : L[X]) (c : L) :
    (PowerSeries.subst φ (Risch.G5.shiftK P c) : PowerSeries L) = P.eval₂ PowerSeries.C (φ + PowerSeries.C c) := by
  rw [shiftK_eq_eval₂, ← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' h0)]
  show (PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' h0)).toRingHom _ = _
  rw [Polynomial.hom_eval₂]
  congr 1
  · refine RingHom.ext fun a => ?_
    exact (PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' h0)).commutes a
  · rw [map_add]
    show (PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' h0)) PowerSeries.X +
      (PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' h0)) (PowerSeries.C c) = _
    have hc : (PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' h0)) (PowerSeries.C c) =
        PowerSeries.C c := (PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' h0)).commutes c
    rw [hc, PowerSeries.coe_substAlgHom, PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero' h0)]

end Subst

end Risch.AlgC.M3
