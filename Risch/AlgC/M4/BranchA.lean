import Risch.AlgC.M4.TopDefs
import Risch.AlgC.M4.Hensel

/-!
# ADR 0062: A's branch over `K` (`branchA`, M4-D20): its specification and uniqueness

When `F(A) = 0` and `F_y(A) ≠ 0`, `branchA C xA yA` is the unique `Y ∈ K⟦s⟧` with `F(x_A + s, Y) = 0` and `Y(0) = y_A`
(Hensel in `K⟦s⟧`; the review of §2.17, G2). Consequently `taylorEntry C xA yA 0 0 0 = 1/F_y(A)`.
-/

open Polynomial Risch.GC

namespace Risch.AlgC.M4

variable {K : Type} [Field K]

/-- `a ↦ a(X(s), Y(s))` over `K`, as a ring homomorphism. -/
noncomputable def evalHomL (Xs Ys : PowerSeries K) : K[X][X] →+* PowerSeries K :=
  eval₂RingHom (eval₂RingHom PowerSeries.C Xs) Ys

theorem evalSerL_eq (a : K[X][X]) (Xs Ys : PowerSeries K) : evalSerL a Xs Ys = evalHomL Xs Ys a := by
  simp only [evalSerL, evalHomL, eval_map, coe_eval₂RingHom]

theorem evalAt_eq (a : K[X][X]) (x y : K) :
    evalAt a x y = eval₂RingHom (eval₂RingHom (RingHom.id K) x) y a := by
  simp only [evalAt, eval_map, coe_eval₂RingHom]; rfl

theorem constantCoeff_evalSerL (a : K[X][X]) (Xs Ys : PowerSeries K) :
    PowerSeries.constantCoeff (evalSerL a Xs Ys) =
      evalAt a (PowerSeries.constantCoeff Xs) (PowerSeries.constantCoeff Ys) := by
  rw [evalSerL_eq, evalAt_eq, ← RingHom.comp_apply]
  congr 1
  refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' ?_ ?_) ?_ <;>
    first | (ext; simp [evalHomL]) | simp [evalHomL]

theorem mem_span_X_iffL (f : PowerSeries K) :
    f ∈ Ideal.span {(PowerSeries.X : PowerSeries K)} ↔ PowerSeries.constantCoeff f = 0 := by
  rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]

theorem exists_branchA (F : K[X][X]) (xA yA : K) (hA : evalAt F xA yA = 0)
    (hfy : evalAt (derivative F) xA yA ≠ 0) :
    ∃ Y : PowerSeries K, evalSerL F (PowerSeries.C xA + PowerSeries.X) Y = 0 ∧ PowerSeries.constantCoeff Y = yA := by
  set G := F.map (eval₂RingHom PowerSeries.C (PowerSeries.C xA + PowerSeries.X)) with hG
  have hcc : PowerSeries.constantCoeff (PowerSeries.C xA + PowerSeries.X : PowerSeries K) = xA := by simp
  have h₁ : G.eval (PowerSeries.C yA) ∈ Ideal.span {(PowerSeries.X : PowerSeries K)} := by
    rw [mem_span_X_iffL]
    have := constantCoeff_evalSerL F (PowerSeries.C xA + PowerSeries.X) (PowerSeries.C yA)
    rw [hcc, PowerSeries.constantCoeff_C, hA] at this
    exact this
  have h₂ : IsUnit (G.derivative.eval (PowerSeries.C yA)) := by
    rw [hG, derivative_map, PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    have := constantCoeff_evalSerL (derivative F) (PowerSeries.C xA + PowerSeries.X) (PowerSeries.C yA)
    rw [hcc, PowerSeries.constantCoeff_C] at this
    rw [← this] at hfy
    exact hfy
  obtain ⟨Y, hY, hY'⟩ := exists_root_of_isAdicComplete _ G _ h₁ h₂
  refine ⟨Y, hY, ?_⟩
  rw [mem_span_X_iffL, map_sub, PowerSeries.constantCoeff_C, sub_eq_zero] at hY'
  exact hY'

/-- **`branchA`'s specification.** -/
theorem branchA_spec (C : Curve K) (xA yA : K) (hA : evalAt C.toPoly xA yA = 0)
    (hfy : evalAt (derivative C.toPoly) xA yA ≠ 0) :
    evalSerL C.toPoly (PowerSeries.C xA + PowerSeries.X) (branchA C xA yA) = 0 ∧
      PowerSeries.constantCoeff (branchA C xA yA) = yA := by
  classical
  have h := exists_branchA C.toPoly xA yA hA hfy
  unfold branchA
  rw [dite_eq_left h]
  exact h.choose_spec

/-- **`branchA`'s uniqueness.** -/
theorem branchA_unique (C : Curve K) (xA yA : K) (hA : evalAt C.toPoly xA yA = 0)
    (hfy : evalAt (derivative C.toPoly) xA yA ≠ 0) (Y : PowerSeries K)
    (hY : evalSerL C.toPoly (PowerSeries.C xA + PowerSeries.X) Y = 0) (hY0 : PowerSeries.constantCoeff Y = yA) :
    Y = branchA C xA yA := by
  obtain ⟨hB, hB0⟩ := branchA_spec C xA yA hA hfy
  set G := C.toPoly.map (eval₂RingHom PowerSeries.C (PowerSeries.C xA + PowerSeries.X)) with hG
  refine IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub (f := G) hY hB ?_ ?_
  · rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, hY0, hB0, sub_self]
    exact not_isUnit_zero
  · rw [hG, derivative_map, PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    have := constantCoeff_evalSerL (derivative C.toPoly) (PowerSeries.C xA + PowerSeries.X) Y
    rw [hY0] at this
    simp only [map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero] at this
    exact this ▸ hfy

/-- **`M_{1,1} = 1/F_y(A)`** (the constant term of `ω_1/ds = 1/F_y`). -/
theorem taylorEntry_zero (C : Curve K) (xA yA : K) (hA : evalAt C.toPoly xA yA = 0)
    (hfy : evalAt (derivative C.toPoly) xA yA ≠ 0) :
    taylorEntry C xA yA 0 0 0 = (evalAt (derivative C.toPoly) xA yA)⁻¹ := by
  have h0 := (branchA_spec C xA yA hA hfy).2
  have hcc := constantCoeff_evalSerL (derivative C.toPoly) (PowerSeries.C xA + PowerSeries.X) (branchA C xA yA)
  simp only [map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero, h0] at hcc
  rw [taylorEntry, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_inv, hcc]
  simp [evalSerL]

end Risch.AlgC.M4
