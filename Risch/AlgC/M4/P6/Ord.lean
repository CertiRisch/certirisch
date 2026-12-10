import Risch.AlgC.M4.P6.Branch

/-!
# ADR 0062 P6 (§2.27, signed off 2026-12-10): orders at affine points of a plane curve, over any field

- `parP F ξ η`: the parametrization at `(ξ, η)`: `(ξ + s, Y(s))` if `F_y ≠ 0`, else `(X(s), η + s)` (D-S1 on P).
- `ordAff F a ξ η`: the order of `a(X(s), Y(s))` (P6-D5, affine part).
- `order_shift`: `ord_s f(η + s) = mult_η f`.
- **`ordAff_xsub`**: at a point of `F = 0` where a partial derivative is nonzero,
  `ord (x − ξ) = mult_η F(ξ, ·)`. At an x-branch point this is the binomial step `F(ξ + δ, η + s) = F(ξ, η + s) + δ·u`
  with `u` a unit (`F_x ≠ 0`).
-/

namespace Risch.AlgC.M4.P6

open Polynomial Risch.GC

section Order

variable {E : Type*} [Field E]

local notation "cc" => (PowerSeries.constantCoeff (R := E))

/-- The series `f(η + s)`. -/
noncomputable def shiftS (f : E[X]) (η : E) : PowerSeries E := aeval (PowerSeries.C η + PowerSeries.X) f

lemma cc_shiftS (f : E[X]) (η : E) : cc (shiftS f η) = f.eval η := by
  rw [shiftS, aeval_def, Polynomial.eval, Polynomial.hom_eval₂]
  simp

/-- `ord_s f(η + s) = mult_η f` for `f ≠ 0`. -/
theorem order_shift (f : E[X]) (η : E) (hf : f ≠ 0) : (shiftS f η).order = f.rootMultiplicity η := by
  obtain ⟨q, hq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf η
  have hq0 : q.eval η ≠ 0 := fun h => hnd (dvd_iff_isRoot.2 h)
  have hu : IsUnit (shiftS q η) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, cc_shiftS]; exact isUnit_iff_ne_zero.2 hq0
  conv_lhs => rw [shiftS, hq, map_mul, map_pow, map_sub, aeval_X, aeval_C]
  rw [PowerSeries.order_mul, PowerSeries.order_pow, ← shiftS, PowerSeries.order_zero_of_isUnit hu, add_zero]
  have : PowerSeries.C η + PowerSeries.X - algebraMap E (PowerSeries E) η = PowerSeries.X := by
    rw [show algebraMap E (PowerSeries E) η = PowerSeries.C η from rfl, add_sub_cancel_left]
  rw [this, PowerSeries.order_X, nsmul_eq_mul, mul_one]

end Order

section Par

variable {E : Type*} [Field E]

local notation "cc" => (PowerSeries.constantCoeff (R := E))

/-- **P6-D5 (D-S1 on P).** The parametrization at `(ξ, η)`. -/
noncomputable def parP (F : E[X][X]) (ξ η : E) : PowerSeries E × PowerSeries E :=
  open Classical in
  if evalAt (derivative F) ξ η ≠ 0 then (PowerSeries.C ξ + PowerSeries.X, brY F ξ η)
  else (brX F ξ η, PowerSeries.C η + PowerSeries.X)

/-- **P6-D5 (affine).** The order of `a` at `(ξ, η)`. -/
noncomputable def ordAff (F a : E[X][X]) (ξ η : E) : ℕ∞ :=
  (evalSerL a (parP F ξ η).1 (parP F ξ η).2).order

lemma shiftX_eval (F : E[X][X]) (ξ : E) (Z : PowerSeries E) :
    (shiftX F ξ).eval Z = evalSerL F (PowerSeries.C ξ + PowerSeries.X) Z := rfl

lemma shiftY_eval (F : E[X][X]) (η : E) (Z : PowerSeries E) :
    (shiftY F η).eval Z = evalSerL F Z (PowerSeries.C η + PowerSeries.X) := by
  rw [shiftY, evalSerL, Polynomial.eval_map, Polynomial.eval_map, ← Polynomial.coe_evalRingHom,
    Polynomial.hom_eval₂, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]

lemma evalSerL_C (q : E[X]) (Xs Ys : PowerSeries E) : evalSerL (Polynomial.C q) Xs Ys = q.eval₂ PowerSeries.C Xs := by
  simp [evalSerL]

/-- `F(ξ, η + s)` is `f(η + s)`, `f = F(ξ, ·)`. -/
lemma evalSerL_C_shift (F : E[X][X]) (ξ η : E) :
    evalSerL F (PowerSeries.C ξ) (PowerSeries.C η + PowerSeries.X) = shiftS (F.map (evalRingHom ξ)) η := by
  rw [evalSerL, shiftS, aeval_def, Polynomial.eval₂_map, Polynomial.eval_map]
  congr 1
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp
  · simp

/-- A product with a unit has the order of the other factor. -/
lemma order_mul_unit (δ u : PowerSeries E) (hu : cc u ≠ 0) : (δ * u).order = δ.order := by
  rw [PowerSeries.order_mul, PowerSeries.order_zero_of_isUnit
    (PowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 hu)), add_zero]

/-- `f(η + s) = f(η) + f′(η)·s + k·s²`, as `shiftS`. -/
lemma shiftS_binom (f : E[X]) (η : E) :
    ∃ k : PowerSeries E, shiftS f η = PowerSeries.C (f.eval η) + PowerSeries.C ((derivative f).eval η) *
      PowerSeries.X + k * PowerSeries.X ^ 2 := by
  obtain ⟨k, hk⟩ := (f.map (PowerSeries.C (R := E))).binomExpansion (PowerSeries.C η) PowerSeries.X
  refine ⟨k, ?_⟩
  have h1 : shiftS f η = (f.map PowerSeries.C).eval (PowerSeries.C η + PowerSeries.X) := by
    rw [shiftS, aeval_def, Polynomial.eval_map]; rfl
  rw [h1, hk, Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval_map, Polynomial.eval₂_at_apply,
    Polynomial.eval₂_at_apply]

/-- **D-S1 on P, the fibre's multiplicity.** At a point of `F = 0` where a partial derivative is nonzero,
`ord (x − ξ) = mult_η F(ξ, ·)`. -/
theorem ordAff_xsub (F : E[X][X]) (ξ η : E) (h0 : evalAt F ξ η = 0)
    (hsm : evalAt (dXL F) ξ η ≠ 0 ∨ evalAt (derivative F) ξ η ≠ 0) (hf : F.map (evalRingHom ξ) ≠ 0) :
    ordAff F (Polynomial.C (X - Polynomial.C ξ)) ξ η = (F.map (evalRingHom ξ)).rootMultiplicity η := by
  set f := F.map (evalRingHom ξ) with hfdef
  have hfη : f.eval η = 0 := h0
  have hf' : (derivative f).eval η = evalAt (derivative F) ξ η := by
    rw [hfdef, Polynomial.derivative_map]; rfl
  rw [← order_shift f η hf, ordAff, parP]
  by_cases hy : evalAt (derivative F) ξ η ≠ 0
  · rw [if_pos hy]
    simp only [evalSerL_C, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, add_sub_cancel_left]
    obtain ⟨k, hk⟩ := shiftS_binom f η
    rw [hk, hfη, map_zero, zero_add, hf']
    have : PowerSeries.C (evalAt (derivative F) ξ η) * PowerSeries.X + k * PowerSeries.X ^ 2 =
        PowerSeries.X * (PowerSeries.C (evalAt (derivative F) ξ η) + k * PowerSeries.X) := by ring
    rw [this, order_mul_unit _ _ (by simpa using hy)]
  · rw [if_neg hy]
    have hx : evalAt (dXL F) ξ η ≠ 0 := hsm.resolve_right hy
    obtain ⟨hroot, hcc⟩ := brX_spec F ξ η h0 hx
    simp only [evalSerL_C, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
    set δ := brX F ξ η - PowerSeries.C ξ with hδ
    set G := shiftY F η
    obtain ⟨k, hk⟩ := G.binomExpansion (PowerSeries.C ξ) δ
    rw [hδ, add_sub_cancel, hroot.eq_zero, shiftY_eval, evalSerL_C_shift] at hk
    have hccδ : cc δ = 0 := by rw [hδ, map_sub, hcc, PowerSeries.constantCoeff_C, sub_self]
    have hu : cc (-(G.derivative.eval (PowerSeries.C ξ) + k * δ)) ≠ 0 := by
      rw [map_neg, map_add, map_mul, hccδ, mul_zero, add_zero, cc_eval, ← Polynomial.derivative_map,
        PowerSeries.constantCoeff_C, shiftY_cc, derivative_eval_C, eval_eval_C, neg_ne_zero]
      exact hx
    rw [← hfdef] at hk
    have hS : shiftS f η = δ * -(G.derivative.eval (PowerSeries.C ξ) + k * δ) := by
      linear_combination -hk
    rw [hS, order_mul_unit _ _ hu]

end Par

end Risch.AlgC.M4.P6
