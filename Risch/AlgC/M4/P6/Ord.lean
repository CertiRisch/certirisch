import Risch.AlgC.M4.P6.Branch
import Risch.G5.Base.RiemMap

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

section Map

variable {E E' : Type*} [Field E] [Field E'] (φ : E →+* E')

lemma evalAt_mapP (a : E[X][X]) (x y : E) :
    evalAt (a.map (mapRingHom φ)) (φ x) (φ y) = φ (evalAt a x y) := by
  simp only [evalAt, Polynomial.map_map, Polynomial.eval_map]
  rw [Polynomial.hom_eval₂]
  congr 1
  exact Polynomial.ringHom_ext (fun r => by simp) (by simp)

lemma derivative_mapP (a : E[X][X]) : derivative (a.map (mapRingHom φ)) = (derivative a).map (mapRingHom φ) :=
  Polynomial.derivative_map a _

lemma dXL_mapP (a : E[X][X]) : dXL (a.map (mapRingHom φ)) = (dXL a).map (mapRingHom φ) := by
  rw [dXL, dXL, Polynomial.map_sum, Polynomial.support_map_of_injective _ (Polynomial.map_injective _ φ.injective)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_map, Polynomial.map_monomial, coe_mapRingHom, Polynomial.derivative_map]

lemma evalSerL_mapP (a : E[X][X]) (Xs Ys : PowerSeries E) :
    evalSerL (a.map (mapRingHom φ)) (PowerSeries.map φ Xs) (PowerSeries.map φ Ys) =
      PowerSeries.map φ (evalSerL a Xs Ys) := by
  simp only [evalSerL, Polynomial.map_map, Polynomial.eval_map]
  rw [Polynomial.hom_eval₂]
  congr 1
  refine Polynomial.ringHom_ext (fun r => ?_) ?_
  · simp only [RingHom.coe_comp, Function.comp_apply, coe_mapRingHom, coe_eval₂RingHom, Polynomial.eval₂_map]
    rw [Polynomial.hom_eval₂]
    congr 1
    ext c : 1
    simp
  · simp

lemma shiftX_mapP (F : E[X][X]) (ξ : E) (Z : PowerSeries E) :
    (shiftX (F.map (mapRingHom φ)) (φ ξ)).eval (PowerSeries.map φ Z) = PowerSeries.map φ ((shiftX F ξ).eval Z) := by
  rw [shiftX_eval, shiftX_eval, ← evalSerL_mapP, map_add, PowerSeries.map_C, PowerSeries.map_X]

lemma shiftY_mapP (F : E[X][X]) (η : E) (Z : PowerSeries E) :
    (shiftY (F.map (mapRingHom φ)) (φ η)).eval (PowerSeries.map φ Z) = PowerSeries.map φ ((shiftY F η).eval Z) := by
  rw [shiftY_eval, shiftY_eval, ← evalSerL_mapP, map_add, PowerSeries.map_C, PowerSeries.map_X]

theorem brY_mapP (F : E[X][X]) (ξ η : E) (h0 : evalAt F ξ η = 0) (hy : evalAt (derivative F) ξ η ≠ 0) :
    brY (F.map (mapRingHom φ)) (φ ξ) (φ η) = PowerSeries.map φ (brY F ξ η) := by
  obtain ⟨hr, hc⟩ := brY_spec F ξ η h0 hy
  refine brY_unique _ _ _ ?_ _ ?_ ?_
  · rw [derivative_mapP, evalAt_mapP]; exact (map_ne_zero φ).2 hy
  · rw [Polynomial.IsRoot, shiftX_mapP, hr.eq_zero, map_zero]
  · rw [Risch.G5.constantCoeff_map_field, hc]

theorem brX_mapP (F : E[X][X]) (ξ η : E) (h0 : evalAt F ξ η = 0) (hx : evalAt (dXL F) ξ η ≠ 0) :
    brX (F.map (mapRingHom φ)) (φ ξ) (φ η) = PowerSeries.map φ (brX F ξ η) := by
  obtain ⟨hr, hc⟩ := brX_spec F ξ η h0 hx
  refine brX_unique _ _ _ ?_ _ ?_ ?_
  · rw [dXL_mapP, evalAt_mapP]; exact (map_ne_zero φ).2 hx
  · rw [Polynomial.IsRoot, shiftY_mapP, hr.eq_zero, map_zero]
  · rw [Risch.G5.constantCoeff_map_field, hc]

/-- **`ordAff` is invariant under field homomorphisms** (at a smooth point of the curve). -/
theorem ordAff_mapP (F a : E[X][X]) (ξ η : E) (h0 : evalAt F ξ η = 0)
    (hsm : evalAt (dXL F) ξ η ≠ 0 ∨ evalAt (derivative F) ξ η ≠ 0) :
    ordAff (F.map (mapRingHom φ)) (a.map (mapRingHom φ)) (φ ξ) (φ η) = ordAff F a ξ η := by
  rw [ordAff, ordAff, parP, parP, derivative_mapP, evalAt_mapP]
  by_cases hy : evalAt (derivative F) ξ η ≠ 0
  · rw [if_pos ((map_ne_zero φ).2 hy), if_pos hy, brY_mapP φ F ξ η h0 hy,
      show PowerSeries.C (φ ξ) + PowerSeries.X = PowerSeries.map φ (PowerSeries.C ξ + PowerSeries.X) by
        rw [map_add, PowerSeries.map_C, PowerSeries.map_X],
      evalSerL_mapP, Risch.G5.order_map_field]
  · have hy' : ¬ φ (evalAt (derivative F) ξ η) ≠ 0 := by rw [not_not] at hy ⊢; rw [hy, map_zero]
    rw [if_neg hy', if_neg hy, brX_mapP φ F ξ η h0 (hsm.resolve_right hy),
      show PowerSeries.C (φ η) + PowerSeries.X = PowerSeries.map φ (PowerSeries.C η + PowerSeries.X) by
        rw [map_add, PowerSeries.map_C, PowerSeries.map_X],
      evalSerL_mapP, Risch.G5.order_map_field]

end Map

section Cond

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- `a ↦ a(X(s), Y(s))` is additive. -/
lemma evalSerL_add {E : Type*} [Field E] (a b : E[X][X]) (Xs Ys : PowerSeries E) :
    evalSerL (a + b) Xs Ys = evalSerL a Xs Ys + evalSerL b Xs Ys := by
  simp [evalSerL]

/-- Scalars over `k` pass through `a ↦ a(X(s), Y(s))` after mapping to `L`. -/
lemma evalSerL_smul (c : k) (a : k[X][X]) (Xs Ys : PowerSeries L) :
    evalSerL ((c • a).map (mapRingHom (algebraMap k L))) Xs Ys =
      PowerSeries.C (algebraMap k L c) * evalSerL (a.map (mapRingHom (algebraMap k L))) Xs Ys := by
  have h : c • a = Polynomial.C (Polynomial.C c) * a := by
    rw [Algebra.smul_def, Polynomial.algebraMap_apply, Polynomial.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]
  rw [h, Polynomial.map_mul, Polynomial.map_C, evalSerL, evalSerL, Polynomial.map_mul,
    Polynomial.eval_mul, Polynomial.map_C, Polynomial.eval_C, coe_mapRingHom, Polynomial.map_C, coe_eval₂RingHom,
    Polynomial.eval₂_C]

/-- **The conditions at an affine point** (P's `exists_cond`): a `k`-linear map with values in `L^c` whose kernel
has order `≥ c` at `(ξ, η)`. -/
theorem exists_condP (F : k[X][X]) (ξ η : L) (c : ℕ) :
    ∃ Φ : k[X][X] →ₗ[k] (Fin c → L), ∀ b, Φ b = 0 →
      (c : ℕ∞) ≤ ordAff (F.map (mapRingHom (algebraMap k L))) (b.map (mapRingHom (algebraMap k L))) ξ η := by
  set P := parP (F.map (mapRingHom (algebraMap k L))) ξ η
  refine ⟨{ toFun := fun b i => PowerSeries.coeff (i : ℕ) (evalSerL (b.map (mapRingHom (algebraMap k L))) P.1 P.2)
            map_add' := fun a b => by funext i; simp [Polynomial.map_add, evalSerL_add]
            map_smul' := fun c b => by
              funext i
              simp only [Pi.smul_apply, RingHom.id_apply]
              rw [evalSerL_smul, PowerSeries.coeff_C_mul, Algebra.smul_def] }, fun b hb => ?_⟩
  refine PowerSeries.nat_le_order _ c fun i hi => ?_
  exact congrFun hb ⟨i, hi⟩

end Cond

section Const

variable {E : Type*} [Field E]

local notation "cc" => (PowerSeries.constantCoeff (R := E))

lemma cc_parP_fst (F : E[X][X]) (ξ η : E) (h0 : evalAt F ξ η = 0)
    (hsm : evalAt (dXL F) ξ η ≠ 0 ∨ evalAt (derivative F) ξ η ≠ 0) : cc (parP F ξ η).1 = ξ := by
  rw [parP]
  by_cases hy : evalAt (derivative F) ξ η ≠ 0
  · rw [if_pos hy]; simp
  · rw [if_neg hy]; exact (brX_spec F ξ η h0 (hsm.resolve_right hy)).2

lemma cc_eval₂_C (r : E[X]) (Z : PowerSeries E) : cc (r.eval₂ PowerSeries.C Z) = r.eval (cc Z) := by
  rw [Polynomial.hom_eval₂]
  have : (PowerSeries.constantCoeff (R := E)).comp PowerSeries.C = RingHom.id E := by ext; simp
  rw [this]; rfl

/-- **The order of a function of `x`**: `ord_{(ξ, η)} q(x) = mult_ξ(q)·mult_η F(ξ, ·)`. -/
theorem ordAff_C (F : E[X][X]) (q : E[X]) (ξ η : E) (h0 : evalAt F ξ η = 0)
    (hsm : evalAt (dXL F) ξ η ≠ 0 ∨ evalAt (derivative F) ξ η ≠ 0) (hf : F.map (evalRingHom ξ) ≠ 0)
    (hq : q ≠ 0) :
    ordAff F (Polynomial.C q) ξ η = q.rootMultiplicity ξ * (F.map (evalRingHom ξ)).rootMultiplicity η := by
  obtain ⟨r, hr, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq ξ
  have hr0 : r.eval ξ ≠ 0 := fun h => hnd (dvd_iff_isRoot.2 h)
  have hx := ordAff_xsub F ξ η h0 hsm hf
  rw [ordAff, evalSerL_C] at hx ⊢
  set Xs := (parP F ξ η).1
  have hXs : cc Xs = ξ := cc_parP_fst F ξ η h0 hsm
  conv_lhs => rw [hr, Polynomial.eval₂_mul, Polynomial.eval₂_pow]
  rw [order_mul_unit _ _ (by rw [cc_eval₂_C, hXs]; exact hr0), PowerSeries.order_pow, hx, nsmul_eq_mul]

/-- **The fibre sum** over an algebraically closed field: `Σ_η mult_η f = n` for `f` of degree `n`. -/
theorem sum_rootMultiplicity [IsAlgClosed E] [DecidableEq E] (f : E[X]) :
    ∑ η ∈ f.roots.toFinset, f.rootMultiplicity η = f.natDegree := by
  rw [← IsAlgClosed.card_roots_eq_natDegree, ← Multiset.toFinset_sum_count_eq]
  exact Finset.sum_congr rfl fun η _ => (count_roots f).symm

end Const

end Risch.AlgC.M4.P6
