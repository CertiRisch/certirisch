import Risch.GC.C3.Chain
import Risch.Tower.Uniqueness
import Risch.GCInt.PlaceOf

/-!
# ADR 0065 C4b: the chain rule into any Laurent field (for Trager's Lemma [3], p. 49)

* `adjoin_xy`: `FF C` is generated over `ℚ` by `x` and `y`;
* **`ld_map`**: for every ring map `ψ : FF C → L((s))`, `ld(ψ z) = ψ(z′)·ld(ψ x)`. No hypothesis on `ψ(x)`: it applies
  at infinity (`ψ = ε ∘ φ`, `ψ(x)` with a pole) as at finite places.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C4b

open Polynomial Risch.GC CompPoly Risch.Hyp.Laurent
open scoped Differential Risch

variable {C : Curve} [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

/-- GI-D6's local instance (ADR 0032). -/
local instance instFactMonicC4bc (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

/-- `FF C` is generated over `ℚ` by `x` and `y`. -/
theorem adjoin_xy : IntermediateField.adjoin ℚ ({xF C, yF C} : Set (FF C)) = ⊤ := by
  set E := IntermediateField.adjoin ℚ ({xF C, yF C} : Set (FF C))
  have hx : xF C ∈ E := IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
  have hy : yF C ∈ E := IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)
  have hpoly : ∀ p : ℚ[X], ιA p ∈ E := fun p => by
    induction p using Polynomial.induction_on with
    | C a => rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]; exact E.algebraMap_mem a
    | add p q hp hq => rw [map_add]; exact E.add_mem hp hq
    | monomial k a _ =>
      rw [map_mul, map_pow, ← Risch.GC.K.xF_eq_algebraMap]
      refine E.mul_mem ?_ (pow_mem hx _)
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]; exact E.algebraMap_mem a
  have hrat : ∀ a : RatFunc ℚ, algebraMap (RatFunc ℚ) (FF C) a ∈ E := fun a => by
    rw [← RatFunc.num_div_denom a, map_div₀, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
    exact E.div_mem (hpoly _) (hpoly _)
  rw [eq_top_iff]
  intro z _
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
  rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_eq_sum_range]
  refine E.sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact E.mul_mem (hrat _) (pow_mem (show AdjoinRoot.root C.toPolyK ∈ E from hy) i)

section LdMap

variable {L : Type} [Field L] [CharZero L] (ψ : FF C →+* LaurentSeries L)

/-- `ψ(P(x, y)) = P(ψ x, ψ y)`. -/
lemma map_biv (P : ℚ[X][X]) :
    ψ (P.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ (FF C)) (xF C)) (yF C)) =
      P.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ (LaurentSeries L)) (ψ (xF C))) (ψ (yF C)) := by
  rw [Polynomial.hom_eval₂]
  congr 1
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    exact congrArg (· a) (RingHom.ext_rat (ψ.comp (algebraMap ℚ (FF C))) (algebraMap ℚ (LaurentSeries L)))
  · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

/-- The curve's equation, in the `eval₂₂` form. -/
lemma curve_biv : C.toPoly.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ (FF C)) (xF C)) (yF C) = 0 := by
  have h := Risch.GC.eval₂_curve_yF C
  convert h using 2
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    rw [IsScalarTower.algebraMap_apply ℚ ℚ[X] (FF C), Polynomial.algebraMap_eq]
  · simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Risch.GC.K.xF_eq_algebraMap]

/-- **The chain rule into `L((s))`:** `ld(ψ z) = ψ(z′)·ld(ψ x)` for every `z ∈ FF C`. -/
theorem ld_map (z : FF C) : ld (ψ z) = ψ (z′) * ld (ψ (xF C)) := by
  haveI : CharZero (FF C) := charZero_of_injective_algebraMap (algebraMap ℚ (FF C)).injective
  have hrat : ∀ q : ℚ, (algebraMap ℚ (FF C) q)′ = 0 := fun q => by
    rw [eq_ratCast]; exact Risch.GCInt.deriv_ratCast_L q
  have hldrat : ∀ q : ℚ, ld (algebraMap ℚ (LaurentSeries L) q) = 0 := fun q => by
    rw [eq_ratCast, ← map_ratCast (HahnSeries.C (Γ := ℤ) (R := L)) q]
    ext n
    rw [Risch.Hyp.Laurent.coeff_derivative, HahnSeries.C_apply, HahnSeries.coeff_single, HahnSeries.coeff_zero]
    by_cases h : n + 1 = 0
    · rw [h]; simp
    · rw [if_neg h, mul_zero]
  have hx1 : (xF C)′ = 1 := by
    show (algebraMap (RatFunc ℚ) (FF C) RatFunc.X)′ = 1
    rw [← algebraMap.coe_deriv, Risch.deriv_X]; exact algebraMap.coe_one
  -- the y step
  have hFF := Risch.GCInt.D_eval₂₂ (fun z : FF C => z′) (fun a b => map_add _ a b)
    (fun a b => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]) hrat C.toPoly (xF C) (yF C)
  have hLS := Risch.GCInt.D_eval₂₂ (ld (C := L)) ld_add (fun a b => ld_mul a b) hldrat C.toPoly (ψ (xF C)) (ψ (yF C))
  erw [curve_biv (C := C)] at hFF
  rw [Derivation.map_zero, hx1, mul_one] at hFF
  rw [← map_biv, curve_biv (C := C), map_zero] at hLS
  have hLS0 : ld (0 : LaurentSeries L) = 0 := map_zero _
  rw [hLS0] at hLS
  have hFy : (derivative C.toPoly).eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ (FF C)) (xF C)) (yF C) ≠ 0 := by
    have hφ : Polynomial.eval₂RingHom (algebraMap ℚ (FF C)) (xF C) = algebraMap ℚ[X] (FF C) := by
      refine Polynomial.ringHom_ext (fun a => ?_) ?_
      · simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        rw [IsScalarTower.algebraMap_apply ℚ ℚ[X] (FF C), Polynomial.algebraMap_eq]
      · simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Risch.GC.K.xF_eq_algebraMap]
    rw [hφ]
    have hirr : Irreducible C.toPolyK := Fact.out
    have hsep : C.toPolyK.Separable := hirr.separable
    have h := hsep.aeval_derivative_ne_zero (x := yF C) (by rw [yF, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
    intro h0
    apply h
    show Polynomial.aeval (yF C) (derivative (C.toPoly.map (algebraMap ℚ[X] (RatFunc ℚ)))) = 0
    rw [Polynomial.derivative_map, Polynomial.aeval_def, Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq]
    exact h0
  have hy : ld (ψ (yF C)) = ψ ((yF C)′) * ld (ψ (xF C)) := by
    have hψ := congrArg ψ hFF
    rw [map_zero, map_add, map_mul] at hψ
    erw [map_biv, map_biv] at hψ
    have hne := (map_ne_zero ψ).2 hFy
    erw [map_biv] at hne
    apply mul_left_cancel₀ hne
    linear_combination -hLS + ld (ψ (xF C)) * hψ
  have key := Risch.deriv_eq_of_adjoin (F := ℚ) adjoin_xy ψ (fun z => ld (ψ z)) (fun z => ψ (z′) * ld (ψ (xF C)))
    (fun a b => by rw [map_add, ld_add]) (fun a b => by rw [map_mul, ld_mul])
    (fun a b => by rw [map_add, map_add, add_mul])
    (fun a b => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]; ring)
    (fun c => by
      rw [eq_ratCast, map_ratCast, ← eq_ratCast (algebraMap ℚ (LaurentSeries L))]
      exact hldrat c)
    (fun c => by rw [eq_ratCast, Risch.GCInt.deriv_ratCast_L, map_zero, zero_mul])
    (fun v hv => by
      rcases hv with rfl | hv
      · rw [hx1, map_one, one_mul]
      · rw [Set.mem_singleton_iff] at hv; subst hv; exact hy)
  exact congrFun key z

end LdMap

section Order

variable {L : Type} [Field L] [CharZero L]

lemma coeff_order_ne {f : LaurentSeries L} (hf : f ≠ 0) : f.coeff f.order ≠ 0 :=
  fun h => hf (HahnSeries.coeff_order_eq_zero.1 h)

lemma coeff_ld_pred {f : LaurentSeries L} (hf : f ≠ 0) (h0 : f.order ≠ 0) : (ld f).coeff (f.order - 1) ≠ 0 := by
  rw [Risch.Hyp.Laurent.coeff_derivative, sub_add_cancel]
  exact mul_ne_zero (by exact_mod_cast h0) (coeff_order_ne hf)

lemma ld_ne_zero {f : LaurentSeries L} (hf : f ≠ 0) (h0 : f.order ≠ 0) : ld f ≠ 0 := fun h =>
  coeff_ld_pred hf h0 (by rw [h, HahnSeries.coeff_zero])

/-- `ord(f′) = ord f − 1` when `ord f ≠ 0` (characteristic 0). -/
lemma order_ld {f : LaurentSeries L} (hf : f ≠ 0) (h0 : f.order ≠ 0) : (ld f).order = f.order - 1 := by
  have hne := ld_ne_zero hf h0
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (coeff_ld_pred hf h0)) ?_
  by_contra hlt
  push_neg at hlt
  have := coeff_order_ne hne
  rw [Risch.Hyp.Laurent.coeff_derivative] at this
  refine this ?_
  rw [HahnSeries.coeff_eq_zero_of_lt_order (by linarith), mul_zero]

variable {C : Curve} [Fact (Irreducible C.toPolyK)]

/-- **Trager's Lemma [3] in order form** (thesis p. 49): if `ord ψ(x) = −e` with `e ≥ 1` and `ord ψ(z) = k ≠ 0`, then
`ord ψ(z′) = k + e`. -/
theorem order_deriv_inf (ψ : FF C →+* LaurentSeries L) {e : ℕ} (he : 1 ≤ e) (hx : (ψ (xF C)).order = -(e : ℤ))
    {z : FF C} (hz : z ≠ 0) (hk : (ψ z).order ≠ 0) : (ψ (z′)).order = (ψ z).order + e := by
  have hψz : ψ z ≠ 0 := (map_ne_zero ψ).2 hz
  have hψx : ψ (xF C) ≠ 0 := fun h => by
    rw [h, HahnSeries.order_zero] at hx; omega
  have hlx := order_ld hψx (by rw [hx]; omega)
  have hlz := order_ld hψz hk
  have hldx : ld (ψ (xF C)) ≠ 0 := ld_ne_zero hψx (by rw [hx]; omega)
  have hmap := ld_map ψ z
  have hd : ψ (z′) ≠ 0 := fun h => by
    rw [h, zero_mul] at hmap
    exact ld_ne_zero hψz hk hmap
  have := congrArg HahnSeries.order hmap
  rw [HahnSeries.order_mul hd hldx, hlz, hlx, hx] at this
  omega

end Order

end Risch.GC.C4b
