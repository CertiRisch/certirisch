import Risch.GC.C6c.SemDefs

/-!
# ADR 0065 C6c-6 toward S7: the pole argument in `Ck(x)`

If the coordinates `W` of an antiderivative satisfy `D·W_j′ + Σ_k W_k·M_kj = Z_j` with `D, M, Z` polynomials, then
`W` has no pole at a point `α` with `D(α) ≠ 0` (`ode_no_pole`: at a pole of least order `o < 0`, the derivative term
has order `o − 1` and the others order `≥ o`). At the roots of `D` a pole has order at most `deg (denom W)`, so a
power of `D` clears every `W_j` (`exists_clear`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c

open Polynomial Risch Risch.Hyp Risch.Hyp.Laurent

section Pole

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

local notation "ιC" => algebraMap Ck[X] (RatFunc Ck)

/-- The expansion at `x = α`. -/
noncomputable abbrev Eat (α : Ck) : RatFunc Ck →+* LaurentSeries Ck := Hyp.expand _ (isTransc_shift α)

lemma le_orderTop_sum {ι : Type*} (t : Finset ι) (f : ι → LaurentSeries Ck) (k : WithTop ℤ)
    (h : ∀ i ∈ t, k ≤ (f i).orderTop) : k ≤ (∑ i ∈ t, f i).orderTop := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty, HahnSeries.orderTop_zero]; exact le_top
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (le_min (h a (Finset.mem_insert_self a t))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))) HahnSeries.min_orderTop_le_orderTop_add

lemma Eat_poly_coeff (α : Ck) (p : Ck[X]) (d : ℕ) : (Eat α (ιC p)).coeff (d : ℤ) = (taylor α p).coeff d := by
  rw [Eat, expand_shift_poly, kap_eq, HahnSeries.ofPowerSeries_apply_coeff, Polynomial.coeff_coe]

lemma order_Eat_poly_le (α : Ck) {p : Ck[X]} (hp : p ≠ 0) : (Eat α (ιC p)).order ≤ p.natDegree := by
  have ht : taylor α p ≠ 0 := fun h0 => hp ((taylor_injective α) (h0.trans (map_zero _).symm))
  have hc : (Eat α (ιC p)).coeff ((taylor α p).natDegree : ℤ) ≠ 0 := by
    rw [Eat_poly_coeff]; exact leadingCoeff_ne_zero.2 ht
  have := HahnSeries.order_le_of_coeff_ne_zero hc
  rwa [natDegree_taylor] at this

lemma Eat_poly_ne_zero (α : Ck) {p : Ck[X]} (hp : p ≠ 0) : Eat α (ιC p) ≠ 0 :=
  (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (RatFunc.algebraMap_injective Ck)).2 hp)

lemma order_Eat_poly_nonneg (α : Ck) {p : Ck[X]} (hp : p ≠ 0) : 0 ≤ (Eat α (ιC p)).order := by
  rcases order_expand_shift_poly_nonneg α (q := p) with h | h
  · exact absurd h (Eat_poly_ne_zero α hp)
  · exact h

lemma orderTop_Eat_poly_nonneg (α : Ck) (p : Ck[X]) : (0 : WithTop ℤ) ≤ (Eat α (ιC p)).orderTop := by
  by_cases hp : p = 0
  · rw [hp, map_zero, map_zero, HahnSeries.orderTop_zero]; exact le_top
  · rw [← HahnSeries.order_eq_orderTop_of_ne_zero (Eat_poly_ne_zero α hp)]
    exact_mod_cast order_Eat_poly_nonneg α hp

lemma order_Eat_poly_eq_zero (α : Ck) {p : Ck[X]} (hp : p.eval α ≠ 0) : (Eat α (ιC p)).order = 0 := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero ?_) (order_Eat_poly_nonneg α hp0)
  have := Eat_poly_coeff α p 0
  rw [Nat.cast_zero] at this
  rw [this, taylor_coeff_zero]; exact hp

lemma one_le_order_Eat_poly (α : Ck) {p : Ck[X]} (hp0 : p ≠ 0) (hp : p.eval α = 0) :
    1 ≤ (Eat α (ιC p)).order := by
  have h0 := order_Eat_poly_nonneg α hp0
  rcases h0.lt_or_eq with h | h
  · omega
  · exfalso
    have hc : (Eat α (ιC p)).coeff (Eat α (ιC p)).order ≠ 0 :=
      fun h' => Eat_poly_ne_zero α hp0 (HahnSeries.coeff_order_eq_zero.1 h')
    rw [← h] at hc
    have := Eat_poly_coeff α p 0
    rw [Nat.cast_zero] at this
    rw [this, taylor_coeff_zero] at hc
    exact hc hp

lemma order_inv_laurent {y : LaurentSeries Ck} (hy : y ≠ 0) : (y⁻¹).order = -y.order := by
  have h := HahnSeries.order_mul hy (inv_ne_zero hy)
  rw [mul_inv_cancel₀ hy, HahnSeries.order_one] at h
  omega

/-- At any point, a pole of `W` has order at most `deg (denom W)`. -/
lemma neg_natDegree_le_order_Eat (α : Ck) {W : RatFunc Ck} (hW : W ≠ 0) :
    -(W.denom.natDegree : ℤ) ≤ (Eat α W).order := by
  have hn : W.num ≠ 0 := fun h => hW (RatFunc.num_eq_zero_iff.1 h)
  have hd := RatFunc.denom_ne_zero W
  have hWe : Eat α W = Eat α (ιC W.num) / Eat α (ιC W.denom) := by rw [← map_div₀, RatFunc.num_div_denom]
  rw [hWe, div_eq_mul_inv,
    HahnSeries.order_mul (Eat_poly_ne_zero α hn) (inv_ne_zero (Eat_poly_ne_zero α hd)),
    order_inv_laurent (Eat_poly_ne_zero α hd)]
  have h1 := order_Eat_poly_nonneg α hn
  have h2 := order_Eat_poly_le α hd
  omega

/-- **The pole argument.** -/
lemma ode_no_pole {n : ℕ} (W : Fin n → RatFunc Ck) (Dp : Ck[X]) (M : Fin n → Fin n → Ck[X]) (Z : Fin n → Ck[X])
    (h : ∀ j, ιC Dp * ratDeriv (W j) + ∑ k, W k * ιC (M k j) = ιC (Z j)) (α : Ck) (hα : Dp.eval α ≠ 0) :
    ∀ j, W j ≠ 0 → 0 ≤ (Eat α (W j)).order := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨j1, hj1, hneg⟩ := hcon
  set S := Finset.univ.filter fun j => W j ≠ 0 with hS
  have hj1S : j1 ∈ S := by simp [hS, hj1]
  obtain ⟨j0, hj0S, hmin⟩ := S.exists_min_image (fun j => (Eat α (W j)).order) ⟨j1, hj1S⟩
  have hW0 : W j0 ≠ 0 := (Finset.mem_filter.1 hj0S).2
  set o := (Eat α (W j0)).order with ho_def
  have ho : o < 0 := lt_of_le_of_lt (hmin j1 hj1S) hneg
  have hEW : Eat α (W j0) ≠ 0 := (_root_.map_ne_zero _).2 hW0
  have hk : ∀ k, (o : WithTop ℤ) ≤ (Eat α (W k)).orderTop := fun k => by
    by_cases hWk : W k = 0
    · rw [hWk, map_zero, HahnSeries.orderTop_zero]; exact le_top
    · rw [← HahnSeries.order_eq_orderTop_of_ne_zero ((_root_.map_ne_zero _).2 hWk)]
      exact_mod_cast hmin k (by simp [hS, hWk])
  have heq := congrArg (Eat α) (h j0)
  rw [map_add, map_mul, map_sum] at heq
  simp only [map_mul] at heq
  have hld : Eat α (ratDeriv (W j0)) = ld (Eat α (W j0)) := by
    rw [Eat, ld_expand, ld_shift, mul_one]
  rw [hld] at heq
  have hlo : (ld (Eat α (W j0))).order = o - 1 := C4b.order_ld hEW (by omega)
  have hlne : ld (Eat α (W j0)) ≠ 0 := C4b.ld_ne_zero hEW (by omega)
  have hDp0 : Dp ≠ 0 := by rintro rfl; simp at hα
  have hD := order_Eat_poly_eq_zero α hα
  have hDne := Eat_poly_ne_zero α hDp0
  have hT1 : (Eat α (ιC Dp) * ld (Eat α (W j0))).orderTop = ((o - 1 : ℤ) : WithTop ℤ) := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (mul_ne_zero hDne hlne), HahnSeries.order_mul hDne hlne, hD,
      hlo, zero_add]
  have hT2 : (o : WithTop ℤ) ≤ (∑ k, Eat α (W k) * Eat α (ιC (M k j0))).orderTop := by
    refine le_orderTop_sum _ _ _ fun k _ => ?_
    rw [HahnSeries.orderTop_mul]
    calc (o : WithTop ℤ) = (o : WithTop ℤ) + 0 := (add_zero _).symm
      _ ≤ _ := add_le_add (hk k) (orderTop_Eat_poly_nonneg α _)
  have hT3 := orderTop_Eat_poly_nonneg α (Z j0)
  have hsub : Eat α (ιC Dp) * ld (Eat α (W j0)) =
      Eat α (ιC (Z j0)) + -(∑ k, Eat α (W k) * Eat α (ιC (M k j0))) := by
    rw [← sub_eq_add_neg, ← heq]; ring
  have hR : (o : WithTop ℤ) ≤ (Eat α (ιC (Z j0)) + -(∑ k, Eat α (W k) * Eat α (ιC (M k j0)))).orderTop := by
    refine le_trans (le_min ?_ ?_) HahnSeries.min_orderTop_le_orderTop_add
    · exact le_trans (by exact_mod_cast ho.le) hT3
    · rw [HahnSeries.orderTop_neg]; exact hT2
  rw [← hsub, hT1] at hR
  have : o ≤ o - 1 := by exact_mod_cast hR
  omega

/-- **A power of `D` clears the coordinates.** -/
lemma exists_clear {n : ℕ} (W : Fin n → RatFunc Ck) (Dp : Ck[X]) (hDp : Dp ≠ 0) (M : Fin n → Fin n → Ck[X])
    (Z : Fin n → Ck[X]) (h : ∀ j, ιC Dp * ratDeriv (W j) + ∑ k, W k * ιC (M k j) = ιC (Z j)) :
    ∃ N : ℕ, ∀ j, ∃ P : Ck[X], ιC (Dp ^ N) * W j = ιC P := by
  refine ⟨∑ j, (W j).denom.natDegree, fun j => ?_⟩
  set N := ∑ j, (W j).denom.natDegree
  refine poly_of_no_finite_poles _ fun α hne => ?_
  have hWj : W j ≠ 0 := right_ne_zero_of_mul hne
  have hDN : Dp ^ N ≠ 0 := pow_ne_zero _ hDp
  change 0 ≤ (Eat α (ιC (Dp ^ N) * W j)).order
  rw [map_mul, HahnSeries.order_mul (Eat_poly_ne_zero α hDN) ((_root_.map_ne_zero _).2 hWj)]
  by_cases hα : Dp.eval α = 0
  · have h1 : (N : ℤ) ≤ (Eat α (ιC (Dp ^ N))).order := by
      rw [map_pow, map_pow, HahnSeries.order_pow]
      have := one_le_order_Eat_poly α hDp hα
      rw [nsmul_eq_mul]
      nlinarith
    have h2 := neg_natDegree_le_order_Eat α hWj
    have h3 : ((W j).denom.natDegree : ℤ) ≤ N := by
      exact_mod_cast Finset.single_le_sum (f := fun j => (W j).denom.natDegree) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
    omega
  · have h1 := order_Eat_poly_nonneg α hDN
    have h2 := ode_no_pole W Dp M Z h α hα j hWj
    omega

end Pole

end Risch.GC.C6c
