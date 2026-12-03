import Risch.AlgC.M3.ResInf3

/-!
# ADR 0060 stage S3: Laurent series lemmas for the residues at infinity (general)

Not cyclic-specific: statements about Laurent series over a field of characteristic `0`.
* `orderTop_sub_of_pow`: two series of order `≥ 0` with the same nonzero constant term whose `g`-th
  powers agree to order `N` agree to order `N` (`Aᵍ − Bᵍ = (A − B)·Σ AⁱB^{g−1−i}`, the sum a unit).
-/

namespace Risch.AlgC.M3

open Polynomial HahnSeries

variable {Ck : Type} [Field Ck] [CharZero Ck]

lemma orderTop_geom_sum_unit {A B : LaurentSeries Ck} (hA : (0 : WithTop ℤ) ≤ A.orderTop)
    (hB : (0 : WithTop ℤ) ≤ B.orderTop) (hAB : A.coeff 0 = B.coeff 0) (ha : A.coeff 0 ≠ 0) (g : ℕ) (hg : 1 ≤ g) :
    (∑ i ∈ Finset.range g, A ^ i * B ^ (g - 1 - i)).orderTop = 0 := by
  classical
  -- series of order `≥ 0` are closed under `+`, `*`, `-`
  let P : LaurentSeries Ck → Prop := fun X => (0 : WithTop ℤ) ≤ X.orderTop
  have Padd : ∀ X Y, P X → P Y → P (X + Y) := fun X Y hX hY =>
    le_trans (le_min hX hY) (HahnSeries.min_orderTop_le_orderTop_add)
  have Pmul : ∀ X Y, P X → P Y → P (X * Y) := fun X Y hX hY => by
    show (0 : WithTop ℤ) ≤ (X * Y).orderTop
    rw [HahnSeries.orderTop_mul]; exact add_nonneg hX hY
  have Pneg : ∀ X, P X → P (-X) := fun X hX => by show (0 : WithTop ℤ) ≤ (-X).orderTop; rwa [HahnSeries.orderTop_neg]
  have Pone : P 1 := by show (0 : WithTop ℤ) ≤ (1 : LaurentSeries Ck).orderTop; rw [HahnSeries.orderTop_one]
  have Ppow : ∀ X k, P X → P (X ^ k) := fun X k hX => by
    induction k with
    | zero => rw [pow_zero]; exact Pone
    | succ k ih => rw [pow_succ]; exact Pmul _ _ ih hX
  have Psum : ∀ (s : Finset ℕ) (f : ℕ → LaurentSeries Ck), (∀ i ∈ s, P (f i)) → P (∑ i ∈ s, f i) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; show (0 : WithTop ℤ) ≤ (0 : LaurentSeries Ck).orderTop; simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact Padd _ _ (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  -- `D = A − B` has order `≥ 1`
  set D := A - B with hD
  have hD1 : ((1 : ℤ) : WithTop ℤ) ≤ D.orderTop := by
    rw [Risch.GC.le_orderTop_iff_coeff]
    intro i hi
    rcases lt_or_eq_of_le (show i ≤ 0 by omega) with hlt | rfl
    · rw [hD, HahnSeries.coeff_sub, HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast hlt) hA),
        HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast hlt) hB), sub_zero]
    · rw [hD, HahnSeries.coeff_sub, hAB, sub_self]
  -- `Bᵏ = Aᵏ − D·Qₖ`
  have hBk : ∀ k, ∃ Q, P Q ∧ B ^ k = A ^ k - D * Q := by
    intro k
    refine ⟨∑ j ∈ Finset.range k, A ^ j * B ^ (k - 1 - j), Psum _ _ fun j _ => Pmul _ _ (Ppow _ _ hA) (Ppow _ _ hB), ?_⟩
    have h := (Commute.all A B).geom_sum₂_mul k
    rw [hD, mul_comm, h]; ring
  have hS : ∃ Q, P Q ∧ (∑ i ∈ Finset.range g, A ^ i * B ^ (g - 1 - i)) = (g : LaurentSeries Ck) * A ^ (g - 1) + D * Q := by
    choose Q hQ hQe using hBk
    refine ⟨-∑ i ∈ Finset.range g, A ^ i * Q (g - 1 - i), Pneg _ (Psum _ _ fun i _ => Pmul _ _ (Ppow _ _ hA) (hQ _)), ?_⟩
    rw [Finset.sum_congr rfl fun i _ => by rw [hQe]]
    have : ∀ i ∈ Finset.range g, A ^ i * (A ^ (g - 1 - i) - D * Q (g - 1 - i)) = A ^ (g - 1) - D * (A ^ i * Q (g - 1 - i)) := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      rw [mul_sub, ← _root_.pow_add, show i + (g - 1 - i) = g - 1 by omega]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  obtain ⟨Q, hQ, hSe⟩ := hS
  -- `ord A = 0`
  have hA0 : A.orderTop = 0 := le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero ha) hA
  have hgA : ((g : LaurentSeries Ck) * A ^ (g - 1)).orderTop = 0 := by
    have hA0' : A.orderTop = ((0 : ℤ) : WithTop ℤ) := hA0
    rw [HahnSeries.orderTop_mul, ← zpow_natCast, Risch.GC.orderTop_zpow hA0', zero_mul,
      show (g : LaurentSeries Ck) = HahnSeries.C (g : Ck) by simp,
      HahnSeries.C_apply, HahnSeries.orderTop_single (by exact_mod_cast (show g ≠ 0 by omega))]
    rfl
  rw [hSe, HahnSeries.orderTop_add_eq_left, hgA]
  rw [hgA, HahnSeries.orderTop_mul]
  calc ((0 : ℤ) : WithTop ℤ) < ((1 : ℤ) : WithTop ℤ) := by exact_mod_cast (show (0 : ℤ) < 1 by norm_num)
    _ = ((1 : ℤ) : WithTop ℤ) + 0 := by rw [add_zero]
    _ ≤ D.orderTop + Q.orderTop := add_le_add hD1 hQ

/-- **Unit `g`-th roots agree as far as their powers do.** -/
lemma orderTop_sub_of_pow {A B : LaurentSeries Ck} (hA : (0 : WithTop ℤ) ≤ A.orderTop)
    (hB : (0 : WithTop ℤ) ≤ B.orderTop) (hAB : A.coeff 0 = B.coeff 0) (ha : A.coeff 0 ≠ 0) {g : ℕ} (hg : 1 ≤ g)
    {N : ℤ} (hN : (N : WithTop ℤ) ≤ (A ^ g - B ^ g).orderTop) : (N : WithTop ℤ) ≤ (A - B).orderTop := by
  have h := (Commute.all A B).geom_sum₂_mul g
  rw [← h, HahnSeries.orderTop_mul, orderTop_geom_sum_unit hA hB hAB ha g hg, zero_add] at hN
  exact hN

open Risch.Hyp Risch.Hyp.Laurent in
/-- `(fᵏ⁺¹)′ = (k + 1)·fᵏ·f′` for every integer `k` (`f ≠ 0`). -/
lemma ld_zpow_succ {f : LaurentSeries Ck} (hf : f ≠ 0) (k : ℤ) :
    ld (f ^ (k + 1)) = ((k + 1 : ℤ) : LaurentSeries Ck) * f ^ k * ld f := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [show (i : ℤ) + 1 + 1 = (i + 1) + 1 by ring, zpow_add_one₀ hf, ld_mul, ih, zpow_add_one₀ hf]
    push_cast; ring
  | pred i ih =>
    -- `ih : (f^{−i+1})′ = (−i+1)·f^{−i}·f′`, and `f^{−i+1} = f^{−i}·f`
    have hsp : f ^ (-(i : ℤ) + 1) = f ^ (-(i : ℤ)) * f := zpow_add_one₀ hf _
    rw [hsp, ld_mul] at ih
    have hm : f ^ (-(i : ℤ)) = f ^ (-(i : ℤ) - 1) * f := by
      rw [← zpow_add_one₀ hf]; congr 1; ring
    have key : f * ld (f ^ (-(i : ℤ))) = f * (((-(i : ℤ) : ℤ) : LaurentSeries Ck) * f ^ (-(i : ℤ) - 1) * ld f) := by
      have : f ^ (-(i : ℤ)) * ld f + f * ld (f ^ (-(i : ℤ))) =
          ((-(i : ℤ) + 1 : ℤ) : LaurentSeries Ck) * f ^ (-(i : ℤ)) * ld f := ih
      rw [hm] at this ⊢
      push_cast at this ⊢
      linear_combination this
    rw [show -(i : ℤ) - 1 + 1 = -(i : ℤ) by ring, mul_left_cancel₀ hf key]

open Risch.Hyp Risch.Hyp.Laurent in
/-- **The residue of `fᵏ·f′`:** `ord f` for `k = −1`, else `0`. -/
lemma res_zpow_ld {f : LaurentSeries Ck} (hf : f ≠ 0) (k : ℤ) :
    Laurent.res (f ^ k * ld f) = if k = -1 then (f.order : Ck) else 0 := by
  split_ifs with hk
  · rw [hk, zpow_neg_one, ← div_eq_inv_mul, res_logDeriv hf]
  · have hk1 : ((k + 1 : ℤ) : Ck) ≠ 0 := by exact_mod_cast (show k + 1 ≠ 0 by omega)
    have h := ld_zpow_succ hf k
    have : f ^ k * ld f = HahnSeries.C (((k + 1 : ℤ) : Ck))⁻¹ * ld (f ^ (k + 1)) := by
      rw [h, ← mul_assoc, ← mul_assoc]
      have : HahnSeries.C (((k + 1 : ℤ) : Ck))⁻¹ * ((k + 1 : ℤ) : LaurentSeries Ck) = 1 := by
        rw [show ((k + 1 : ℤ) : LaurentSeries Ck) = HahnSeries.C ((k + 1 : ℤ) : Ck) from (map_intCast _ _).symm, ← map_mul,
          inv_mul_cancel₀ hk1, map_one]
      rw [this, one_mul]
    rw [this, res_smul, res_deriv, mul_zero]

open Risch.Hyp Risch.Hyp.Laurent in
/-- **The residue of `s^c·Π(s⁻¹)·s′`** (`Π` a polynomial): `ord s · Π_{c+1}`. -/
lemma res_poly_inv_ld {s : LaurentSeries Ck} (hs : s ≠ 0) (c : ℤ) (P : Ck[X]) :
    Laurent.res (s ^ c * Polynomial.aeval s⁻¹ P * ld s) =
      (s.order : Ck) * (if 0 ≤ c + 1 then P.coeff (c + 1).toNat else 0) := by
  classical
  rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
  simp only [Algebra.smul_def, ← Risch.GCInt.C_eq_algebraMap']
  have hterm : ∀ k ∈ Finset.range (P.natDegree + 1), s ^ c * (HahnSeries.C (P.coeff k) * s⁻¹ ^ k) * ld s =
      HahnSeries.C (P.coeff k) * (s ^ (c - k) * ld s) := by
    intro k _
    rw [inv_pow, ← zpow_natCast, ← zpow_neg, show c - (k : ℤ) = c + -(k : ℤ) by ring, zpow_add₀ hs]
    ring
  have hres : ∀ (t : Finset ℕ) (F : ℕ → LaurentSeries Ck), Laurent.res (∑ k ∈ t, F k) = ∑ k ∈ t, Laurent.res (F k) := by
    intro t F
    induction t using Finset.induction_on with
    | empty => simp [Laurent.res]
    | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, res_add, ih]
  rw [hres, Finset.sum_congr rfl fun k hk => congrArg Laurent.res (hterm k hk)]
  simp only [res_smul, res_zpow_ld hs]
  split_ifs with hc
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, c + 1 = j := ⟨(c + 1).toNat, by omega⟩
    rw [hj, Int.toNat_natCast]
    by_cases hjd : j < P.natDegree + 1
    · rw [Finset.sum_eq_single j]
      · rw [if_pos (by omega), mul_comm]
      · intro k _ hkj; rw [if_neg (by omega), mul_zero]
      · intro h; exact absurd (Finset.mem_range.2 hjd) h
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
      exact Finset.sum_eq_zero fun k hk => by
        rw [if_neg (by have := Finset.mem_range.1 hk; omega), mul_zero]
  · rw [mul_zero]
    exact Finset.sum_eq_zero fun k _ => by rw [if_neg (by omega), mul_zero]

open Risch.Hyp Risch.Hyp.Laurent in
/-- **Residues only see orders `≤ E`** against `s′` (`ord s = −E`). -/
lemma res_ld_congr {s F G : LaurentSeries Ck} {E : ℤ} (hs : s.orderTop = ((-E : ℤ) : WithTop ℤ)) (hE : E ≠ 0)
    (hFG : ((E + 1 : ℤ) : WithTop ℤ) ≤ (F - G).orderTop) :
    Laurent.res (F * ld s) = Laurent.res (G * ld s) := by
  have hld : (ld s).orderTop = ((-E - 1 : ℤ) : WithTop ℤ) := by
    have hf0 : s.coeff (-E) ≠ 0 := HahnSeries.coeff_orderTop_ne hs
    apply le_antisymm
    · refine HahnSeries.orderTop_le_of_coeff_ne_zero ?_
      rw [show ld s = LaurentSeries.derivative Ck s from rfl, Laurent.coeff_derivative,
        show -E - 1 + 1 = -E by ring]
      exact mul_ne_zero (by exact_mod_cast (show -E ≠ 0 by omega)) hf0
    · rw [Risch.GC.le_orderTop_iff_coeff]
      intro i hi
      rw [show ld s = LaurentSeries.derivative Ck s from rfl, Laurent.coeff_derivative,
        HahnSeries.coeff_eq_zero_of_lt_orderTop (by rw [hs, WithTop.coe_lt_coe]; omega), mul_zero]
  have h : Laurent.res ((F - G) * ld s) = 0 := by
    rw [Laurent.res]
    apply HahnSeries.coeff_eq_zero_of_lt_orderTop
    rw [HahnSeries.orderTop_mul, hld]
    calc ((-1 : ℤ) : WithTop ℤ) < ((E + 1 : ℤ) : WithTop ℤ) + ((-E - 1 : ℤ) : WithTop ℤ) := by
          rw [← WithTop.coe_add]; exact_mod_cast (show (-1 : ℤ) < E + 1 + (-E - 1) by omega)
      _ ≤ (F - G).orderTop + ((-E - 1 : ℤ) : WithTop ℤ) := add_le_add hFG le_rfl
  rw [sub_mul, Laurent.res, HahnSeries.coeff_sub, sub_eq_zero] at h
  exact h

end Risch.AlgC.M3
