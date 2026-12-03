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

end Risch.AlgC.M3
