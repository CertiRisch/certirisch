import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Risch.Lint.DroppedHyp

/-!
# One level of the nested purity argument (ADR 0063 step 2, draft)

In `RatFunc B`: `Yᴺ = C(A)·Xᵉ·Π Pⱼ^{aⱼ}` with monic `Pⱼ` forces, for every monic irreducible `q`,
`N ∣ e·cnt_q(X) + Σ aⱼ·cnt_q(Pⱼ)` (`cnt` the multiplicity), and `A` is an `N`-th power in `B`.
-/

open Polynomial UniqueFactorizationMonoid

namespace Risch.TB.NL

variable {B : Type*} [Field B] [DecidableEq B]

/-- The multiplicity of `q` in `p`, as an integer. -/
noncomputable def cnt (q p : B[X]) : ℤ := ((normalizedFactors p).count q : ℤ)

theorem cnt_mul (q : B[X]) {p₁ p₂ : B[X]} (h₁ : p₁ ≠ 0) (h₂ : p₂ ≠ 0) :
    cnt q (p₁ * p₂) = cnt q p₁ + cnt q p₂ := by
  simp [cnt, normalizedFactors_mul h₁ h₂]

theorem cnt_pow (q p : B[X]) (m : ℕ) : cnt q (p ^ m) = m * cnt q p := by
  simp [cnt, normalizedFactors_pow]

theorem cnt_one (q : B[X]) : cnt q 1 = 0 := by simp [cnt]

theorem cnt_C (q : B[X]) {A : B} (hA : A ≠ 0) : cnt q (C A) = 0 := by
  simp [cnt, normalizedFactors_of_isUnit (isUnit_C.mpr (IsUnit.mk0 _ hA))]

theorem cnt_prod (q : B[X]) {ι : Type*} (s : Finset ι) (f : ι → B[X]) (hf : ∀ i ∈ s, f i ≠ 0) :
    cnt q (∏ i ∈ s, f i) = ∑ i ∈ s, cnt q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cnt_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      cnt_mul q (hf a (Finset.mem_insert_self _ _))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- A monic irreducible `q` dividing a squarefree `p` occurs in it once. -/
theorem cnt_sq_of_dvd {q p : B[X]} (hq : Irreducible q) (hqm : q.Monic) (hp : p ≠ 0)
    (hs : Squarefree p) (hd : q ∣ p) : cnt q p = 1 := by
  have hnd := (squarefree_iff_nodup_normalizedFactors hp).mp hs
  obtain ⟨q', hq', hass⟩ := exists_mem_normalizedFactors_of_dvd hp hq hd
  have hq'm : q'.Monic := by
    rw [← normalize_normalized_factor q' hq']
    exact monic_normalize (ne_zero_of_mem_normalizedFactors hq')
  have : q' = q := (eq_of_monic_of_associated hqm hq'm hass).symm
  subst this
  simp [cnt, Multiset.count_eq_one_of_mem hnd hq']

/-- A polynomial not divisible by `q` does not contain it. -/
theorem cnt_of_not_dvd {q p : B[X]} (hd : ¬ q ∣ p) : cnt q p = 0 := by
  have : q ∉ normalizedFactors p := fun hm => hd (dvd_of_mem_normalizedFactors hm)
  simp [cnt, Multiset.count_eq_zero.mpr this]

/-- Integer powers of a polynomial in `RatFunc`, by sign. -/
theorem zpow_split (p : B[X]) (hp : p ≠ 0) (z : ℤ) :
    (algebraMap B[X] (RatFunc B) p) ^ z * (algebraMap B[X] (RatFunc B) p) ^ ((-z).toNat) =
      (algebraMap B[X] (RatFunc B) p) ^ z.toNat := by
  have hp' : algebraMap B[X] (RatFunc B) p ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective B)).mpr hp
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hp']
  congr 1
  omega

/-- **One level of purity.** -/
theorem level_pure {N : ℕ} (hN : N ≠ 0) {k : ℕ} (P : Fin k → B[X]) (hPm : ∀ j, (P j).Monic)
    (a : Fin k → ℤ) (e : ℤ) {A : B} (hA : A ≠ 0) (Y : RatFunc B)
    (h : Y ^ N = RatFunc.C A * (algebraMap B[X] (RatFunc B) X) ^ e *
      ∏ j, (algebraMap B[X] (RatFunc B) (P j)) ^ a j) :
    (∀ q : B[X], Irreducible q → q.Monic →
      (N : ℤ) ∣ e * cnt q X + ∑ j, a j * cnt q (P j)) ∧ ∃ a' : B, a' ^ N = A := by
  set φ := algebraMap B[X] (RatFunc B) with hφ
  have hinj : Function.Injective φ := RatFunc.algebraMap_injective B
  have hP0 : ∀ j, P j ≠ 0 := fun j => (hPm j).ne_zero
  set n := Y.num
  set d := Y.denom
  have hd0 : d ≠ 0 := Y.denom_ne_zero
  have hdm : d.Monic := Y.monic_denom
  have hY : Y = φ n / φ d := (RatFunc.num_div_denom Y).symm
  have hφd : φ d ≠ 0 := (map_ne_zero_iff _ hinj).mpr hd0
  -- the polynomial identity
  set L := n ^ N * X ^ ((-e).toNat) * ∏ j, P j ^ ((-a j).toNat) with hL
  set R := C A * d ^ N * X ^ e.toNat * ∏ j, P j ^ (a j).toNat with hR
  have hLR : L = R := by
    apply hinj
    have hX : φ X ≠ 0 := (map_ne_zero_iff _ hinj).mpr X_ne_zero
    have hn : φ n = Y * φ d := by rw [hY, div_mul_cancel₀ _ hφd]
    simp only [hL, hR, map_mul, map_pow, map_prod, hn, mul_pow, h]
    rw [show φ (C A) = RatFunc.C A from (RatFunc.algebraMap_C A)]
    have e1 := zpow_split (X : B[X]) X_ne_zero e
    have e2 : ∀ j, φ (P j) ^ a j * φ (P j) ^ ((-a j).toNat) = φ (P j) ^ (a j).toNat :=
      fun j => zpow_split (P j) (hP0 j) (a j)
    calc (RatFunc.C A * φ X ^ e * ∏ j, φ (P j) ^ a j) * φ d ^ N * φ X ^ ((-e).toNat) *
          (∏ j, φ (P j) ^ ((-a j).toNat))
        = RatFunc.C A * φ d ^ N * (φ X ^ e * φ X ^ ((-e).toNat)) *
          ((∏ j, φ (P j) ^ a j) * ∏ j, φ (P j) ^ ((-a j).toNat)) := by ring
      _ = _ := by rw [e1, ← Finset.prod_mul_distrib, Finset.prod_congr rfl fun j _ => e2 j]
  have hY0 : Y ≠ 0 := by
    intro h0
    rw [h0, zero_pow hN] at h
    refine (mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).mpr hA) (zpow_ne_zero _
      ((map_ne_zero_iff _ hinj).mpr X_ne_zero))) (Finset.prod_ne_zero_iff.mpr fun j _ =>
      zpow_ne_zero _ ((map_ne_zero_iff _ hinj).mpr (hP0 j)))) h.symm
  have hn0 : n ≠ 0 := RatFunc.num_ne_zero hY0
  have hL0 : L ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn0) (pow_ne_zero _ X_ne_zero))
    (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hP0 j))
  refine ⟨fun q hq hqm => ?_, n.leadingCoeff, ?_⟩
  · -- count `q` on both sides
    have hcL : cnt q L = N * cnt q n + ((-e).toNat : ℤ) * cnt q X +
        ∑ j, ((-a j).toNat : ℤ) * cnt q (P j) := by
      rw [hL, cnt_mul q (mul_ne_zero (pow_ne_zero _ hn0) (pow_ne_zero _ X_ne_zero))
          (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hP0 j)),
        cnt_mul q (pow_ne_zero _ hn0) (pow_ne_zero _ X_ne_zero), cnt_pow, cnt_pow,
        cnt_prod q _ _ fun j _ => pow_ne_zero _ (hP0 j)]
      simp only [cnt_pow]
    have hcR : cnt q R = N * cnt q d + (e.toNat : ℤ) * cnt q X +
        ∑ j, ((a j).toNat : ℤ) * cnt q (P j) := by
      rw [hR, cnt_mul q (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hA) (pow_ne_zero _ hd0))
          (pow_ne_zero _ X_ne_zero))
          (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hP0 j)),
        cnt_mul q (mul_ne_zero (C_ne_zero.mpr hA) (pow_ne_zero _ hd0)) (pow_ne_zero _ X_ne_zero),
        cnt_mul q (C_ne_zero.mpr hA) (pow_ne_zero _ hd0), cnt_C q hA, cnt_pow, cnt_pow,
        cnt_prod q _ _ fun j _ => pow_ne_zero _ (hP0 j)]
      simp only [cnt_pow, zero_add]
    have heq := hLR ▸ hcL
    rw [hcR] at heq
    refine ⟨cnt q n - cnt q d, ?_⟩
    have hsum : ∑ j, a j * cnt q (P j) = ∑ j, ((a j).toNat : ℤ) * cnt q (P j) -
        ∑ j, ((-a j).toNat : ℤ) * cnt q (P j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← sub_mul]; congr 1; omega
    have he : e = (e.toNat : ℤ) - ((-e).toNat : ℤ) := by omega
    rw [hsum, he]
    linear_combination heq
  · -- leading coefficients
    have h1 := congrArg leadingCoeff hLR
    rw [hL, hR] at h1
    simp only [leadingCoeff_mul, leadingCoeff_pow, leadingCoeff_prod, leadingCoeff_C,
      leadingCoeff_X, one_pow, hdm.leadingCoeff, fun j => (hPm j).leadingCoeff,
      Finset.prod_const_one, mul_one] at h1
    exact h1

end Risch.TB.NL
