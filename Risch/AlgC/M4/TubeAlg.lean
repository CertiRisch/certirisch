import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Coprime.Ideal
import Mathlib.RingTheory.PowerSeries.Inverse
import Risch.Lint.DroppedHyp

/-!
# ADR 0062 PK′, steps 2–4: generic algebra

* `isCoprime_of_cc'`: monic polynomials over `k⟦t⟧` with coprime reductions mod `t` are coprime;
* `mem_prod_sup`: the CRT in the form step 3 uses (`x ∈ I_j + J` for pairwise coprime `I_j` gives `x ∈ ∏ I_j + J`);
* `eq_zero_of_dvd_comp`, `eq_C_mul_of_dvd_comp`: step 4's degree argument;
* `exists_primePow_factorization`: a monic polynomial over a field is a product of powers of distinct monic
  irreducibles.
-/

open Polynomial

namespace Risch.AlgC.M4

theorem isCoprime_of_cc' {k : Type*} [Field k] {f g : (PowerSeries k)[X]} (hf : f.Monic) (hg : g.Monic)
    (h : IsCoprime (f.map PowerSeries.constantCoeff) (g.map PowerSeries.constantCoeff)) : IsCoprime f g := by
  rw [← isUnit_resultant_iff_isCoprime hf]
  rw [← isUnit_resultant_iff_isCoprime (hf.map _), hf.natDegree_map, hg.natDegree_map, resultant_map_map] at h
  rw [PowerSeries.isUnit_iff_constantCoeff]
  exact h

theorem mem_mul_sup {A : Type*} [CommRing A] {I I' J : Ideal A} (hc : IsCoprime I I') {x : A}
    (hx : x ∈ I ⊔ J) (hx' : x ∈ I' ⊔ J) : x ∈ I * I' ⊔ J := by
  obtain ⟨a, ha, a', ha', haa⟩ := Ideal.isCoprime_iff_exists.1 hc
  obtain ⟨i, hi, j, hj, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨i', hi', j', hj', hij⟩ := Submodule.mem_sup.1 hx'
  have e : i + j = a * i' + a * j' + a' * i + a' * j := by
    have e0 : i + j = a * (i' + j') + a' * (i + j) := by
      rw [hij]; linear_combination (-(i + j)) * haa
    rw [e0]; ring
  rw [e]
  refine Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_) ?_
  · exact Ideal.mem_sup_left (Ideal.mul_mem_mul ha hi')
  · exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _ hj')
  · exact Ideal.mem_sup_left (mul_comm i a' ▸ Ideal.mul_mem_mul hi ha')
  · exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _ hj)

/-- **The CRT step.** -/
theorem mem_prod_sup {A : Type*} [CommRing A] (J : Ideal A) {ι : Type*} [DecidableEq ι] (I : ι → Ideal A)
    (s : Finset ι) (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (I i) (I j)) (x : A)
    (hx : ∀ i ∈ s, x ∈ I i ⊔ J) : x ∈ (∏ i ∈ s, I i) ⊔ J := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hc : IsCoprime (I a) (∏ i ∈ s, I i) := IsCoprime.prod_right fun i hi =>
      hcop a (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi) (fun h : a = i => ha (h ▸ hi))
    exact mem_mul_sup hc (hx a (Finset.mem_insert_self _ _))
      (ih (fun i hi j hj => hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
        fun i hi => hx i (Finset.mem_insert_of_mem hi))

variable {k : Type*} [Field k]

theorem comp_X_add_C_injective (a : k) : Function.Injective fun P : k[X] => P.comp (X + Polynomial.C a) := by
  intro P Q h
  have hinv : ∀ R : k[X], (R.comp (X + Polynomial.C a)).comp (X - Polynomial.C a) = R := fun R => by
    rw [comp_assoc]; simp
  rw [← hinv P, ← hinv Q]
  exact congrArg (fun R => R.comp (X - Polynomial.C a)) h

/-- **Step 4, `k ≥ 1`.** -/
theorem eq_zero_of_dvd_comp (P : k[X]) (a : k) (M : ℕ) (hdeg : P.natDegree < M)
    (hdvd : (X : k[X]) ^ M ∣ P.comp (X + Polynomial.C a)) : P = 0 := by
  have hd : (P.comp (X + Polynomial.C a)).natDegree < M := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]; exact hdeg
  have h0 := eq_zero_of_dvd_of_natDegree_lt hdvd (by rw [natDegree_X_pow]; exact hd)
  exact comp_X_add_C_injective a (by simpa using h0)

/-- **Step 4, `k = 0`.** -/
theorem eq_C_mul_of_dvd_comp (P : k[X]) (a : k) (M : ℕ) (hdeg : P.natDegree ≤ M)
    (hdvd : (X : k[X]) ^ M ∣ P.comp (X + Polynomial.C a)) :
    ∃ c : k, P = Polynomial.C c * (X - Polynomial.C a) ^ M := by
  obtain ⟨r, hr⟩ := hdvd
  by_cases hr0 : r = 0
  · refine ⟨0, comp_X_add_C_injective a ?_⟩
    simp only [hr, hr0, mul_zero, map_zero, zero_mul, zero_comp]
  have hd : (P.comp (X + Polynomial.C a)).natDegree ≤ M := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]; exact hdeg
  rw [hr, natDegree_mul (pow_ne_zero _ X_ne_zero) hr0, natDegree_X_pow] at hd
  have hr' : r = Polynomial.C (r.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
  refine ⟨r.coeff 0, comp_X_add_C_injective a ?_⟩
  show P.comp (X + Polynomial.C a) = (Polynomial.C (r.coeff 0) * (X - Polynomial.C a) ^ M).comp (X + Polynomial.C a)
  rw [mul_comp, C_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right, hr]
  conv_lhs => rw [hr']
  rw [mul_comm]

/-- **A monic polynomial is a product of powers of distinct monic irreducibles.** -/
theorem exists_primePow_factorization [DecidableEq k] (P : k[X]) (hP : P.Monic) :
    P = ∏ q ∈ (UniqueFactorizationMonoid.normalizedFactors P).toFinset,
      q ^ (UniqueFactorizationMonoid.normalizedFactors P).count q ∧
    ∀ q ∈ (UniqueFactorizationMonoid.normalizedFactors P).toFinset, Irreducible q ∧ q.Monic := by
  classical
  have hmem : ∀ q ∈ (UniqueFactorizationMonoid.normalizedFactors P).toFinset, Irreducible q ∧ q.Monic := by
    intro q hq
    have hq' := Multiset.mem_toFinset.1 hq
    have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq'
    refine ⟨hirr, ?_⟩
    rw [← UniqueFactorizationMonoid.normalize_normalized_factor q hq']
    exact monic_normalize hirr.ne_zero
  refine ⟨?_, hmem⟩
  rw [← Finset.prod_multiset_count]
  refine (eq_of_monic_of_associated hP ?_ (UniqueFactorizationMonoid.prod_normalizedFactors hP.ne_zero).symm)
  have := monic_multiset_prod_of_monic (UniqueFactorizationMonoid.normalizedFactors P) id
    fun q hq => (hmem q (Multiset.mem_toFinset.2 hq)).2
  simpa using this

end Risch.AlgC.M4
