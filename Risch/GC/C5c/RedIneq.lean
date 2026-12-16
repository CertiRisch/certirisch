import Risch.GC.C5c.RedLattice

/-!
# ADR 0065 C5c-3: the inequality `div ā ≤ redDiv(div a)` (§19.21, step 1)

Generic Dedekind counting (`count_le_of_prod_le`): if `Π Iᵢ^{kᵢ} ⊆ J` with all `Iᵢ ≠ 0` and `J ≠ 0`, then every prime
occurs in `J` at most `Σ kᵢ·(its multiplicity in Iᵢ)` times.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open UniqueFactorizationMonoid

section Count

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

lemma normalizedFactors_prod_pow {ι : Type*} (s : Finset ι) (I : ι → Ideal R) (k : ι → ℕ) (hI : ∀ i ∈ s, I i ≠ ⊥) :
    normalizedFactors (∏ i ∈ s, I i ^ k i) = ∑ i ∈ s, k i • normalizedFactors (I i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [-Ideal.one_eq_top]
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, I i ≠ ⊥ := fun i hi => hI i (Finset.mem_insert_of_mem hi)
    have ha0 : I a ^ k a ≠ 0 := pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact hI a (Finset.mem_insert_self a s))
    have hs0 : ∏ i ∈ s, I i ^ k i ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i hi => pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact hs i hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, normalizedFactors_mul ha0 hs0, normalizedFactors_pow, ih hs]

/-- **Counting from a product inclusion.** -/
lemma count_le_of_prod_le {ι : Type*} (s : Finset ι) (I : ι → Ideal R) (k : ι → ℕ) (hI : ∀ i ∈ s, I i ≠ ⊥)
    (J : Ideal R) (hJ : J ≠ ⊥) (h : ∏ i ∈ s, I i ^ k i ≤ J) (Q : Ideal R) :
    Multiset.count Q (normalizedFactors J) ≤ ∑ i ∈ s, k i * Multiset.count Q (normalizedFactors (I i)) := by
  classical
  have h0 : ∏ i ∈ s, I i ^ k i ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i hi => pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact hI i hi)
  have hdvd : J ∣ ∏ i ∈ s, I i ^ k i := Ideal.dvd_iff_le.2 h
  have hle := (dvd_iff_normalizedFactors_le_normalizedFactors (by rwa [Ne, Ideal.zero_eq_bot]) h0).1 hdvd
  have := Multiset.count_le_of_le Q hle
  rw [normalizedFactors_prod_pow s I k hI, Multiset.count_sum'] at this
  simpa only [Multiset.count_nsmul, smul_eq_mul] using this

end Count

/-! ## The affine chart's setup from `checkAccept` and `goodRedC` -/

section Setup

open CompPoly Risch Risch.GC Risch.GC.C5 Risch.GC.K Polynomial

local notation "tp" => CPolynomial.toPoly

variable (q : ℕ) [Fact q.Prime] {C : Curve ℚ} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis ℚ}
  {mc mci : MaxCert ℚ} {δ : List ℤ}
  [Fact (Irreducible (redCurve q C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar q)) (FF (redCurve q C))]

lemma m3_eq_of_m {K : Type} [Field K] {c c' : MaxCert K} (h : c.m = c'.m) (i j k : ℕ) : m3 c i j k = m3 c' i j k := by
  simp only [m3, h]

lemma IntP_m3 {c : MaxCert ℚ} (hm : I3 q c.m) (i j k : ℕ) : IntP q (tp (m3 c i j k)) :=
  fun n => coeff_mem_of_PI q (m3_mem q hm i j k) n

/-- **The reduced certificate**: `C̄` is accepted with a certificate whose table is the reduction of `mc`'s. -/
theorem red_cert (hg : goodRedC q C B mc Bi mci δ = true) :
    ∃ mc' : MaxCert (Kbar q), (∃ mci' : MaxCert (Kbar q),
      AC.checkAccept (redCurve q C) (redBasis q B) mc' (redBasis q Bi) mci' δ = true) ∧
      ∀ i j k : ℕ, tp (m3 mc' i j k) = redK q (tp (m3 mc i j k)) := by
  have hI := goodRedC_integral q hg
  unfold goodRedC at hg
  rcases hC : redC q C with _ | C' <;> rcases hB : redB q B with _ | B' <;> rcases hmc : redMC q mc with _ | mc'' <;>
    rcases hBi : redB q Bi with _ | Bi' <;> rcases hmci : redMC q mci with _ | mci' <;>
    simp only [hC, hB, hmc, hBi, hmci, reduceCtorEq] at hg
  have hm'' : mc''.m = rc3 q mc.m := by
    have := redMC_m q hmc
    rw [redM3_eq q hI.2.2.2.1] at this
    exact (Option.some.inj this).symm
  refine ⟨CM.mapMC (algebraMap (ZMod q) (Kbar q)) mc'', ⟨CM.mapMC (algebraMap (ZMod q) (Kbar q)) mci', ?_⟩, ?_⟩
  · simp only [redCurve, redBasis, hC, hB, hBi]
    rw [AC.checkAccept_map]; exact hg
  · intro i j k
    rw [CM.m3_map, m3_eq_of_m (c' := rcMC q mc) (by rw [hm'']; rfl), m3_rc, tp_pm_rc]

end Setup

end Risch.GC.C5c
