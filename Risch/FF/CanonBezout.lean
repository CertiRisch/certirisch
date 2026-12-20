import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.Polynomial.FieldDivision
import Risch.Lint.DroppedHyp

/-!
# ADR 0051 route A (A2-S3): Bézout to a nonzero constant over a UFD
-/

set_option autoImplicit false

namespace Risch.FF.CanonProof

open Polynomial

/-- **Bézout to a constant.** Over a UFD `R`, polynomials whose common divisors in `R[X]` are all
units have a combination that is a nonzero constant: their gcd over `Frac R` is a unit (else
Gauss's lemma gives a primitive common divisor of positive degree in `R[X]`), and clearing the
denominators of a Bézout identity there gives the constant. -/
theorem bezout_const {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] {m : ℕ}
    (P : Fin m → R[X]) (hcop : ∀ q : R[X], (∀ i, q ∣ P i) → IsUnit q) :
    ∃ (s : Fin m → R[X]) (δ : R), δ ≠ 0 ∧ ∑ i, s i * P i = C δ := by
  classical
  let _ := UniqueFactorizationMonoid.strongNormalizationMonoid (α := R)
  let _ := UniqueFactorizationMonoid.toNormalizedGCDMonoid R
  let K := FractionRing R
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  let Pm : Fin m → K[X] := fun i => (P i).map (algebraMap R K)
  let I : Ideal K[X] := Ideal.span (Set.range Pm)
  let G := Submodule.IsPrincipal.generator I
  have hI : I = Ideal.span {G} := (Submodule.IsPrincipal.span_singleton_generator I).symm
  have hGdvd : ∀ i, G ∣ Pm i := fun i => by
    have : Pm i ∈ I := Ideal.subset_span ⟨i, rfl⟩
    rw [hI, Ideal.mem_span_singleton] at this; exact this
  by_cases hG : IsUnit G
  · -- `1 ∈ I`: a Bézout identity over `K`, then clear the denominators
    have h1 : (1 : K[X]) ∈ I := by
      rw [Ideal.eq_top_of_isUnit_mem I (Submodule.IsPrincipal.generator_mem I) hG]; trivial
    obtain ⟨t, ht⟩ := Ideal.mem_span_range_iff_exists_fun.1 h1
    choose b hb hq using fun i => IsLocalization.integerNormalization_spec (nonZeroDivisors R) (t i)
    let q := fun i => IsLocalization.integerNormalization (nonZeroDivisors R) (t i)
    let β := ∏ i, b i
    refine ⟨fun i => C (∏ j ∈ Finset.univ.erase i, b j) * q i, β, ?_, ?_⟩
    · exact Finset.prod_ne_zero_iff.2 fun i _ => nonZeroDivisors.ne_zero (hb i)
    · apply map_injective _ hinj
      have hs : ∀ i, (C (∏ j ∈ Finset.univ.erase i, b j) * q i).map (algebraMap R K) =
          C (algebraMap R K β) * t i := by
        intro i
        rw [Polynomial.map_mul, map_C, hq i, ← algebraMap_smul K (b i) (t i),
          Polynomial.smul_eq_C_mul, ← mul_assoc, ← C_mul,
          ← map_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
      simp only [Polynomial.map_sum, Polynomial.map_mul, hs, map_C]
      simp only [mul_assoc, ← Finset.mul_sum]
      change C (algebraMap R K β) * ∑ i, t i * Pm i = _
      rw [ht, mul_one]
  · -- otherwise Gauss's lemma gives a primitive common divisor of positive degree in `R[X]`
    exfalso
    have hG0 : G ≠ 0 := by
      intro h0
      have hP0 : ∀ i, P i = 0 := fun i => by
        have := hGdvd i
        rw [h0, zero_dvd_iff] at this
        exact map_injective _ hinj (by simpa [Pm] using this)
      exact Polynomial.not_isUnit_X (hcop X fun i => by rw [hP0 i]; exact dvd_zero _)
    have hdeg : 0 < G.natDegree := by
      rw [Nat.pos_iff_ne_zero]; intro hd
      apply hG
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd]
      refine isUnit_C.2 (isUnit_iff_ne_zero.2 fun hc => hG0 ?_)
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd, hc, map_zero]
    obtain ⟨b, hb, hmap⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) G
    set N := IsLocalization.integerNormalization (nonZeroDivisors R) G
    have hbK : algebraMap R K b ≠ 0 := (map_ne_zero_iff _ hinj).2 (nonZeroDivisors.ne_zero hb)
    have hmapb : N.map (algebraMap R K) = C (algebraMap R K b) * G := by
      rw [hmap, ← algebraMap_smul K b G, Polynomial.smul_eq_C_mul]
    have hQG : N.primPart.map (algebraMap R K) ∣ G := by
      have h1 : N.primPart.map (algebraMap R K) ∣ N.map (algebraMap R K) :=
        Polynomial.map_dvd _ ⟨C N.content, by rw [mul_comm]; exact eq_C_content_mul_primPart N⟩
      rw [hmapb] at h1
      exact (IsUnit.dvd_mul_left (isUnit_C.2 hbK.isUnit)).1 h1
    have hQ : ∀ i, N.primPart ∣ P i := fun i =>
      ((isPrimitive_primPart N).dvd_iff_fraction_map_dvd_fraction_map K).2 (hQG.trans (hGdvd i))
    have hQdeg : N.primPart.natDegree = G.natDegree := by
      rw [natDegree_primPart, ← natDegree_map_eq_of_injective hinj N, hmapb, natDegree_C_mul hbK]
    have := natDegree_eq_zero_of_isUnit (hcop _ hQ)
    omega

end Risch.FF.CanonProof
