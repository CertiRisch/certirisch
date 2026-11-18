import Risch.G5.NormCount

/-!
# ADR 0038 P3d, general part: the norm's valuation from the orders above it

For `z ∈ FF C` nonzero and a prime `v` of `ℚ[x]`, if `ord_P z = k_P` at each prime `P` of `OC C`
above `v`, then `ord_v (Nm z) = Σ_P f_P·k_P` (`valuation_norm`). And an element of `ℚ(x)` with
valuation `1` at every prime of `ℚ[x]` is a nonzero constant (`eq_C_of_valuation_eq_one`).
-/

namespace Risch.G5

open Risch.GC Polynomial IsDedekindDomain UniqueFactorizationMonoid

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

/-- The primes of `OC C` above `v`. -/
noncomputable abbrev primesAbove (v : HeightOneSpectrum ℚ[X]) : Finset (Ideal (OC C)) :=
  IsDedekindDomain.primesOverFinset v.asIdeal (OC C)

lemma mem_primesAbove {v : HeightOneSpectrum ℚ[X]} {P : Ideal (OC C)} :
    P ∈ primesAbove C v ↔ P.IsPrime ∧ P.under ℚ[X] = v.asIdeal := by
  rw [IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot, Ideal.primesOver, Set.mem_ofPred_eq, Ideal.liesOver_iff]
  exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩

lemma ne_bot_of_mem_primesAbove {v : HeightOneSpectrum ℚ[X]} {P : Ideal (OC C)} (hP : P ∈ primesAbove C v) :
    P ≠ ⊥ := by
  rw [IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot] at hP
  exact Ideal.ne_bot_of_mem_primesOver v.ne_bot hP

/-- A prime above `v` as a point of the height-one spectrum. -/
noncomputable def toHOS {v : HeightOneSpectrum ℚ[X]} (P : Ideal (OC C)) (hP : P ∈ primesAbove C v) :
    HeightOneSpectrum (OC C) :=
  ⟨P, ((mem_primesAbove C).1 hP).1, ne_bot_of_mem_primesAbove C hP⟩

/-- `ord_v (Nm a) = Σ_{P | v} f_P · ord_P a` for `a ∈ OC C`, as multiplicities. -/
lemma count_intNorm_over (a : OC C) (ha : a ≠ 0) (v : HeightOneSpectrum ℚ[X]) :
    Multiset.count v.asIdeal (normalizedFactors (Ideal.span {Algebra.intNorm ℚ[X] (OC C) a})) =
      ∑ P ∈ primesAbove C v, P.inertiaDeg ℚ[X] * Multiset.count P (normalizedFactors (Ideal.span {a})) := by
  rw [count_intNorm C a ha, Finset.sum_multiset_map_count]
  set NF := normalizedFactors (Ideal.span {a})
  let h : Ideal (OC C) → ℕ := fun P =>
    if P.under ℚ[X] = v.asIdeal then P.inertiaDeg ℚ[X] * Multiset.count P NF else 0
  have e1 : ∑ P ∈ NF.toFinset, Multiset.count P NF •
      (if P.under ℚ[X] = v.asIdeal then P.inertiaDeg ℚ[X] else 0) = ∑ P ∈ NF.toFinset, h P := by
    refine Finset.sum_congr rfl fun P _ => ?_
    simp only [h, smul_eq_mul]
    split_ifs <;> ring
  have e2 : ∑ P ∈ primesAbove C v, P.inertiaDeg ℚ[X] * Multiset.count P NF = ∑ P ∈ primesAbove C v, h P := by
    refine Finset.sum_congr rfl fun P hP => ?_
    simp only [h, ((mem_primesAbove C).1 hP).2, ite_true]
  rw [e1, e2]
  have hsub1 : NF.toFinset ⊆ NF.toFinset ∪ primesAbove C v := Finset.subset_union_left
  have hsub2 : primesAbove C v ⊆ NF.toFinset ∪ primesAbove C v := Finset.subset_union_right
  rw [Finset.sum_subset hsub1, Finset.sum_subset hsub2]
  · intro P hP hPn
    simp only [h]
    split_ifs with hu
    · have hmem : P ∈ NF.toFinset := by
        rcases Finset.mem_union.1 hP with h1 | h1
        · exact h1
        · exact absurd h1 hPn
      have hpr := prime_of_normalized_factor P (Multiset.mem_toFinset.1 hmem)
      exact absurd ((mem_primesAbove C).2 ⟨Ideal.isPrime_of_prime hpr, hu⟩) hPn
    · rfl
  · intro P _ hPn
    simp only [h, Multiset.count_eq_zero.2 (fun hm => hPn (Multiset.mem_toFinset.2 hm)), mul_zero,
      ite_self]

/-- The norm of `a ∈ OC C`, read in `ℚ(x)`. -/
lemma norm_algebraMap_OC (a : OC C) :
    Algebra.norm (RatFunc ℚ) (algebraMap (OC C) (FF C) a) =
      algebraMap ℚ[X] (RatFunc ℚ) (Algebra.intNorm ℚ[X] (OC C) a) := by
  have : IsLocalization (Algebra.algebraMapSubmonoid (OC C) (nonZeroDivisors ℚ[X])) (FF C) :=
    IsIntegralClosure.isLocalization ℚ[X] (RatFunc ℚ) (FF C) (OC C)
  rw [Algebra.intNorm_eq_norm]
  exact Algebra.norm_localization ℚ[X] (nonZeroDivisors ℚ[X]) a

lemma valuation_algebraMap_OC (P : HeightOneSpectrum (OC C)) (a : OC C) (ha : a ≠ 0) :
    P.valuation (FF C) (algebraMap (OC C) (FF C) a) =
      WithZero.exp (-(Multiset.count P.asIdeal (normalizedFactors (Ideal.span {a})) : ℤ)) := by
  rw [HeightOneSpectrum.valuation_of_algebraMap, intValuation_eq_count P ha]

lemma valuation_algebraMap_Q (v : HeightOneSpectrum ℚ[X]) (b : ℚ[X]) (hb : b ≠ 0) :
    v.valuation (RatFunc ℚ) (algebraMap ℚ[X] (RatFunc ℚ) b) =
      WithZero.exp (-(Multiset.count v.asIdeal (normalizedFactors (Ideal.span {b})) : ℤ)) := by
  rw [HeightOneSpectrum.valuation_of_algebraMap, intValuation_eq_count v hb]

lemma intNorm_ne_zero (a : OC C) (ha : a ≠ 0) : Algebra.intNorm ℚ[X] (OC C) a ≠ 0 := by
  rw [Algebra.intNorm_eq_norm]
  exact Algebra.norm_ne_zero_iff.2 ha

/-- **The norm's valuation:** if `ord_P z = k_P` at every prime `P` above `v`, then
`ord_v (Nm z) = Σ_P f_P · k_P`. -/
theorem valuation_norm (z : FF C) (hz : z ≠ 0) (v : HeightOneSpectrum ℚ[X]) (k : Ideal (OC C) → ℤ)
    (hk : ∀ P (hP : P ∈ primesAbove C v),
      (toHOS C P hP).valuation (FF C) z = WithZero.exp (-k P)) :
    v.valuation (RatFunc ℚ) (Algebra.norm (RatFunc ℚ) z) =
      WithZero.exp (-∑ P ∈ primesAbove C v, (P.inertiaDeg ℚ[X] : ℤ) * k P) := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (OC C)) z
  simp only at hz hk ⊢
  have hs : (s : OC C) ≠ 0 := nonZeroDivisors.coe_ne_zero s
  have ha : a ≠ 0 := by rintro rfl; exact hz (by simp)
  have hdiv : IsLocalization.mk' (FF C) a s =
      algebraMap (OC C) (FF C) a / algebraMap (OC C) (FF C) s := IsFractionRing.mk'_eq_div s
  have hsF : algebraMap (OC C) (FF C) s ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (OC C) (FF C))).2 hs
  -- the orders `k P` are differences of multiplicities
  have hkP : ∀ P (hP : P ∈ primesAbove C v), k P =
      (Multiset.count P (normalizedFactors (Ideal.span {a})) : ℤ) -
        Multiset.count P (normalizedFactors (Ideal.span {(s : OC C)})) := by
    intro P hP
    have h1 := hk P hP
    rw [hdiv, map_div₀, valuation_algebraMap_OC C _ a ha, valuation_algebraMap_OC C _ _ hs,
      ← WithZero.exp_sub, WithZero.exp_inj] at h1
    simp only [toHOS] at h1
    linarith
  -- the norm
  have hN : Algebra.norm (RatFunc ℚ) (IsLocalization.mk' (FF C) a s) =
      algebraMap ℚ[X] (RatFunc ℚ) (Algebra.intNorm ℚ[X] (OC C) a) /
        algebraMap ℚ[X] (RatFunc ℚ) (Algebra.intNorm ℚ[X] (OC C) s) := by
    rw [← norm_algebraMap_OC, ← norm_algebraMap_OC, hdiv, eq_div_iff, ← map_mul,
      div_mul_cancel₀ _ hsF]
    rw [norm_algebraMap_OC]
    exact (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).2 (intNorm_ne_zero C _ hs)
  rw [hN, map_div₀, valuation_algebraMap_Q _ _ (intNorm_ne_zero C a ha),
    valuation_algebraMap_Q _ _ (intNorm_ne_zero C _ hs), ← WithZero.exp_sub,
    count_intNorm_over C a ha, count_intNorm_over C _ hs]
  have hsum : ∑ P ∈ primesAbove C v, (P.inertiaDeg ℚ[X] : ℤ) * k P =
      ∑ P ∈ primesAbove C v, (P.inertiaDeg ℚ[X] : ℤ) *
        (Multiset.count P (normalizedFactors (Ideal.span {a})) : ℤ) -
      ∑ P ∈ primesAbove C v, (P.inertiaDeg ℚ[X] : ℤ) *
        (Multiset.count P (normalizedFactors (Ideal.span {(s : OC C)})) : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun P hP => by rw [hkP P hP]; ring
  congr 1
  push_cast
  rw [hsum]
  ring

/-- The prime of `ℚ[x]` generated by an irreducible `q`. -/
noncomputable def hosOf (q : ℚ[X]) (hq : Irreducible q) : HeightOneSpectrum ℚ[X] :=
  ⟨Ideal.span {q}, (PrincipalIdealRing.isMaximal_of_irreducible hq).isPrime,
    by rw [Ne, Ideal.span_singleton_eq_bot]; exact hq.ne_zero⟩

lemma valuation_lt_one_of_dvd (q : ℚ[X]) (hq : Irreducible q) (b : ℚ[X]) (hb : q ∣ b) :
    (hosOf q hq).valuation (RatFunc ℚ) (algebraMap ℚ[X] (RatFunc ℚ) b) < 1 := by
  rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]
  exact Ideal.mem_span_singleton.2 hb

lemma valuation_eq_one_of_coprime (q : ℚ[X]) (hq : Irreducible q) (b : ℚ[X]) (hb : ¬ q ∣ b) :
    (hosOf q hq).valuation (RatFunc ℚ) (algebraMap ℚ[X] (RatFunc ℚ) b) = 1 := by
  rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
  exact fun h => hb (Ideal.mem_span_singleton.1 h)

/-- An element of `ℚ(x)` with valuation `1` at every prime of `ℚ[x]` is a nonzero constant. -/
theorem eq_C_of_valuation_eq_one (z : RatFunc ℚ) (hz : z ≠ 0)
    (h : ∀ v : HeightOneSpectrum ℚ[X], v.valuation (RatFunc ℚ) z = 1) :
    ∃ c : ℚ, c ≠ 0 ∧ z = RatFunc.C c := by
  have hcop := RatFunc.isCoprime_num_denom z
  have hz' := RatFunc.num_div_denom z
  have hd0 : z.denom ≠ 0 := RatFunc.denom_ne_zero z
  have hn0 : z.num ≠ 0 := RatFunc.num_ne_zero hz
  have hdF : algebraMap ℚ[X] (RatFunc ℚ) z.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).2 hd0
  have key : ∀ q : ℚ[X], Irreducible q → ¬ q ∣ z.num ∧ ¬ q ∣ z.denom := by
    intro q hq
    have hv := h (hosOf q hq)
    rw [← hz', map_div₀] at hv
    by_cases h1 : q ∣ z.num
    · have h2 : ¬ q ∣ z.denom := fun h2 => hq.not_isUnit (hcop.isUnit_of_dvd' h1 h2)
      rw [valuation_eq_one_of_coprime q hq _ h2, div_one] at hv
      exact absurd hv (ne_of_lt (valuation_lt_one_of_dvd q hq _ h1))
    · refine ⟨h1, fun h2 => ?_⟩
      rw [valuation_eq_one_of_coprime q hq _ h1] at hv
      have hlt := valuation_lt_one_of_dvd q hq _ h2
      have hne : (hosOf q hq).valuation (RatFunc ℚ) (algebraMap ℚ[X] (RatFunc ℚ) z.denom) ≠ 0 := by
        rw [Ne, map_eq_zero]; exact hdF
      rw [one_div, inv_eq_one] at hv
      exact absurd hv (ne_of_lt hlt)
  have hunit : ∀ b : ℚ[X], b ≠ 0 → (∀ q : ℚ[X], Irreducible q → ¬ q ∣ b) → IsUnit b := by
    intro b hb hq
    by_contra hnu
    obtain ⟨q, hqi, hqd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hb
    exact hq q hqi hqd
  obtain ⟨c, hc, hcn⟩ := Polynomial.isUnit_iff.1 (hunit _ hn0 fun q hq => (key q hq).1)
  have hden1 : z.denom = 1 :=
    (RatFunc.monic_denom z).eq_one_of_isUnit (hunit _ hd0 fun q hq => (key q hq).2)
  refine ⟨c, hc.ne_zero, ?_⟩
  rw [← hz', hden1, map_one, div_one, ← hcn]
  rfl

end Risch.G5
