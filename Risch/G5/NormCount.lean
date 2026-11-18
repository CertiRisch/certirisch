import Risch.G5.ValPi
import Mathlib.RingTheory.Ideal.Norm.RelNorm

/-!
# ADR 0038 P3d, general part: the norm's order at a prime of `ℚ[x]`

For `a ∈ OC C` nonzero and a nonzero prime `Q` of `ℚ[x]`, the multiplicity of `Q` in `(Nm a)` is
`Σ_{P | (a)} f_P · ord_P a` over the primes `P` of `OC C` above `Q` (`count_intNorm`): `(Nm a) =
relNorm (a)` (`Ideal.relNorm_singleton`), `relNorm` is multiplicative, and `relNorm P = Q^{f_P}`
(`Ideal.relNorm_eq_pow_of_isMaximal`).
-/

namespace Risch.G5

open Risch.GC Polynomial IsDedekindDomain UniqueFactorizationMonoid

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

/-- A Dedekind domain's adic valuation is the multiplicity in the factorization. -/
lemma intValuation_eq_count {R : Type*} [CommRing R] [IsDedekindDomain R] (v : HeightOneSpectrum R)
    {r : R} (hr : r ≠ 0) :
    v.intValuation r =
      WithZero.exp (-(Multiset.count v.asIdeal (normalizedFactors (Ideal.span {r})) : ℤ)) := by
  rw [v.intValuation_if_neg hr,
    Ideal.count_associates_factors_eq (by simpa [Ideal.span_singleton_eq_bot] using hr) v.isPrime
      v.ne_bot]

/-- `relNorm P = (P ∩ ℚ[x])^{f_P}` for a nonzero prime `P` of `OC C`. -/
lemma relNorm_prime (P : Ideal (OC C)) [hP : P.IsPrime] (hP0 : P ≠ ⊥) :
    Ideal.relNorm ℚ[X] P = (P.under ℚ[X]) ^ P.inertiaDeg ℚ[X] := by
  let _ := FractionRing.liftAlgebra ℚ[X] (FractionRing (OC C))
  have : P.IsMaximal := hP.isMaximal hP0
  have : (P.under ℚ[X]).IsMaximal := Ideal.IsMaximal.under ℚ[X] P
  exact Ideal.relNorm_eq_pow_of_isMaximal P (P.under ℚ[X])

lemma under_ne_bot (P : Ideal (OC C)) [P.IsPrime] (hP0 : P ≠ ⊥) : P.under ℚ[X] ≠ ⊥ :=
  Ideal.under_ne_bot ℚ[X] hP0

lemma normalizedFactors_prime_pow {R : Type*} [CommRing R] [IsDedekindDomain R] (Q : Ideal R)
    [hQ : Q.IsPrime] (hQ0 : Q ≠ ⊥) (k : ℕ) : normalizedFactors (Q ^ k) = k • {Q} := by
  rw [normalizedFactors_pow, normalizedFactors_irreducible
    ((Ideal.prime_of_isPrime hQ0 hQ).irreducible), normalize_eq]

/-- The multiplicity of `Q` in the norm of a product of nonzero primes. -/
lemma count_relNorm_prod (Q : Ideal ℚ[X]) :
    ∀ M : Multiset (Ideal (OC C)), (∀ P ∈ M, P.IsPrime ∧ P ≠ ⊥) →
      Multiset.count Q (normalizedFactors ((M.map (Ideal.relNorm ℚ[X])).prod)) =
        (M.map fun P => if P.under ℚ[X] = Q then P.inertiaDeg ℚ[X] else 0).sum := by
  intro M
  induction M using Multiset.induction_on with
  | empty => intro _; simp [-Ideal.one_eq_top]
  | cons P M ih =>
    intro hM
    obtain ⟨hPp, hP0⟩ := hM P (Multiset.mem_cons_self _ _)
    have ih' := ih fun P' hP' => hM P' (Multiset.mem_cons_of_mem hP')
    have hrel0 : Ideal.relNorm ℚ[X] P ≠ 0 := by
      rw [Ne, Ideal.zero_eq_bot, Ideal.relNorm_eq_bot_iff]; exact hP0
    have hprod0 : (M.map (Ideal.relNorm ℚ[X])).prod ≠ 0 := by
      rw [Ne, Multiset.prod_eq_zero_iff, Multiset.mem_map]
      rintro ⟨P', hP', h0⟩
      have := (hM P' (Multiset.mem_cons_of_mem hP')).2
      rw [Ideal.zero_eq_bot, Ideal.relNorm_eq_bot_iff] at h0
      exact this h0
    rw [Multiset.map_cons, Multiset.prod_cons, normalizedFactors_mul hrel0 hprod0,
      Multiset.count_add, ih', Multiset.map_cons, Multiset.sum_cons]
    congr 1
    have := hPp
    have : (P.under ℚ[X]).IsPrime := Ideal.IsPrime.under ℚ[X] P
    rw [relNorm_prime C P hP0, normalizedFactors_prime_pow _ (under_ne_bot C P hP0),
      Multiset.count_nsmul, Multiset.count_singleton]
    split_ifs with h1 h2 h2
    · simp
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl

/-- **The norm's order at `Q`**: `ord_Q (Nm a) = Σ_{P | (a), P ∩ ℚ[x] = Q} f_P · ord_P a`. -/
lemma count_intNorm (a : OC C) (ha : a ≠ 0) (Q : Ideal ℚ[X]) :
    Multiset.count Q (normalizedFactors (Ideal.span {Algebra.intNorm ℚ[X] (OC C) a})) =
      ((normalizedFactors (Ideal.span {a})).map
        fun P => if P.under ℚ[X] = Q then P.inertiaDeg ℚ[X] else 0).sum := by
  have hI : Ideal.span {a} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact ha
  have hprod : (normalizedFactors (Ideal.span {a})).prod = Ideal.span {a} :=
    associated_iff_eq.1 (prod_normalizedFactors hI)
  rw [← Ideal.relNorm_singleton, ← hprod, map_multiset_prod, hprod]
  refine count_relNorm_prod C Q _ fun P hP => ?_
  have hpr := prime_of_normalized_factor P hP
  exact ⟨Ideal.isPrime_of_prime hpr, hpr.ne_zero⟩

end Risch.G5
