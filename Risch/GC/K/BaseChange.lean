import Risch.GC.K.Defs
import Risch.G5.IntBasis

/-!
# K0-2b: base change `Curve ℚ → Curve K` and its irreducibility (ADR 0057 A.10, review M-2 (c))

`Curve.baseChange K C` maps a ℚ-curve's coefficients along `ℚ → K` (computable). For G5's curves
`yⁿ = f` with `f` squarefree and nonconstant over ℚ, the base change stays irreducible over `K(x)`:
Eisenstein at any irreducible factor of `f` over `K` (squarefreeness survives in characteristic 0),
then Gauss. This is M1-S1's argument (ADR 0054) over `K`. General curves over `K` need ADR 0052's W4.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC

open Polynomial CompPoly

variable (K : Type) [Field K] [DecidableEq K] [CharZero K]

/-- **K0-B1.** A ℚ-curve over `K`: its coefficients mapped along `ℚ → K`. -/
def Curve.baseChange (C : Curve) : Curve K :=
  ⟨C.n, C.low.map (CPolynomial.mapRingHom (Rat.castHom K))⟩

/-- **K0-B2.** Base change commutes with the Mathlib polynomial. -/
theorem toPoly_baseChange (C : Curve) :
    (C.baseChange K).toPoly = C.toPoly.map (Polynomial.mapRingHom (Rat.castHom K)) := by
  have h0 : (0 : Poly K) = CPolynomial.mapRingHom (Rat.castHom K) 0 := (map_zero _).symm
  simp only [Curve.toPoly, Curve.baseChange, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h0, List.getD_map, CPolynomial.toPoly_mapRingHom]
  rfl

/-- Eisenstein for `Xⁿ − g` over `K[x]` at a prime factor of a squarefree `g`. -/
lemma isEisensteinAt_X_pow_sub' (n : ℕ) (hn : 1 ≤ n) (g q : K[X]) (hq : Prime q) (hqg : q ∣ g)
    (hsq : Squarefree g) :
    (X ^ n - Polynomial.C g : K[X][X]).IsEisensteinAt (Ideal.span {q}) := by
  have hmon : (X ^ n - Polynomial.C g : K[X][X]).Monic := Polynomial.monic_X_pow_sub_C g (by omega)
  have hdeg : (X ^ n - Polynomial.C g : K[X][X]).natDegree = n := Polynomial.natDegree_X_pow_sub_C
  refine ⟨?_, ?_, ?_⟩
  · rw [hmon.leadingCoeff, Ideal.mem_span_singleton]
    exact fun h => hq.not_isUnit (isUnit_of_dvd_one h)
  · intro i hi
    rw [hdeg] at hi
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C, if_neg (by omega)]
    split_ifs with h0
    · rw [zero_sub, Ideal.neg_mem_iff, Ideal.mem_span_singleton]; exact hqg
    · simp
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C, if_neg (by omega),
      if_pos rfl, zero_sub, Ideal.neg_mem_iff, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    intro h
    exact hq.not_isUnit (hsq q (by rwa [← sq]))

/-- **K0-B3.** On G5's curves `yⁿ = f` (`f` squarefree, nonconstant over ℚ) the base change is
irreducible over `K(x)`. -/
theorem irreducible_baseChange_superF (C : Curve) (f : PQ) (hf : G5.superF C = some f)
    (hsq : Squarefree (CPolynomial.toPoly f)) (hdeg : 0 < f.natDegree) :
    Irreducible (C.baseChange K).toPolyK := by
  have hn : 2 ≤ C.n := G5.two_le_n_of_superF hf
  set g := (CPolynomial.toPoly f).map (Rat.castHom K)
  have hpoly : (C.baseChange K).toPoly = X ^ C.n - Polynomial.C g := by
    rw [toPoly_baseChange, G5.toPoly_of_superF C hf]
    simp [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, g]
  have hsqK : Squarefree g := by
    have hsep : (CPolynomial.toPoly f).Separable := PerfectField.separable_iff_squarefree.2 hsq
    exact (hsep.map (f := Rat.castHom K)).squarefree
  have hgdeg : 0 < g.natDegree := by
    rw [Polynomial.natDegree_map, ← CPolynomial.natDegree_toPoly]; exact hdeg
  have hg0 : g ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hgdeg; omega
  have hgu : ¬ IsUnit g := fun hu => by
    rw [Polynomial.natDegree_eq_zero_of_isUnit hu] at hgdeg; omega
  obtain ⟨q, hq, hqg⟩ := WfDvdMonoid.exists_irreducible_factor hgu hg0
  have hmon : (X ^ C.n - Polynomial.C g : K[X][X]).Monic := Polynomial.monic_X_pow_sub_C g (by omega)
  have hirr : Irreducible (X ^ C.n - Polynomial.C g : K[X][X]) :=
    (isEisensteinAt_X_pow_sub' K C.n (by omega) g q hq.prime hqg hsqK).irreducible
      ((Ideal.span_singleton_prime hq.ne_zero).2 hq.prime) hmon.isPrimitive
      (by rw [Polynomial.natDegree_X_pow_sub_C]; omega)
  rw [Curve.toPolyK, hpoly]
  exact (hmon.irreducible_iff_irreducible_map_fraction_map (K := RatFunc K)).1 hirr

end Risch.GC
