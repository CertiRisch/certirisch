import Risch.GC.Defs
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
/-! ADR 0065 D-C1-2 (signed off 2026-12-13): sanity tests for `AbsIrr` (`Risch/GC/Defs.lean`): it is neither
vacuous nor irreducibility over `ℚ(x)`. -/

namespace Risch.GC
open Polynomial CompPoly

/-- `y² − 2x²`: irreducible over `ℚ(x)`, not over `ℚ̄(x)`. -/
def Cneg : Curve := ⟨2, [pC (-2) * pX ^ 2, 0]⟩

local notation "Qb" => AlgebraicClosure ℚ

lemma Cneg_map : Cneg.toPoly.map (Polynomial.mapRingHom (algebraMap ℚ Qb)) =
    X ^ 2 - Polynomial.C (Polynomial.C (2 : Qb) * X ^ 2) := by
  simp [Cneg, Curve.toPoly, Finset.sum_range_succ, CPolynomial.toPoly_mul, CPolynomial.C_toPoly,
    CPolynomial.X_toPoly, pC, pX, Polynomial.map_pow, Polynomial.map_mul]
  ring_nf

theorem not_absIrr_Cneg : ¬ AbsIrr Cneg := by
  intro h
  unfold AbsIrr at h
  rw [Cneg_map] at h
  obtain ⟨s, hs⟩ := IsAlgClosed.isSquare (2 : Qb)
  set c : Qb[X] := Polynomial.C s * X
  have hfac : (X ^ 2 - Polynomial.C (Polynomial.C (2 : Qb) * X ^ 2) : Qb[X][X]) =
      (X - Polynomial.C c) * (X + Polynomial.C c) := by
    have : Polynomial.C (2 : Qb) * X ^ 2 = c * c := by
      simp only [c, hs, map_mul]; ring
    rw [this, map_mul]; ring
  rw [hfac] at h
  rcases h.isUnit_or_isUnit rfl with hu | hu
  · have := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_X_sub_C] at this; exact one_ne_zero this
  · have := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_X_add_C] at this; exact one_ne_zero this


/-- `y² − x`: absolutely irreducible (Eisenstein at `x` over `ℚ̄[x]`). -/
def Cpos : Curve := ⟨2, [pC (-1) * pX, 0]⟩

lemma Cpos_map : Cpos.toPoly.map (Polynomial.mapRingHom (algebraMap ℚ Qb)) =
    X ^ 2 - Polynomial.C (X : Qb[X]) := by
  simp [Cpos, Curve.toPoly, Finset.sum_range_succ, CPolynomial.toPoly_mul, CPolynomial.C_toPoly,
    CPolynomial.X_toPoly, pC, pX, Polynomial.map_pow, Polynomial.map_mul]
  ring_nf

theorem absIrr_Cpos : AbsIrr Cpos := by
  unfold AbsIrr
  rw [Cpos_map]
  set f : Qb[X][X] := X ^ 2 - Polynomial.C (X : Qb[X]) with hf
  have hmon : f.Monic := by
    simpa [hf] using (monic_X_pow_sub_C (X : Qb[X]) (by norm_num : (2 : ℕ) ≠ 0))
  have hdeg : f.natDegree = 2 := by
    simpa [hf] using natDegree_X_pow_sub_C (n := 2) (r := (X : Qb[X]))
  have hP : (Ideal.span {(X : Qb[X])}).IsPrime :=
    (Ideal.span_singleton_prime (X_ne_zero)).2 prime_X
  have hXnot1 : (1 : Qb[X]) ∉ Ideal.span {(X : Qb[X])} := by
    rw [Ideal.mem_span_singleton]; exact fun h => not_isUnit_X (isUnit_of_dvd_one h)
  apply Polynomial.irreducible_of_eisenstein_criterion hP
  · rw [hmon.leadingCoeff]; exact hXnot1
  · intro n hn
    rw [degree_eq_natDegree hmon.ne_zero, hdeg] at hn
    have hn2 : n < 2 := by exact_mod_cast hn
    interval_cases n
    · simp [hf, Ideal.mem_span_singleton]
    · simp [hf, coeff_X, coeff_C]
  · rw [degree_eq_natDegree hmon.ne_zero, hdeg]; norm_num
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simp only [hf, coeff_sub, coeff_X_pow, coeff_C_zero]
    norm_num
    intro h
    have := natDegree_le_of_dvd h X_ne_zero
    simp at this
  · exact hmon.isPrimitive

#print axioms not_absIrr_Cneg
#print axioms absIrr_Cpos

end Risch.GC
