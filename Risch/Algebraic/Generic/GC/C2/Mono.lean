import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Risch.Lint.DroppedHyp

/-!
# Generic declarations from `Mono`

The declarations of `Risch.GC.C2.Mono` (ADR 0065 C2, amendment A: A-S4, the fibre algebra is monogenic (the
ideal-theoretic core)) that do not depend on ℚ: no ℚ in their types, and nothing ℚ-located among the declarations
they use. They live here so that the generic layer (layer 2c) can use them without importing ℚ-located modules.
-/

namespace Risch.GC.C2
open Ideal Polynomial
section Filtration
variable {S : Type*} [CommRing S] [IsDedekindDomain S]

/-- `w ∈ P ∖ P²` gives `wʲ ∉ Pʲ⁺¹`. -/
lemma pow_notMem_pow_succ {P : Ideal S} [hP : P.IsPrime] (hP0 : P ≠ ⊥) {w : S} (hw : w ∈ P)
    (hw2 : w ∉ P ^ 2) (j : ℕ) : w ^ j ∉ P ^ (j + 1) := by
  have hdvd : P ∣ Ideal.span {w} := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem P).2 hw)
  obtain ⟨J, hJ⟩ := hdvd
  have hJP : ¬ P ∣ J := by
    rintro ⟨J', rfl⟩
    apply hw2
    have : Ideal.span {w} ≤ P ^ 2 := by rw [hJ, pow_two, ← mul_assoc]; exact Ideal.mul_le_left
    exact (Ideal.span_singleton_le_iff_mem _).1 this
  intro h
  have hle : Ideal.span {w ^ j} ≤ P ^ (j + 1) := (Ideal.span_singleton_le_iff_mem _).2 h
  rw [← Ideal.span_singleton_pow, hJ, mul_pow] at hle
  have hd : P ^ j * P ∣ P ^ j * J ^ j := by rw [← pow_succ]; exact Ideal.dvd_iff_le.2 hle
  have hPj : P ^ j ≠ 0 := pow_ne_zero _ hP0
  have : P ∣ J ^ j := (mul_dvd_mul_iff_left hPj).1 hd
  exact hJP ((Ideal.prime_of_isPrime hP0 hP).dvd_of_dvd_pow this)

end Filtration
end Risch.GC.C2
