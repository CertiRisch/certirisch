import Risch.G5.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Risch.G5.HoloCount
import Mathlib.NumberTheory.PrimesCongruentOne
import Risch.GC.Places.Valuation
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.RingTheory.Discriminant
import Risch.GCInt.Witnessed

/-! Moved verbatim from `Risch.G5.Branch` (debt 21 S4, pure moves): the declarations of that module the generic
`Risch.G5.K` chain reuses, so that the chain does not import a module whose ℚ proofs become wrappers. -/

namespace Risch.G5

open Risch.GC Risch.GCInt Polynomial IsDedekindDomain CompPoly

/-- Uniqueness of the branch: `Uⁿ = Vⁿ`, `U(0) = V(0) ≠ 0` ⟹ `U = V` (characteristic `0`). -/
lemma pow_eq_pow_unique {K : Type*} [Field K] [CharZero K] (n : ℕ) (hn : 1 ≤ n)
    (U V : PowerSeries K) (h : U ^ n = V ^ n)
    (h0 : PowerSeries.constantCoeff U = PowerSeries.constantCoeff V)
    (hne : PowerSeries.constantCoeff U ≠ 0) : U = V := by
  have hg := Commute.geom_sum₂_mul (Commute.all U V) n
  rw [h, sub_self] at hg
  have hc : PowerSeries.constantCoeff (∑ i ∈ Finset.range n, U ^ i * V ^ (n - 1 - i)) ≠ 0 := by
    rw [map_sum]
    simp only [map_mul, map_pow, ← h0]
    rw [Finset.sum_congr rfl fun i hi => by
      rw [← pow_add, show i + (n - 1 - i) = n - 1 by have := Finset.mem_range.1 hi; omega]]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_ne_zero (by exact_mod_cast (show n ≠ 0 by omega)) (pow_ne_zero _ hne)
  have hu : IsUnit (∑ i ∈ Finset.range n, U ^ i * V ^ (n - 1 - i)) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (Ne.isUnit hc)
  exact sub_eq_zero.1 ((hu.mul_right_eq_zero).1 hg)

/-- `k ≤ orderTop s` iff every coefficient below `k` vanishes. -/
lemma le_orderTop_iff {R : Type*} [Zero R] (s : LaurentSeries R) (k : ℤ) :
    (k : WithTop ℤ) ≤ s.orderTop ↔ ∀ i : ℤ, i < k → s.coeff i = 0 := by
  constructor
  · intro h i hi
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast hi) h)
  · intro h
    by_contra hlt
    push Not at hlt
    have hs : s ≠ 0 := by
      intro h0; rw [h0, HahnSeries.orderTop_zero] at hlt; exact absurd hlt (not_lt.2 le_top)
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hs] at hlt
    exact hs (HahnSeries.coeff_order_eq_zero.1 (h _ (by exact_mod_cast hlt)))

lemma le_orderTop_lmap {R S : Type*} [CommRing R] [CommRing S] (ρ : R →+* S) (s : LaurentSeries R)
    (k : ℤ) (h : (k : WithTop ℤ) ≤ s.orderTop) : (k : WithTop ℤ) ≤ (lmap ρ s).orderTop := by
  rw [le_orderTop_iff] at h ⊢
  intro i hi
  rw [lmap_coeff, h i hi, map_zero]

section Spec

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {w : PlaceW}
  {ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ))} {P : Ideal (OC C)}
  (hv : IsPlaceValuation C ε P) {L : Type*} [Field L] (σ : AdjoinRoot (CPolynomial.toPoly w.μ) →+* L)

end Spec

end Risch.G5
