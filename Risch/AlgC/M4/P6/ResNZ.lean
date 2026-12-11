import Risch.AlgC.M4.P6.OrdMul
import Risch.AlgC.M4.SmoothIrr
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# ADR 0062 P6 (C, item (e)): a nonzero function has a nonzero norm on P

`irreducible_P`: `F` monic of degree `n` in `y`, class P's shape and smooth, is irreducible in `L[x][y]`
(milestone 4's `factor_trivial_of_smooth`, and monicity for the non-monic factorizations).
`resultant_ne_zero_of_lt`: for `B ≠ 0` with `deg_y B < n`, `Res_y(F, B) ≠ 0` (Gauss's lemma, then Mathlib's
`resultant_eq_zero_iff` over `L(x)`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial Risch.AlgC.M4

variable {L : Type} [Field L] [IsAlgClosed L]

theorem irreducible_P (n : ℕ) (hn : 1 ≤ n) (F : L[X][X]) (hsh : ∀ i j, (F.coeff i).coeff j ≠ 0 → i + j ≤ n)
    (hsm : SmoothProjP n F) (hmon : F.Monic) (hdeg : F.natDegree = n) : Irreducible F := by
  classical
  refine ⟨fun hu => by have := natDegree_eq_zero_of_isUnit hu; omega, fun G H hGH => ?_⟩
  have hlc : G.leadingCoeff * H.leadingCoeff = 1 := by rw [← leadingCoeff_mul, ← hGH, hmon.leadingCoeff]
  set a := G.leadingCoeff
  set b := H.leadingCoeff
  have hG' : (G * Polynomial.C b).Monic := monic_mul_C_of_leadingCoeff_mul_eq_one hlc
  have hH' : (H * Polynomial.C a).Monic :=
    monic_mul_C_of_leadingCoeff_mul_eq_one (by rw [mul_comm]; exact hlc)
  have hCC : Polynomial.C b * Polynomial.C a = 1 := by rw [← map_mul, mul_comm, hlc, map_one]
  have hF' : F = (G * Polynomial.C b) * (H * Polynomial.C a) := by
    rw [hGH]; linear_combination (-(G * H)) * hCC
  rcases factor_trivial_of_smooth F _ _ n hn hsh hsm hG' hH' hF' hdeg with h | h
  · left
    have h1 := eq_one_of_monic_natDegree_zero hG' h
    have hbu : IsUnit b := isUnit_iff_exists_inv.2 ⟨a, by rw [mul_comm]; exact hlc⟩
    have : G = Polynomial.C (↑hbu.unit⁻¹ : L[X]) := by
      have := congrArg (· * Polynomial.C (↑hbu.unit⁻¹ : L[X])) h1
      simp only [one_mul, mul_assoc, ← map_mul, IsUnit.mul_val_inv, map_one, mul_one] at this
      exact this
    rw [this]; exact isUnit_C.2 (Units.isUnit _)
  · right
    have h1 := eq_one_of_monic_natDegree_zero hH' h
    have hau : IsUnit a := isUnit_iff_exists_inv.2 ⟨b, hlc⟩
    have : H = Polynomial.C (↑hau.unit⁻¹ : L[X]) := by
      have := congrArg (· * Polynomial.C (↑hau.unit⁻¹ : L[X])) h1
      simp only [one_mul, mul_assoc, ← map_mul, IsUnit.mul_val_inv, map_one, mul_one] at this
      exact this
    rw [this]; exact isUnit_C.2 (Units.isUnit _)

/-- **A nonzero function of `y`-degree `< n` has a nonzero norm.** -/
theorem resultant_ne_zero_of_lt (n : ℕ) (hn : 1 ≤ n) (F : L[X][X])
    (hsh : ∀ i j, (F.coeff i).coeff j ≠ 0 → i + j ≤ n) (hsm : SmoothProjP n F) (hmon : F.Monic)
    (hdeg : F.natDegree = n) (B : L[X][X]) (hB : B ≠ 0) (hBd : B.natDegree < n) : resultant F B ≠ 0 := by
  classical
  set φ := algebraMap L[X] (FractionRing L[X])
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  have hirr : Irreducible (F.map φ) :=
    (hmon.irreducible_iff_irreducible_map_fraction_map (K := FractionRing L[X])).1
      (irreducible_P n hn F hsh hsm hmon hdeg)
  intro h0
  have hres : resultant (F.map φ) (B.map φ) = 0 := by
    rw [show resultant (F.map φ) (B.map φ) = resultant (F.map φ) (B.map φ) F.natDegree B.natDegree by
      rw [natDegree_map_eq_of_injective hφ, natDegree_map_eq_of_injective hφ], resultant_map_map, h0, map_zero]
  have hnc := (resultant_eq_zero_iff.1 hres).2
  rw [Irreducible.coprime_iff_not_dvd hirr, not_not] at hnc
  have hB' : B.map φ ≠ 0 := fun h => hB (by
    rwa [Polynomial.map_eq_zero_iff hφ] at h)
  have hle := natDegree_le_of_dvd hnc hB'
  rw [natDegree_map_eq_of_injective hφ, natDegree_map_eq_of_injective hφ] at hle
  omega

end Risch.AlgC.M4.P6
