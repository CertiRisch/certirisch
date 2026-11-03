import Risch.Monomial.ResidueCriterion

/-!
# Base change of the Rothstein–Trager resultant (ADR 0005 P10a, review M-2)

`implicitDeriv_map`, `monoRTResultant_map`, `monicConstCoeffs_map_iff`: for an injective ring hom
commuting with the derivations.
-/
namespace Risch

open Polynomial
open scoped Differential

variable {k : Type*} [Field k] [Differential k] {K : Type*} [Field K] [Differential K]

local notation "𝒟" η => Differential.implicitDeriv η

/-- `𝒟η` commutes with a differential ring hom on coefficients. -/
theorem implicitDeriv_map (φ : k →+* K) (hD : ∀ x, φ x′ = (φ x)′) (η d : k[X]) :
    ((𝒟 η) d).map φ = (𝒟 (η.map φ)) (d.map φ) := by
  ext m
  rw [coeff_map, coeff_implicitDeriv, coeff_implicitDeriv, map_add, hD, ← coeff_map, ← coeff_map,
    Polynomial.map_mul, derivative_map, coeff_map]

/-- **Base change of the Rothstein–Trager resultant** (P10a, review M-2): `monoRTResultant`
commutes with an injective differential ring hom. -/
theorem monoRTResultant_map [CharZero K] (φ : k →+* K) (hφ : Function.Injective φ)
    (hD : ∀ x, φ x′ = (φ x)′) (η a d : k[X]) :
    (monoRTResultant η a d).map φ = monoRTResultant (η.map φ) (a.map φ) (d.map φ) := by
  set Φ : k[X] →+* K[X] := mapRingHom φ
  have hΦ : Function.Injective Φ := map_injective φ hφ
  have hC : ∀ p : k[X], (p.map C).map Φ = (p.map φ).map C := fun p => by
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    ext c : 1
    simp [Φ]
  have hR : (a.map C - C X * ((𝒟 η) d).map C).map Φ =
      (a.map φ).map C - C X * ((𝒟 (η.map φ)) (d.map φ)).map C := by
    rw [Polynomial.map_sub, Polynomial.map_mul, map_C, hC, hC, implicitDeriv_map φ hD]
    simp [Φ]
  unfold monoRTResultant
  change Φ _ = _
  rw [← resultant_map_map, hC, hR, natDegree_map_eq_of_injective hφ,
    ← natDegree_map_eq_of_injective hΦ (a.map C - C X * ((𝒟 η) d).map C), hR]

/-- **The residue exit's test transfers** (P10a, review M-2): "the monic part has constant
coefficients" is invariant under an injective differential ring hom. -/
theorem monicConstCoeffs_map_iff (φ : k →+* K) (hφ : Function.Injective φ)
    (hD : ∀ x, φ x′ = (φ x)′) (r : k[X]) :
    MonicConstCoeffs (r.map φ) ↔ MonicConstCoeffs r := by
  have h : ∀ i, (r.map φ).coeff i / (r.map φ).leadingCoeff = φ (r.coeff i / r.leadingCoeff) :=
    fun i => by rw [coeff_map, leadingCoeff_map_of_injective hφ, map_div₀]
  refine ⟨fun H i => ?_, fun H i => ?_⟩
  · apply hφ
    rw [hD, ← h, H i, map_zero]
  · rw [h, ← hD, H i, map_zero]

end Risch
