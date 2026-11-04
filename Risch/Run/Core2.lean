import Risch.Run.ProducerSpec
import Risch.Tower.Realization

/-!
# Core 2: a monic divisor of a rational polynomial is rational (ADR 0005 P10c status 7, §2)

`monic_dvd_toK_rat` (signed off; no regularity, P10.9 L-1): the coefficients of a monic divisor in
`Lvl n[z]` of `R ∈ ℚ[z]` are integral over `ℚ` (`integralClosure.mem_lifts_of_monic_of_dvd_map`),
hence algebraic, hence rational (`Lvl.eq_ratCast_of_isAlgebraic`).
-/

namespace Risch.Run

open Polynomial

/-- **Core 2** (Appendix I v2 §2, signed off). -/
theorem monic_dvd_toK_rat (n : ℕ) (R : Poly ℚ) (hR : R ≠ 0) (G : Poly (Lvl n))
    (hG : G.leadingCoeff = 1) (hdvd : G ∣ toK (Lvl n) R) :
    ∃ Gq : Poly ℚ, G = toK (Lvl n) Gq := by
  set r := CompPoly.CPolynomial.toPoly R
  have hr0 : r ≠ 0 := (CompPoly.CPolynomial.toPoly_eq_zero_iff R).not.mpr hR
  set f : ℚ[X] := Polynomial.C r.leadingCoeff⁻¹ * r
  have hf : f.Monic := Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
    (inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hr0))
  have hGm : (CompPoly.CPolynomial.toPoly G).Monic := by
    rw [Monic, ← CompPoly.CPolynomial.leadingCoeff_toPoly]; exact hG
  have hcast : (Rat.castHom (Lvl n)) = algebraMap ℚ (Lvl n) := RingHom.ext_rat _ _
  have hd : CompPoly.CPolynomial.toPoly G ∣ f.map (algebraMap ℚ (Lvl n)) := by
    obtain ⟨c, hc⟩ := hdvd
    have hτ := congrArg CompPoly.CPolynomial.toPoly hc
    rw [toPoly_toK, CompPoly.CPolynomial.toPoly_mul] at hτ
    refine ⟨Polynomial.C (algebraMap ℚ (Lvl n) r.leadingCoeff⁻¹) * CompPoly.CPolynomial.toPoly c, ?_⟩
    rw [Polynomial.map_mul, Polynomial.map_C, ← hcast, hτ]; ring
  have hlift := integralClosure.mem_lifts_of_monic_of_dvd_map (Lvl n) hf hGm hd
  -- every coefficient is rational
  have hcoeff : ∀ i, ∃ q : ℚ, (CompPoly.CPolynomial.toPoly G).coeff i = (q : Lvl n) := fun i => by
    obtain ⟨p, hp⟩ := (lifts_iff_coeff_lifts _).mp hlift i
    exact Lvl.eq_ratCast_of_isAlgebraic n _ (hp ▸ (p.2.isAlgebraic))
  have hl : CompPoly.CPolynomial.toPoly G ∈ Polynomial.lifts (Rat.castHom (Lvl n)) :=
    (lifts_iff_coeff_lifts _).mpr fun i => by
      obtain ⟨q, hq⟩ := hcoeff i
      exact ⟨q, by rw [hq]; rfl⟩
  obtain ⟨p, hp⟩ := Polynomial.mem_lifts _ |>.mp hl
  refine ⟨(CompPoly.CPolynomial.ringEquiv (R := ℚ)).symm p, CompPoly.CPolynomial.toPoly_injective ?_⟩
  rw [toPoly_toK]
  have : CompPoly.CPolynomial.toPoly ((CompPoly.CPolynomial.ringEquiv (R := ℚ)).symm p) = p := by
    rw [← CompPoly.CPolynomial.ringEquiv_apply, RingEquiv.apply_symm_apply]
  rw [this, hp]

end Risch.Run
