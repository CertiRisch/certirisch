import Risch.AlgC.M4.P7.TorsExtP

/-!
# ADR 0062 P8-S3: the plane torsion theorem for a divisor over `Kᵢ`, base point over `K' ⊇ Kᵢ`

P7's `torsion_iff_red_ext` with the base field `ℚ` replaced by a number field `K` (the divisor over `K`, the curve
`C_K`, an embedding `ι : K → K'`): `D` moves to `curveMap ι C` by `divBCK`, where `torsion_iff_red_P_div` applies; the
reductions agree (`bc_redDivσP`), and principality transfers both ways (`principal_divBCK`,
`principal_of_baseChangeK`). The same proof, with `K`'s irreducibility and smoothness of `curveMap ι C` as hypotheses.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P8

open Polynomial CompPoly Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K Risch.AlgC.M4 Risch.AlgC.M4.P6
  Risch.AlgC.M2 Risch.AlgC.M4.P7

variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [FiniteDimensional ℚ K]
  [Field K'] [DecidableEq K'] [CharZero K'] [FiniteDimensional ℚ K']

/-- **The plane torsion theorem over `K`, base point over `K'`.** -/
theorem torsion_iff_red_extK (D' : DegOnePrimeSystem K') (ι : K →+* K') (C : Curve K)
    [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (curveMap ι C).toPolyK)] (hC : ClassPShape C)
    (hsq : (topF C.n C.toPoly).Separable)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hsm' : SmoothProjP (curveMap ι C).n
      ((curveMap ι C).toPoly.map (mapRingHom (algebraMap K' (AlgebraicClosure K')))))
    (R' : DegOnePrime K') [Fact R'.p.Prime] (σ' : K' →+* ℚ_[R'.p]) (hR' : R'.Realizes σ') (hp2 : R'.p ≠ 2)
    (hint' : BivIntK R' (curveMap ι C).toPoly)
    (hgood' : SmoothProjP C.n (redBivσ σ' (curveMap ι C).toPoly))
    (hsepb' : (topF C.n (redBivσ σ' (curveMap ι C).toPoly)).Separable)
    (xA yA : K') (hA : evalAt (curveMap ι C).toPoly xA yA = 0) (hxA : pIntK R' xA = true)
    (hyA : pIntK R' yA = true) (hsep : (fibre (curveMap ι C) xA).Separable)
    (hchart : pUnitK R' (evalAt (derivative (curveMap ι C).toPoly) xA yA) = true)
    (hdet : pUnitK R' (detK (taylorP (curveMap ι C) xA yA ((C.n - 1) * (C.n - 2) / 2))) = true)
    (hfibp : ((redBivσ σ' (curveMap ι C).toPoly).map (evalRingHom (Risch.JacK.rd (embσ σ' xA)))).Separable)
    (D : Risch.GC.K.Divisor C) (hdD : degP C D = 0) (N : ℕ) (hN : 1 ≤ N)
    (hred : LinEqP C.n (redBivσ (σ'.comp ι) C.toPoly) (N • redDivσP (σ'.comp ι) C D) 0) :
    (∃ a, Risch.GC.K.PrincipalRel C (N • D) 0 a) ↔ ∃ k : ℕ, 1 ≤ k ∧ ∃ a, Risch.GC.K.PrincipalRel C (k • D) 0 a := by
  classical
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨N, hN, a, ha⟩
  rintro ⟨k, hk, a, ha⟩
  have hK' : Algebra.IsAlgebraic ℚ K' := Algebra.IsAlgebraic.of_finite ℚ K'
  have hC' := classPShape_curveMap ι C hC
  have hsq' := topSep_curveMap ι C hsq
  set σ := σ'.comp ι with hσdef
  obtain ⟨ιF, hx, hy, hc⟩ := exists_bcMapK ι C (curveMap ι C) ⟨rfl, rfl⟩
  have hF : RelMapK ι C (curveMap ι C) ιF := ⟨hx, hy, hc⟩
  have hcov := fun Q' => exists_place_overK hK' ι C (curveMap ι C) ⟨rfl, rfl⟩ ιF hx hy hc Q'
  set DK := divBCK ι C (curveMap ι C) D
  have hkK := principal_divBCK ι C (curveMap ι C) ιF hF hcov (k • D) a ha
  rw [divBCK_nsmul ι C (curveMap ι C) ιF hF hcov] at hkK
  have hredeq : redBivσ σ C.toPoly = redBivσ σ' (curveMap ι C).toPoly := by
    ext i j
    rw [coeff_coeff_redBivσ, coeff_coeff_redBivσ, coeff_coeff_curveMap]
    rfl
  have hbc := bc_redDivσP ι C hK' D' hC hsq hsm hsm' σ σ' rfl D
  have hredK : LinEqP (curveMap ι C).n (redBivσ σ' (curveMap ι C).toPoly) (N • redDivσP σ' (curveMap ι C) DK) 0 := by
    rw [hbc, ← hredeq]; exact hred
  let Rq : DegOnePrime K := ⟨R'.p, fun c => R'.isInt (ι c), fun c => R'.res (ι c)⟩
  haveI : Fact Rq.p.Prime := ‹Fact R'.p.Prime›
  have hdK : degP (curveMap ι C) DK = 0 := by
    rw [← degK3_redDivσP_eq (curveMap ι C) R' σ' hC' hsq' hsm' DK, hbc,
      degK3_redDivσP_eq C Rq σ hC hsq hsm D]
    exact hdD
  obtain ⟨b, hb⟩ := (torsion_iff_red_P_div (curveMap ι C) hC' hsq' hsm' R' σ' hR' hp2 hint' hgood' hsepb' xA yA hA
    hxA hyA hsep hchart hdet hfibp DK hdK N hN hredK).2 ⟨k, hk, _, hkK⟩
  rw [← divBCK_nsmul ι C (curveMap ι C) ιF hF hcov] at hb
  exact principal_of_baseChangeK (Algebra.IsAlgebraic.of_finite ℚ K) ι C (curveMap ι C) ⟨rfl, rfl⟩ (N • D) ⟨b, hb⟩

end Risch.AlgC.M4.P8
