import Risch.AlgC.M4.P7.BaseChP
import Risch.AlgC.M4.P7.TorsionP

/-!
# ADR 0062 P7 (D, E1): the plane torsion theorem with the base point over an extension

`torsion_iff_red_ext` (§2.28.22 E1, signed off §2.28.23): for a class P curve `C` over `ℚ`, a degree-0 divisor `D` over
`ℚ`, and a base point `A` over a finite extension `K'` at a degree-one prime `R'` of `K'` above `p`, the order `N` read
mod `p` decides torsion over `ℚ`. `D` is moved to `C' = curveMap ι C` by `divBCK`; there `torsion_iff_red_P_div`
applies (its reduction is `D`'s, `bc_redDivσP`), and principal divisors transfer both ways (`principal_divBCK`,
`principal_of_baseChangeK`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P7

open Polynomial CompPoly Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K Risch.AlgC.M4 Risch.AlgC.M4.P6
  Risch.AlgC.M2

variable {K' : Type} [Field K'] [DecidableEq K'] [CharZero K'] [FiniteDimensional ℚ K']

/-- **The plane torsion theorem with the base point over `K'`.** -/
theorem torsion_iff_red_ext (D' : DegOnePrimeSystem K') (ι : ℚ →+* K') (C : Curve ℚ)
    [Fact (Irreducible C.toPolyK)] (hC : ClassP C)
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
  have : Fact (Irreducible (curveMap ι C).toPolyK) := ⟨irreducible_curveMap ι C hC⟩
  obtain ⟨hCs, hsq, hsm⟩ := hC
  have hC' := classPShape_curveMap ι C hCs
  have hsq' := topSep_curveMap ι C hsq
  have hsm' := smoothProjP_curveMap ι C ⟨hCs, hsq, hsm⟩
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
  have hbc := bc_redDivσP ι C hK' D' hCs hsq hsm hsm' σ σ' rfl D
  have hredK : LinEqP (curveMap ι C).n (redBivσ σ' (curveMap ι C).toPoly) (N • redDivσP σ' (curveMap ι C) DK) 0 := by
    rw [hbc, ← hredeq]; exact hred
  let Rq : DegOnePrime ℚ := ⟨R'.p, fun c => R'.isInt (ι c), fun c => R'.res (ι c)⟩
  haveI : Fact Rq.p.Prime := ‹Fact R'.p.Prime›
  have hdK : degP (curveMap ι C) DK = 0 := by
    rw [← degK3_redDivσP_eq (curveMap ι C) R' σ' hC' hsq' hsm' DK, hbc,
      degK3_redDivσP_eq C Rq σ hCs hsq hsm D]
    exact hdD
  obtain ⟨b, hb⟩ := (torsion_iff_red_P_div (curveMap ι C) hC' hsq' hsm' R' σ' hR' hp2 hint' hgood' hsepb' xA yA hA
    hxA hyA hsep hchart hdet hfibp DK hdK N hN hredK).2 ⟨k, hk, _, hkK⟩
  rw [← divBCK_nsmul ι C (curveMap ι C) ιF hF hcov] at hb
  exact principal_of_baseChangeK (Algebra.IsAlgebraic.of_finite ℚ ℚ) ι C (curveMap ι C) ⟨rfl, rfl⟩ (N • D) ⟨b, hb⟩

end Risch.AlgC.M4.P7
