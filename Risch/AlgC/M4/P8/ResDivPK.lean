import Risch.AlgC.M4.P8.SupportPK
import Risch.AlgC.M4.P7.ResDivP
import Risch.AlgC.M3.ResDivNF3Defs

/-!
# ADR 0062 P8-D1 (the residue factors and fields) and P8-D3 `resDivPK` (the residue divisor over `Kᵢ`)

**P8-D1**, as milestone 3's `resPoly3`/`resFactors3`/`resField3` on P4's polynomials: the joined residue polynomial
`resFinP · resInfP`, its monic irreducible factors over `ℚ`, and the field `Kᵢ = ℚ[Z]/(Rᵢ)` of a factor of degree
`≥ 2`.

**P8-D3 `resDivPK`**, as milestone 3's `resDivNFU3'` on P (§2.29.2 step 3):
- the support is `supportPK` (P8-D2, signed);
- the residue at a ℚ-place `w` is P7's reading kept as a polynomial in `z` (`resPolyFinP`, `resPolyInfP`): `e_w·aEvalP`
  (resp. `rhoEvP`) at `(α_w, ys₀_w)`, mod `μ_w`;
- at each `Kᵢ`-place `(w, μₖ)` it is averaged, `Tr(r_w mod μₖ)/deg μₖ` (M3's `avgInfK`), written in `Kᵢ`'s ℚ-basis
  (`crdK`), and scaled to integers by the lcm of the denominators;
- one `Mults` per coordinate `k < deg Rᵢ`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P8

open Polynomial CompPoly Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P6 Risch.AlgC.M4.P7
  Risch.NumField

/-! ## P8-D1 -/

/-- **P8-D1a.** The joined residue polynomial `R(Z)·R∞(Z)`. -/
def resPolyP (inp : AlgInput) : PQ := P4.resFinP inp * P4.resInfP inp

/-- **P8-D1b.** Its monic irreducible factors over `ℚ`. -/
def resFactorsP (inp : AlgInput) : List PQ :=
  (factorQ (resPolyP inp)).map fun fe => CPolynomial.C (fe.1.leadingCoeff)⁻¹ * fe.1

/-- **P8-D1c.** The field of the `i`-th factor (a default field when its degree is `< 2`). -/
def resFieldP (inp : AlgInput) (i : ℕ) : CompPoly.Extension.ExtensionParams ℚ :=
  if h : 2 ≤ ((resFactorsP inp).getD i 0).natDegree then nfParams ((resFactorsP inp).getD i 0) h
  else nfParams (pX ^ 2 + 1) two_le_natDegree_sq_add_one

/-- `Kᵢ`'s modulus is irreducible, from `checkIrrZ` (as M2's `factResField`). -/
lemma factResFieldP (inp : AlgInput) (i : ℕ) (h2 : 2 ≤ ((resFactorsP inp).getD i 0).natDegree)
    (hc : checkIrrZ ((resFactorsP inp).getD i 0) (zcertOf ((resFactorsP inp).getD i 0)) = true) :
    Fact (Irreducible (resFieldP inp i).poly) := by
  have hr : resFieldP inp i = nfParams ((resFactorsP inp).getD i 0) h2 := by
    unfold resFieldP; rw [dite_eq_left_of_eq_true (eq_true h2)]
  rw [hr]; exact fact_irreducible_of_checkIrrZ _ h2 _ hc

/-! ## P8-D3 -/

/-- The residue polynomial at a finite ℚ-place: `e_w·aEvalP(α_w, ys₀_w) mod μ_w`. -/
def resPolyFinP {W : Type} (inp : AlgInput) (w : Risch.GC.K.PlaceWK ℚ W) : PQ :=
  pC (w.e : ℚ) * (evalPtK (aListP inp) w.α (lget w.ys 0)).modByMonic w.μ

/-- The residue polynomial at a place at infinity: `rhoEvP(α_w, ys₀_w) mod μ_w` (`e_w = 1` there). -/
def resPolyInfP {W : Type} (inp : AlgInput) (w : Risch.GC.K.PlaceWK ℚ W) : PQ :=
  (evalPtK (rhoListP inp) w.α (lget w.ys 0)).modByMonic w.μ

/-- **P8-D3 `resDivPK`.** The residue divisor over `Kᵢ = resFieldP inp i`: the scale, the support `supportPK`, and one
`Mults` per coordinate. -/
def resDivPK (F : FactorDeliverable) {W₀ : Type} [Inhabited W₀] (S₀ : IrrCertSystem ℚ W₀) (inp : AlgInput) (i N : ℕ)
    [Fact (Irreducible (resFieldP inp i).poly)] :
    ℕ × Risch.GC.K.WSuppK (NF (resFieldP inp i)) Unit × List Mults :=
  let P := resFieldP inp i
  let Fs := F P
  let dR := ((resFactorsP inp).getD i 0).natDegree
  let s' := supportP F S₀ inp N
  let s := supportPK F P S₀ inp N
  let πI := (b2_facs Fs (mapP s'.inf.π)).headD pXK
  let avg : List (List (NF P)) := s'.fins.flatMap fun z =>
    (b2_facs Fs (mapP z.π)).map fun πj => M3.avgInfK Fs z (z.places.map (resPolyFinP inp)) πj
  let avgI : List (NF P) := M3.avgInfK Fs s'.inf (s'.inf.places.map (resPolyInfP inp)) πI
  let m := M1.denLcmL (((avg.flatten ++ avgI).flatMap fun a => (List.range dR).map (crdK P a)))
  (m, s, (List.range dR).map fun k =>
    ⟨avg.map (·.map fun a => ((m : ℚ) * crdK P a k).num), avgI.map fun a => ((m : ℚ) * crdK P a k).num⟩)

end Risch.AlgC.M4.P8
