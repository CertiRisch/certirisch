import Risch.GC.C6c.SemSound2

/-!
# ADR 0065 C6c-6, toward S13: the degree gates and `prinOfC = none`, under an elementary integral

* `ratCore` (ℚ): an elementary integral makes the scaled residue divisor `D₁` (`wdiv s (Δ/g)`) of degree `0` (S9:
  `N·g·D₁` is principal, `deg_divOf`); then `degWK s m₁ = 0` (S8) and, at genus `0`, `D₁` is principal (CG-2), so
  `prinOfC` on the lifted support answers (`prinOfC_complete`, `precC_liftSuppC`).
* `rbCore` (`Kᵢ`): the same per coordinate over `Kᵢ` (S10, S8 over `Kᵢ`, the acceptance certificate mapped to `Kᵢ`
  with the same `δ`, so genus `0`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField
open scoped Differential Risch

local instance instFactMonicSS3 (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

section Core

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

/-- From `N•(g•D₁)` principal, `deg D₁ = 0`. -/
lemma deg_zero_of_torsion {K : Type} [Field K] [DecidableEq K] [CharZero K] {C : Curve K}
    [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K}
    {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true) (D₁ : Risch.GC.K.Divisor C) (g N : ℕ) (hg : 0 < g)
    (hN : 1 ≤ N) (a : FF C) (h : Risch.GC.K.PrincipalRel C (N • (g • D₁)) 0 a) : C5c.Divisor.deg C D₁ = 0 := by
  have h1 := deg_zero_of_principalRel hA h
  rw [C5c.deg_nsmul, C5c.deg_nsmul] at h1
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact absurd h2 (by exact_mod_cast (show N ≠ 0 by omega))
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd h3 (by exact_mod_cast (show g ≠ 0 by omega))
  exact h3

/-- **The ℚ branch's core.** -/
theorem ratCore [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) (hrat : C4.resRatC inp.C B mc (remC inp B mc) = true) {m : ℕ}
    {s : Risch.GC.K.WSuppK ℚ (IrrCert × Option ZCert)} {Δ : Mults}
    (hs : C4.resDivC inp.C B mc (remC inp B mc) = some (m, s, Δ))
    (R : AlgReal inp Ck L) (hel : HasElementaryIntegralAnyConstants L R.gVal) :
    ∃ Bs mcs, Risch.GC.K.SuppFacts C4.S inp.C B mc Bs mcs s ∧
      Risch.GC.K.checkMults s (divMults (scaleOf Δ) Δ) = true ∧
      ∃ D₁ : Risch.GC.K.Divisor inp.C, ⇑D₁ = Risch.GC.K.wdivFun inp.C s (divMults (scaleOf Δ) Δ) ∧
        C5c.Divisor.deg inp.C D₁ = 0 := by
  have hB := checkMax_of_accept hA
  obtain ⟨m', s0, mD, Bi', mci', hsome, -, -, -, -, hchk, hcm, -⟩ :=
    C4.resDivC_spec_hermC hB hC.hn hC.hl (gC inp B mc) hd hrat
  have h' : C4.resDivC inp.C B mc (remC inp B mc) = some (m', s0, mD) := hsome
  rw [h'] at hs
  cases hs
  have hsF : Risch.GC.K.SuppFacts C4.S inp.C B mc Bi' mci' s := Risch.GC.K.checkSupp_facts inp.C hchk
  have hm₁ := checkMults_divMults s Δ (scaleOf Δ) hcm
  obtain ⟨D₁, hD₁⟩ := Risch.GC.K.wdiv_exists_of inp.C _ _ _ _ s _ hsF hm₁
  refine ⟨Bi', mci', hsF, hm₁, D₁, hD₁, ?_⟩
  have hD : ⇑(scaleOf Δ • D₁) = Risch.GC.K.wdivFun inp.C s Δ := by
    funext Q
    rw [Finsupp.smul_apply, nsmul_eq_mul, congrFun hD₁ Q, wdivFun_scale_divMults inp.C s Δ Q]
  obtain ⟨N, hN, a, ha⟩ := torsion_of_elementary_CQ hC hA hd hrat h' R hel _ hD
  exact deg_zero_of_torsion hA D₁ _ N (scaleOf_pos Δ) hN a ha

/-- **E2**: under an elementary integral the ℚ degree gate passes. -/
theorem ratGate [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) (hrat : C4.resRatC inp.C B mc (remC inp B mc) = true) {m : ℕ}
    {s : Risch.GC.K.WSuppK ℚ (IrrCert × Option ZCert)} {Δ : Mults}
    (hs : C4.resDivC inp.C B mc (remC inp B mc) = some (m, s, Δ))
    (R : AlgReal inp Ck L) (hel : HasElementaryIntegralAnyConstants L R.gVal) :
    degWK s (divMults (scaleOf Δ) Δ) = 0 := by
  obtain ⟨Bs, mcs, hsF, hm₁, D₁, hD₁, hdeg⟩ := ratCore hC hA hd hrat hs R hel
  rw [← deg_wdiv_eq_degWK C4.S inp.C s hsF _ hm₁ D₁ hD₁, hdeg]

/-- **E3**: under an elementary integral, at genus `0`, `prinOfC` answers on the lifted support. -/
theorem ratPrin [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ}
    (hacc : R2.absIrrDecide inp.C = .accept B mc Bi mci δ) (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hg : C5c.genusC δ = 0) (hd : inp.den ≠ 0) (hrat : C4.resRatC inp.C B mc (remC inp B mc) = true) {m : ℕ}
    {s : Risch.GC.K.WSuppK ℚ (IrrCert × Option ZCert)} {Δ : Mults}
    (hs : C4.resDivC inp.C B mc (remC inp B mc) = some (m, s, Δ))
    (R : AlgReal inp Ck L) (hel : HasElementaryIntegralAnyConstants L R.gVal) :
    (prinOfC inp.C B mc Bi δ (liftSuppC inp.C s (precNC inp.C B Bi δ s (divMults (scaleOf Δ) Δ)))
      (divMults (scaleOf Δ) Δ)).isSome := by
  obtain ⟨Bs, mcs, hsF, hm₁, D₁, hD₁, hdeg⟩ := ratCore hC hA hd hrat hs R hel
  obtain ⟨-, φ, hφ⟩ := C5c.principal_of_genus0 hA hg D₁ hdeg
  obtain ⟨hs', hcm, hw, -⟩ := liftSuppC_spec C4.S inp.C s hsF (precNC inp.C B Bi δ s (divMults (scaleOf Δ) Δ))
  exact prinOfC_complete C4.S inp.C hA (absIrrDecide_one_length inp.C hacc) _ hs' _ (by rw [hcm]; exact hm₁)
    (precC_liftSuppC C4.S inp.C hA s hsF _ hm₁ _ le_rfl) ⟨D₁, φ, by rw [hw]; exact hD₁, hφ⟩

end Core

end Risch.GC.C6c
