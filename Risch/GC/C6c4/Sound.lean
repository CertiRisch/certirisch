import Risch.GC.C6c4.Defs

/-!
# ADR 0065 C6c-4 S1 `primeTestAt_sound` (signed draft v1, `e75550d4…`)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c.Srch

open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Polynomial
open Risch.GC.K (DegOnePrime DegOnePrimeSystem pIntK leftInvPK sgetK)
open Risch.GC.C5b.OverK (discBK checkPtAK checkTubeK checkSepK trMK taylorCK thetaAK)
open Risch.GC.C5c (genusC)
open Risch.GC.C6a (checkYA genericA taylorCKc)
open Risch.GC.C6c.Ord Risch.NumField

local notation "tp" => CPolynomial.toPoly

section Search

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

variable {K' : Type} [Field K'] [DecidableEq K'] [CharZero K'] {W : Type} [Inhabited W]

/-- **C6c-4-S1 `primeTestAt_sound`** (rule 9c: **any** `R′` passing, not only the search's). A passing prime, with
the base point's checks, gives every hypothesis of `torsion_iff_red_C_ext` that concerns the prime and the
witnesses (`hp2`, `hgood`, `hxA`, `ha`, `hD`, `hε`, `hsep`, `hLg` on the spec-level `taylorCK`, through
`taylorCKc_eq`), and C6c-3's gate at `R′ ∘ ι`, realized by `σ′ ∘ ι` (S8), for C6c-3's S11. Not here: `vA`
(`exists_placeAK`), `θO` (`θ`'s element of `O`), `hred′` (C6c-3's S11 and C6c-5's base-change bridge). -/
theorem primeTestAt_sound (ι : K →+* K') (R' : DegOnePrime K') [Fact R'.p.Prime] (σ' : K' →+* ℚ_[R'.p])
    (hR : R'.Realizes σ') (C : Curve K) [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K}
    {δ : List ℤ} (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) [Fact (Irreducible (CM.mapC ι C).toPolyK)]
    (s : Risch.GC.K.WSuppK K W) (m : Mults) (xA yA : K') (a : List K')
    (hbase : baseCheckC (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a = true)
    (h : primeTestAt ι R' C B mc Bi mci δ s m xA yA a = true) :
    R'.p ≠ 2 ∧
      Risch.GC.C6.goodRedCK R' (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) (CM.mapB ι Bi) (CM.mapMC ι mci) δ
        = true ∧
      redGateC (comapF ι R') C B mc Bi mci δ s m = true ∧ (comapF ι R').Realizes (σ'.comp ι) ∧
      checkPtAK C.n (CM.mapMC ι mc) xA a = true ∧ pIntK R' xA = true ∧ (∀ i, pIntK R' (a.getD i 0) = true) ∧
      (discBK C.n (CM.mapMC ι mc)).eval xA ≠ 0 ∧
      checkTubeK R' C.n (CM.mapMC ι mc) xA a (epsC R' C.n (CM.mapMC ι mc) xA a) = true ∧
      checkSepK R' C.n (CM.mapMC ι mc) xA a (epsC R' C.n (CM.mapMC ι mc) xA a)
        (thetaC R' C.n (epsC R' C.n (CM.mapMC ι mc) xA a)) (etaC C.n (epsC R' C.n (CM.mapMC ι mc) xA a)) = true ∧
      leftInvPK R' (leftInvC R' (genusC δ) (taylorCKc (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) xA yA δ
        (genusC δ))) (taylorCK C.n (CM.mapMC ι mc) xA a δ (genusC δ)) (genusC δ) = true := by
  have hA' : Risch.GC.AC.checkAccept (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) (CM.mapB ι Bi) (CM.mapMC ι mci)
      δ = true := by rw [Risch.GC.AC.checkAccept_map]; exact hA
  simp only [baseCheckC, Bool.and_eq_true, bne_iff_ne, ne_eq] at hbase
  obtain ⟨⟨⟨hPA, hy⟩, hg⟩, -⟩ := hbase
  simp only [primeTestAt, witTestAt, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hp2, hgood⟩, hgate⟩, ⟨⟨⟨⟨hxA, ha⟩, hε⟩, hsep⟩, hLg⟩⟩ := h
  have hD := (Risch.GC.C6a.genericA_spec hg).2.1
  rw [← CPolynomial.eval_toPoly] at hD
  refine ⟨hp2, hgood, hgate, comapF_realizes ι R' σ' hR, hPA, hxA, fun i => ?_, hD, hε, hsep, ?_⟩
  · by_cases hi : i < a.length
    · rw [List.getD_eq_getElem _ _ hi]; exact ha _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]
      exact (hR.isInt_iff 0).2 (by simp)
  · have ht := Risch.GC.C6a.taylorCKc_eq hA' xA a hPA yA hy hg (genusC δ)
    rw [show (CM.mapC ι C).n = C.n from rfl] at ht
    rw [← ht]; exact hLg

end Search

end Risch.GC.C6c.Srch
