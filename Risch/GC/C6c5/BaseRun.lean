import Risch.GC.C6c5.Defs

/-!
# ADR 0065 C6c-5 (part 2): S13 `hbase_runK` and S14 `hbase_runQ` (signed texts, draft v2)

Statements and docstrings verbatim from the signed draft v2 (`~/scratch/adr65/c6c/d5/v2/Draft.lean`, where they sit
in the helpers section; no definition body uses them). Both are `xASearch_spec`'s first conjunct (`baseOKNF` at the
found `x`) read through the `checkFlat` guard: over `Kᵢ` the curve `curveNF C = mapC (algebraMap ℚ (NF P)) C` is
`C.baseChange (NF P)` by definition (`mapC_rat`); over ℚ the composite map is the two maps in turn (`mapC_comp`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c.D5

open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField Polynomial
open Risch.GC.K (DegOnePrime DegOnePrimeSystem degOnePrimeNF)
open Risch.GC.C5c.OverK (redCurveK redDivK)
open Risch.GC.C5c (Kbar genusC)
open Risch.GC.C6c.Ord Risch.GC.C6c.Srch
open scoped Differential Risch

section Helpers

/-! Build helpers (not in the draft): the coefficient maps compose. -/

section Comp

variable {K₁ K₂ K₃ : Type} [Field K₁] [DecidableEq K₁] [Field K₂] [DecidableEq K₂] [Field K₃] [DecidableEq K₃]
  (f : K₁ →+* K₂) (g : K₂ →+* K₃)

theorem pm_comp (a : Poly K₁) : CM.pm (g.comp f) a = CM.pm g (CM.pm f a) := by
  apply CPolynomial.toPoly_injective
  rw [CM.toPoly_pm, CM.toPoly_pm, CM.toPoly_pm, Polynomial.map_map]

theorem LM_comp (u : List (Poly K₁)) : CM.LM (g.comp f) u = CM.LM g (CM.LM f u) := by
  simp only [CM.LM, List.map_map]
  exact List.map_congr_left fun a _ => pm_comp f g a

theorem MM_comp (A : Mat K₁) : CM.MM (g.comp f) A = CM.MM g (CM.MM f A) := by
  simp only [CM.MM, List.map_map]
  exact List.map_congr_left fun a _ => LM_comp f g a

theorem mapC_comp (C : Curve K₁) : CM.mapC (g.comp f) C = CM.mapC g (CM.mapC f C) := by
  simp only [CM.mapC, LM_comp]

theorem mapB_comp (B : OrderBasis K₁) : CM.mapB (g.comp f) B = CM.mapB g (CM.mapB f B) := by
  unfold CM.mapB
  congr 1
  · rw [List.map_map]; exact List.map_congr_left fun a _ => LM_comp f g a
  · exact LM_comp f g _

theorem mapMC_comp (c : MaxCert K₁) : CM.mapMC (g.comp f) c = CM.mapMC g (CM.mapMC f c) := by
  have hM : ∀ l : List (Mat K₁), l.map (CM.MM (g.comp f)) = (l.map (CM.MM f)).map (CM.MM g) := fun l => by
    rw [List.map_map]; exact List.map_congr_left fun a _ => MM_comp f g a
  unfold CM.mapMC
  congr 1 <;> first
    | exact pm_comp f g _ | exact LM_comp f g _ | exact MM_comp f g _ | exact hM _
    | (rw [List.map_map]; exact List.map_congr_left fun a _ => hM a)

end Comp

/-- **C6c-5-S13 `hbase_runK`** (signed in v2; v1's H4, text unchanged). The base point the run finds over
`K′ = NF (flatField f)` passes `baseCheckC` on the curve `C.baseChange (NF P)` mapped by `ι = embOf …`
(`xASearch_spec`, `mapC_rat`; `baseOKNF` states it on `mapC ι (curveNF C)`). **Totality (S3) depends on it:** the
run's base-point guard in `rbFactorC1` (`if hbase : baseCheckC … = true`, DESIGN departure 2) is a run-time
re-check, and this statement says that guard passes on every `SC` input of genus ≥ 1 (at every nonlinear factor
`Kᵢ = NF P` the run reaches, once `checkFlat` has passed). -/
theorem hbase_runK (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] (C : Curve)
    [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n) {B Bi : OrderBasis} {mc mci : MaxCert}
    {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true)
    (hf : C6a.checkFlat (fibFacNF (P := P) C (xASearch (P := P) C hn hl hA))
      (C6a.flattenNF (fibFacNF (P := P) C (xASearch (P := P) C hn hl hA))) = true) :
    haveI := (C6a.checkFlat_sound _ _ hf).1
    baseCheckC (CM.mapC (embOf _ _ hf) (C.baseChange (NF P))) (CM.mapB (embOf _ _ hf) (OrderBasis.bc B))
      (CM.mapMC (embOf _ _ hf) (MaxCert.bc mc)) δ ((xASearch (P := P) C hn hl hA : ℕ) : NF (C6a.flatField _))
      (NF.ofCPoly (C6a.flattenNF (fibFacNF (P := P) C (xASearch (P := P) C hn hl hA))).α)
      (aOfY (CM.mapC (embOf _ _ hf) (C.baseChange (NF P))) (CM.mapB (embOf _ _ hf) (OrderBasis.bc B))
        ((xASearch (P := P) C hn hl hA : ℕ) : NF (C6a.flatField _))
        (NF.ofCPoly (C6a.flattenNF (fibFacNF (P := P) C (xASearch (P := P) C hn hl hA))).α)) = true := by
  have h := (xASearch_spec (P := P) C hn hl hA).1
  unfold baseOKNF at h
  rw [dite_eq_left_of_eq_true (eq_true hf)] at h
  exact h

/-- **C6c-5-S14 `hbase_runQ`** (signed in v2; v1's H4b, text unchanged). The same for ℚ residues: the curve over
ℚ mapped by `ι = embOf … ∘ algebraMap ℚ (NF P)`. **Totality (S3) depends on it:** the run's base-point guard in
`ratBranchC1` (at `P = ℚ(i)`) is a run-time re-check, and this statement says that guard passes on every `SC` input
of genus ≥ 1 whose residues are all rational (once `checkFlat` has passed). -/
theorem hbase_runQ (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] (C : Curve)
    [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n) {B Bi : OrderBasis} {mc mci : MaxCert}
    {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true)
    (hf : C6a.checkFlat (fibFacNF (P := P) C (xASearch (P := P) C hn hl hA))
      (C6a.flattenNF (fibFacNF (P := P) C (xASearch (P := P) C hn hl hA))) = true) :
    haveI := (C6a.checkFlat_sound _ _ hf).1
    baseCheckC (CM.mapC ((embOf _ _ hf).comp (algebraMap ℚ (NF P))) C)
      (CM.mapB ((embOf _ _ hf).comp (algebraMap ℚ (NF P))) B)
      (CM.mapMC ((embOf _ _ hf).comp (algebraMap ℚ (NF P))) mc) δ
      ((xASearch (P := P) C hn hl hA : ℕ) : NF (C6a.flatField _))
      (NF.ofCPoly (C6a.flattenNF (fibFacNF (P := P) C (xASearch (P := P) C hn hl hA))).α)
      (aOfY (CM.mapC ((embOf _ _ hf).comp (algebraMap ℚ (NF P))) C)
        (CM.mapB ((embOf _ _ hf).comp (algebraMap ℚ (NF P))) B)
        ((xASearch (P := P) C hn hl hA : ℕ) : NF (C6a.flatField _))
        (NF.ofCPoly (C6a.flattenNF (fibFacNF (P := P) C (xASearch (P := P) C hn hl hA))).α)) = true := by
  have := (C6a.checkFlat_sound _ _ hf).1
  rw [mapC_comp, mapB_comp, mapMC_comp]
  exact hbase_runK P C hn hl hA hf

end Helpers

end Risch.GC.C6c.D5
