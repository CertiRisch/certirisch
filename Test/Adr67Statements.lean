import Risch.Analytic.BranchGerm
import Risch.Analytic.BranchSuper
import Risch.Analytic.BranchPlane

/-!
# ADR 0067's signed-off statements (stage A8-R), machine-checked against the repository

The definitions D-Br (`CurveBranch`, with `curveEval`) and D-GR (`germReal`, with `branchField` and
`branchDiff`), signed off by the lead 2026-12-14 (ADR 0067 §14), and A8-R's statements. **Body pins**
for `curveEval`, `CurveBranch`, `branchField`, `branchDiff`, `germReal`'s data fields `x` and `y` (its other
fields are propositions, so these fix it), and the example data `C3`, `inpN`, `inpI`, `Y3`, `Csq`, so a
changed body fails to compile even when its type is unchanged. Each statement copy is the library
text, proved by the repository lemma of the same name, plus `type_of% copy = type_of% repo := rfl`
and `#same_binders copy repo` (as ADR 0050's check). Negative controls, and the check that the path
tests' statements are in `Test/Adr67.lean`: `scripts/test_adr67_statements.py`. Docstrings are not
compared.

**Stage A8-G** (the germ reading; ADR 0067 §15, signed off 2026-12-14): body pins for `germOf`, `gGerm`,
D-LB `AlgLogBranches`, `algAntiGerm` and D-GH `GermHolds` (one per constructor), and the statements
`germ_holds`, `integrateM1_mu`, `germ_M1`..`germ_M4`, checked the same way.

**Stage A8-B** (branches of `yⁿ = T`; ADR 0067 §17, signed off 2026-12-14): a body pin for `polyFn`, and the
statements of `Risch/Analytic/BranchSuper.lean`, checked the same way.

**Stage A8-B′** (branches on plane curves; ADR 0067 §20.9, signed off 2026-12-15): body pins for D-FB `fibreC` and
D-BA `BranchAlong`, and the statements A8-B′-P, -Pn, -R, -J with the helpers `curveBranch_of_eventually`,
`curveBranch_of_along`, checked the same way.
-/

open Lean Elab Command in
/-- Fail unless two constants have the same leading binders: count, kinds, and names (instance
binders' names excepted). -/
elab "#same_binders " a:ident b:ident : command => do
  let sig (id : Ident) : CommandElabM (List String) := do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let ci ← getConstInfo n
    let rec go (e : Expr) (acc : List String) : List String :=
      match e with
      | .forallE nm _ body bi =>
        let k := match bi with
          | .default => s!"({nm})" | .implicit => "{" ++ toString nm ++ "}"
          | .strictImplicit => s!"⦃{nm}⦄" | .instImplicit => "[inst]"
        go body (acc ++ [k])
      | _ => acc
    return go ci.type []
  let sa ← sig a
  let sb ← sig b
  unless sa == sb do
    throwError "binders differ:\n  {a}: {sa}\n  {b}: {sb}"

set_option linter.unusedVariables false

noncomputable section

namespace Adr67Check

open Polynomial
open Risch Risch.Analytic Risch.Analytic.A8 Risch.AlgC Risch.GC
open scoped Differential

-- D-Br: `curveEval`, `CurveBranch`
example (z₀ : ℂ) (C : Curve) (Y : M z₀) :
    curveEval z₀ C Y = C.toPoly.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ (M z₀)) (X z₀)) Y := rfl
example (z₀ : ℂ) (inp : AlgInput) (Y : M z₀) : CurveBranch z₀ inp Y = (curveEval z₀ inp.C Y = 0) := rfl
-- D-GR: `branchField`, `branchDiff`, `germReal`
example (z₀ : ℂ) (Y : M z₀) :
    branchField z₀ Y = IntermediateField.adjoin ℂ (Set.range ![X z₀, Y]) := rfl
example (z₀ : ℂ) (inp : AlgInput) (Y : M z₀) (hY : CurveBranch z₀ inp Y) :
    branchDiff z₀ hY = restrictDifferential _ (branch_closed z₀ hY) := rfl
example (z₀ : ℂ) (inp : AlgInput) (Y : M z₀) (hY : CurveBranch z₀ inp Y) :
    letI := branchDiff z₀ hY
    (germReal z₀ inp Y hY).x = ⟨X z₀, X_mem_branch z₀ Y⟩ := rfl
example (z₀ : ℂ) (inp : AlgInput) (Y : M z₀) (hY : CurveBranch z₀ inp Y) :
    letI := branchDiff z₀ hY
    (germReal z₀ inp Y hY).y = ⟨Y, Y_mem_branch z₀ Y⟩ := rfl
-- the example data
example : C3 = ⟨2, [ofList [-1, 0, 0, -1], 0]⟩ := rfl
example : inpN = ⟨C3, [0, 1], ofList [1, 0, 0, 1]⟩ := rfl
example : inpI = ⟨C3, [0, ofList [0, 0, 3]], ofList [2, 0, 0, 2]⟩ := rfl
example : Y3 = mk (0 : ℂ) (fun z => Complex.exp (Complex.log (1 + z ^ 3) / 2)) y3_analytic.meromorphicAt := rfl
example : Csq = ⟨2, [ofList [0, -1], 0]⟩ := rfl

-- X_mem_branch
theorem X_mem_branch (z₀ : ℂ) (Y : M z₀) : X z₀ ∈ branchField z₀ Y :=
  @_root_.Risch.Analytic.A8.X_mem_branch z₀ Y
example : type_of% @X_mem_branch = type_of% @_root_.Risch.Analytic.A8.X_mem_branch := rfl
#same_binders X_mem_branch _root_.Risch.Analytic.A8.X_mem_branch

-- Y_mem_branch
theorem Y_mem_branch (z₀ : ℂ) (Y : M z₀) : Y ∈ branchField z₀ Y :=
  @_root_.Risch.Analytic.A8.Y_mem_branch z₀ Y
example : type_of% @Y_mem_branch = type_of% @_root_.Risch.Analytic.A8.Y_mem_branch := rfl
#same_binders Y_mem_branch _root_.Risch.Analytic.A8.Y_mem_branch

-- isIntegral_branch
theorem isIntegral_branch (z₀ : ℂ) {inp : AlgInput} {Y : M z₀} (hY : CurveBranch z₀ inp Y) :
    IsIntegral (ratZ z₀) Y :=
  @_root_.Risch.Analytic.A8.isIntegral_branch z₀ inp Y hY
example : type_of% @isIntegral_branch = type_of% @_root_.Risch.Analytic.A8.isIntegral_branch := rfl
#same_binders isIntegral_branch _root_.Risch.Analytic.A8.isIntegral_branch

-- deriv_branch_mem
theorem deriv_branch_mem (z₀ : ℂ) {inp : AlgInput} {Y : M z₀} (hY : CurveBranch z₀ inp Y) :
    Y′ ∈ branchField z₀ Y :=
  @_root_.Risch.Analytic.A8.deriv_branch_mem z₀ inp Y hY
example : type_of% @deriv_branch_mem = type_of% @_root_.Risch.Analytic.A8.deriv_branch_mem := rfl
#same_binders deriv_branch_mem _root_.Risch.Analytic.A8.deriv_branch_mem

-- branch_closed
theorem branch_closed (z₀ : ℂ) {inp : AlgInput} {Y : M z₀} (hY : CurveBranch z₀ inp Y) :
    ∀ x ∈ branchField z₀ Y, x′ ∈ branchField z₀ Y :=
  @_root_.Risch.Analytic.A8.branch_closed z₀ inp Y hY
example : type_of% @branch_closed = type_of% @_root_.Risch.Analytic.A8.branch_closed := rfl
#same_binders branch_closed _root_.Risch.Analytic.A8.branch_closed

-- germReal_constants
theorem germReal_constants (z₀ : ℂ) (inp : AlgInput) (Y : M z₀) (hY : CurveBranch z₀ inp Y) :
    letI := branchDiff z₀ hY
    ∀ w : branchField z₀ Y, w′ = 0 → w ∈ (algebraMap ℂ (branchField z₀ Y)).range :=
  @_root_.Risch.Analytic.A8.germReal_constants z₀ inp Y hY
example : type_of% @germReal_constants = type_of% @_root_.Risch.Analytic.A8.germReal_constants := rfl
#same_binders germReal_constants _root_.Risch.Analytic.A8.germReal_constants

-- germReal_gen
theorem germReal_gen (z₀ : ℂ) (inp : AlgInput) (Y : M z₀) (hY : CurveBranch z₀ inp Y) :
    letI := branchDiff z₀ hY
    IntermediateField.adjoin ℂ {(germReal z₀ inp Y hY).x, (germReal z₀ inp Y hY).y} = ⊤ :=
  @_root_.Risch.Analytic.A8.germReal_gen z₀ inp Y hY
example : type_of% @germReal_gen = type_of% @_root_.Risch.Analytic.A8.germReal_gen := rfl
#same_binders germReal_gen _root_.Risch.Analytic.A8.germReal_gen

-- curveEval_C3
theorem curveEval_C3 (z₀ : ℂ) (Y : M z₀) : curveEval z₀ C3 Y = Y ^ 2 - (1 + X z₀ ^ 3) :=
  @_root_.Risch.Analytic.A8.curveEval_C3 z₀ Y
example : type_of% @curveEval_C3 = type_of% @_root_.Risch.Analytic.A8.curveEval_C3 := rfl
#same_binders curveEval_C3 _root_.Risch.Analytic.A8.curveEval_C3

-- Y3_branch
theorem Y3_branch (inp : AlgInput) (hC : inp.C = C3) : CurveBranch (0 : ℂ) inp Y3 :=
  @_root_.Risch.Analytic.A8.Y3_branch inp hC
example : type_of% @Y3_branch = type_of% @_root_.Risch.Analytic.A8.Y3_branch := rfl
#same_binders Y3_branch _root_.Risch.Analytic.A8.Y3_branch

-- realization_exists
theorem realization_exists (inp : AlgInput) (hC : inp.C = C3) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra ℂ L) (_ : CharZero L),
      Nonempty (AlgReal inp ℂ L) :=
  @_root_.Risch.Analytic.A8.realization_exists inp hC
example : type_of% @realization_exists = type_of% @_root_.Risch.Analytic.A8.realization_exists := rfl
#same_binders realization_exists _root_.Risch.Analytic.A8.realization_exists

-- sound_M1
theorem sound_M1 (inp : AlgInput) (hC : inp.C = C3) :
    letI := branchDiff (0 : ℂ) (Y3_branch inp hC)
    (Risch.AlgC.M1.integrateM1 inp).Holds (germReal (0 : ℂ) inp Y3 (Y3_branch inp hC)) :=
  @_root_.Risch.Analytic.A8.sound_M1 inp hC
example : type_of% @sound_M1 = type_of% @_root_.Risch.Analytic.A8.sound_M1 := rfl
#same_binders sound_M1 _root_.Risch.Analytic.A8.sound_M1

-- sound_M2
theorem sound_M2 (inp : AlgInput) (hC : inp.C = C3) :
    letI := branchDiff (0 : ℂ) (Y3_branch inp hC)
    (Risch.AlgC.M2.integrateM2 inp).Holds (germReal (0 : ℂ) inp Y3 (Y3_branch inp hC)) :=
  @_root_.Risch.Analytic.A8.sound_M2 inp hC
example : type_of% @sound_M2 = type_of% @_root_.Risch.Analytic.A8.sound_M2 := rfl
#same_binders sound_M2 _root_.Risch.Analytic.A8.sound_M2

-- sound_M3
theorem sound_M3 (inp : AlgInput) (hC : inp.C = C3) :
    letI := branchDiff (0 : ℂ) (Y3_branch inp hC)
    (Risch.AlgC.M3.integrateM3 inp).Holds (germReal (0 : ℂ) inp Y3 (Y3_branch inp hC)) :=
  @_root_.Risch.Analytic.A8.sound_M3 inp hC
example : type_of% @sound_M3 = type_of% @_root_.Risch.Analytic.A8.sound_M3 := rfl
#same_binders sound_M3 _root_.Risch.Analytic.A8.sound_M3

-- sound_M4
theorem sound_M4 (inp : AlgInput) (hC : inp.C = C3) :
    letI := branchDiff (0 : ℂ) (Y3_branch inp hC)
    (Risch.AlgC.M4.P8.integrateM4 inp).Holds (germReal (0 : ℂ) inp Y3 (Y3_branch inp hC)) :=
  @_root_.Risch.Analytic.A8.sound_M4 inp hC
example : type_of% @sound_M4 = type_of% @_root_.Risch.Analytic.A8.sound_M4 := rfl
#same_binders sound_M4 _root_.Risch.Analytic.A8.sound_M4

-- no_branch_sq
theorem no_branch_sq (inp : AlgInput) (hC : inp.C = Csq) (Y : M (0 : ℂ)) :
    ¬ CurveBranch (0 : ℂ) inp Y :=
  @_root_.Risch.Analytic.A8.no_branch_sq inp hC Y
example : type_of% @no_branch_sq = type_of% @_root_.Risch.Analytic.A8.no_branch_sq := rfl
#same_binders no_branch_sq _root_.Risch.Analytic.A8.no_branch_sq


section A8G

open Risch.AlgC.M2 Risch.GCInt

-- D-GH's parts: `germOf`, `gGerm`
example {z₀ : ℂ} {inp : AlgInput} {Y : M z₀} (hY : CurveBranch z₀ inp Y) (ρ : ℂ) (e : AElt) :
    germOf hY ρ e = (letI := branchDiff z₀ hY; ((germReal z₀ inp Y hY).eval ρ e : M z₀)) := rfl
example {z₀ : ℂ} {inp : AlgInput} {Y : M z₀} (hY : CurveBranch z₀ inp Y) :
    gGerm hY = (letI := branchDiff z₀ hY; ((germReal z₀ inp Y hY).gVal : M z₀)) := rfl
-- D-LB: `AlgLogBranches`
example {z₀ : ℂ} {inp : AlgInput} {Y : M z₀} (hY : CurveBranch z₀ inp Y) (a : AlgAntider2) (ℓ : PQ × List (PQ × AElt) → ℂ → PQ × AElt → M z₀) :
    AlgLogBranches hY a ℓ = ∀ b ∈ a.blocks, ∀ ρ ∈ rootsZ ℂ b.1, ∀ cu ∈ b.2,
      ℓ b ρ cu ∈ AnG z₀ ∧ expAn z₀ (ℓ b ρ cu) = germOf hY ρ cu.2 := rfl
-- `algAntiGerm`
example {z₀ : ℂ} {inp : AlgInput} {Y : M z₀} (hY : CurveBranch z₀ inp Y) (a : AlgAntider2) (ℓ : PQ × List (PQ × AElt) → ℂ → PQ × AElt → M z₀) :
    algAntiGerm hY a ℓ = germOf hY 0 a.v + (a.blocks.map fun b => ∑ ρ ∈ rootsZ ℂ b.1,
      (b.2.map fun cu => algebraMap ℂ (M z₀) (Risch.AlgC.cval ρ cu.1) * ℓ b ρ cu).sum).sum := rfl
-- D-GH: `GermHolds`
example {z₀ : ℂ} {inp : AlgInput} {Y : M z₀} (hY : CurveBranch z₀ inp Y) (a : AlgAntider2) :
    GermHolds hY (.integral a) = ∀ ℓ, AlgLogBranches hY a ℓ → (algAntiGerm hY a ℓ)′ = gGerm hY := rfl
example {z₀ : ℂ} {inp : AlgInput} {Y : M z₀} (hY : CurveBranch z₀ inp Y) :
    GermHolds hY (.notElementary : AlgResult2 inp) = ¬ ∃ G : M z₀, IsElementaryGerm z₀ G ∧ G′ = gGerm hY := rfl
example {z₀ : ℂ} {inp : AlgInput} {Y : M z₀} (hY : CurveBranch z₀ inp Y) (w : AlgRefuse) : GermHolds hY (.refused w : AlgResult2 inp) = True := rfl

-- germ_holds
theorem germ_holds {z₀ : ℂ} {inp : AlgInput} {Y : M z₀} (hY : CurveBranch z₀ inp Y) (r : AlgResult2 inp)
    (h : ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
      [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L), r.Holds R) :
    GermHolds hY r :=
  @_root_.Risch.Analytic.A8.germ_holds z₀ inp Y hY r h
example : type_of% @germ_holds = type_of% @_root_.Risch.Analytic.A8.germ_holds := rfl
#same_binders germ_holds _root_.Risch.Analytic.A8.germ_holds

-- integrateM1_mu
theorem integrateM1_mu {inp : AlgInput} {a : AlgAntider}
    (h : Risch.AlgC.M1.integrateM1 inp = .integral a) : a.μ = pX :=
  @_root_.Risch.Analytic.A8.integrateM1_mu inp a h
example : type_of% @integrateM1_mu = type_of% @_root_.Risch.Analytic.A8.integrateM1_mu := rfl
#same_binders integrateM1_mu _root_.Risch.Analytic.A8.integrateM1_mu

-- germ_M1
theorem germ_M1 {z₀ : ℂ} {inp : AlgInput} {Y : M z₀} (hY : CurveBranch z₀ inp Y) :
    GermHolds hY (toR2 (Risch.AlgC.M1.integrateM1 inp)) :=
  @_root_.Risch.Analytic.A8.germ_M1 z₀ inp Y hY
example : type_of% @germ_M1 = type_of% @_root_.Risch.Analytic.A8.germ_M1 := rfl
#same_binders germ_M1 _root_.Risch.Analytic.A8.germ_M1

-- germ_M2
theorem germ_M2 {z₀ : ℂ} {inp : AlgInput} {Y : M z₀} (hY : CurveBranch z₀ inp Y) :
    GermHolds hY (integrateM2 inp) :=
  @_root_.Risch.Analytic.A8.germ_M2 z₀ inp Y hY
example : type_of% @germ_M2 = type_of% @_root_.Risch.Analytic.A8.germ_M2 := rfl
#same_binders germ_M2 _root_.Risch.Analytic.A8.germ_M2

-- germ_M3
theorem germ_M3 {z₀ : ℂ} {inp : AlgInput} {Y : M z₀} (hY : CurveBranch z₀ inp Y) :
    GermHolds hY (Risch.AlgC.M3.integrateM3 inp) :=
  @_root_.Risch.Analytic.A8.germ_M3 z₀ inp Y hY
example : type_of% @germ_M3 = type_of% @_root_.Risch.Analytic.A8.germ_M3 := rfl
#same_binders germ_M3 _root_.Risch.Analytic.A8.germ_M3

-- germ_M4
theorem germ_M4 {z₀ : ℂ} {inp : AlgInput} {Y : M z₀} (hY : CurveBranch z₀ inp Y) :
    GermHolds hY (Risch.AlgC.M4.P8.integrateM4 inp) :=
  @_root_.Risch.Analytic.A8.germ_M4 z₀ inp Y hY
example : type_of% @germ_M4 = type_of% @_root_.Risch.Analytic.A8.germ_M4 := rfl
#same_binders germ_M4 _root_.Risch.Analytic.A8.germ_M4

end A8G

section A8B

-- D-B: `polyFn`
example (S : PQ) (z : ℂ) : polyFn S z = ((CompPoly.CPolynomial.toPoly S).map (algebraMap ℚ ℂ)).eval z := rfl

-- mk_polyFn
theorem mk_polyFn (z₀ : ℂ) (S : PQ) :
    mk z₀ (polyFn S) (polyFn_analytic S z₀).meromorphicAt =
      (CompPoly.CPolynomial.toPoly S).eval₂ (algebraMap ℚ (M z₀)) (X z₀) :=
  @_root_.Risch.Analytic.A8.mk_polyFn z₀ S
example : type_of% @mk_polyFn = type_of% @_root_.Risch.Analytic.A8.mk_polyFn := rfl
#same_binders mk_polyFn _root_.Risch.Analytic.A8.mk_polyFn

-- curveEval_superF
theorem curveEval_superF (z₀ : ℂ) {C : Curve} {T : PQ} (hT : Risch.G5.superF C = some T) (Y : M z₀) :
    curveEval z₀ C Y = Y ^ C.n - mk z₀ (polyFn T) (polyFn_analytic T z₀).meromorphicAt :=
  @_root_.Risch.Analytic.A8.curveEval_superF z₀ C T hT Y
example : type_of% @curveEval_superF = type_of% @_root_.Risch.Analytic.A8.curveEval_superF := rfl
#same_binders curveEval_superF _root_.Risch.Analytic.A8.curveEval_superF

-- superF_branch
theorem superF_branch (z₀ : ℂ) {inp : AlgInput} {T : PQ} (hT : Risch.G5.superF inp.C = some T) (hT0 : polyFn T z₀ ≠ 0) :
    ∃ Y : M z₀, CurveBranch z₀ inp Y :=
  @_root_.Risch.Analytic.A8.superF_branch z₀ inp T hT hT0
example : type_of% @superF_branch = type_of% @_root_.Risch.Analytic.A8.superF_branch := rfl
#same_binders superF_branch _root_.Risch.Analytic.A8.superF_branch

-- superF_branches
theorem superF_branches (z₀ : ℂ) {inp : AlgInput} {T : PQ} (hT : Risch.G5.superF inp.C = some T) (hT0 : polyFn T z₀ ≠ 0)
    {Y : M z₀} (hY : CurveBranch z₀ inp Y) (W : M z₀) :
    Y ≠ 0 ∧ (CurveBranch z₀ inp W ↔ ∃ ω : ℂ, ω ^ inp.C.n = 1 ∧ W = algebraMap ℂ (M z₀) ω * Y) :=
  @_root_.Risch.Analytic.A8.superF_branches z₀ inp T hT hT0 Y hY W
example : type_of% @superF_branches = type_of% @_root_.Risch.Analytic.A8.superF_branches := rfl
#same_binders superF_branches _root_.Risch.Analytic.A8.superF_branches

-- realization_superF
theorem realization_superF (z₀ : ℂ) {inp : AlgInput} {T : PQ} (hT : Risch.G5.superF inp.C = some T)
    (hT0 : polyFn T z₀ ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra ℂ L) (_ : CharZero L),
      Nonempty (AlgReal inp ℂ L) :=
  @_root_.Risch.Analytic.A8.realization_superF z₀ inp T hT hT0
example : type_of% @realization_superF = type_of% @_root_.Risch.Analytic.A8.realization_superF := rfl
#same_binders realization_superF _root_.Risch.Analytic.A8.realization_superF

-- exists_polyFn_ne
theorem exists_polyFn_ne (T : PQ) (hT : CompPoly.CPolynomial.toPoly T ≠ 0) : ∃ z₀ : ℂ, polyFn T z₀ ≠ 0 :=
  @_root_.Risch.Analytic.A8.exists_polyFn_ne T hT
example : type_of% @exists_polyFn_ne = type_of% @_root_.Risch.Analytic.A8.exists_polyFn_ne := rfl
#same_binders exists_polyFn_ne _root_.Risch.Analytic.A8.exists_polyFn_ne

-- realization_superF'
theorem realization_superF' {inp : AlgInput} {T : PQ} (hT : Risch.G5.superF inp.C = some T)
    (hT0 : CompPoly.CPolynomial.toPoly T ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra ℂ L) (_ : CharZero L),
      Nonempty (AlgReal inp ℂ L) :=
  @_root_.Risch.Analytic.A8.realization_superF' inp T hT hT0
example : type_of% @realization_superF' = type_of% @_root_.Risch.Analytic.A8.realization_superF' := rfl
#same_binders realization_superF' _root_.Risch.Analytic.A8.realization_superF'

-- realization_superM1
theorem realization_superM1 (inp : AlgInput) (h : Risch.AlgC.M1.superM1 inp.C = true) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra ℂ L) (_ : CharZero L),
      Nonempty (AlgReal inp ℂ L) :=
  @_root_.Risch.Analytic.A8.realization_superM1 inp h
example : type_of% @realization_superM1 = type_of% @_root_.Risch.Analytic.A8.realization_superM1 := rfl
#same_binders realization_superM1 _root_.Risch.Analytic.A8.realization_superM1

-- realization_S3
theorem realization_S3 (inp : AlgInput) (h : Risch.AlgC.M3.S3 inp) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra ℂ L) (_ : CharZero L),
      Nonempty (AlgReal inp ℂ L) :=
  @_root_.Risch.Analytic.A8.realization_S3 inp h
example : type_of% @realization_S3 = type_of% @_root_.Risch.Analytic.A8.realization_S3 := rfl
#same_binders realization_S3 _root_.Risch.Analytic.A8.realization_S3

end A8B

section A8Bp

-- D-FB: `fibreC`
example (C : Curve) (z : ℂ) : fibreC C z = C.toPoly.map (Polynomial.eval₂RingHom (algebraMap ℚ ℂ) z) := rfl
-- D-BA: `BranchAlong`
example (C : Curve) (J : Set ℝ) (Y : ℂ → ℂ) : BranchAlong C J Y =
    ∀ t ∈ J, AnalyticAt ℂ Y t ∧ ∀ᶠ z in nhds (t : ℂ), (fibreC C z).eval (Y z) = 0 := rfl

-- curveBranch_of_eventually
theorem curveBranch_of_eventually (z₀ : ℂ) {inp : AlgInput} {Y : ℂ → ℂ} (hY : AnalyticAt ℂ Y z₀)
    (h : ∀ᶠ z in nhds z₀, (fibreC inp.C z).eval (Y z) = 0) :
    CurveBranch z₀ inp (mk z₀ Y hY.meromorphicAt) :=
  @_root_.Risch.Analytic.A8.curveBranch_of_eventually z₀ inp Y hY h
example : type_of% @curveBranch_of_eventually = type_of% @_root_.Risch.Analytic.A8.curveBranch_of_eventually := rfl
#same_binders curveBranch_of_eventually _root_.Risch.Analytic.A8.curveBranch_of_eventually

-- branch_of_simple_root
theorem branch_of_simple_root (z₀ : ℂ) (inp : AlgInput) {c : ℂ} (hc : (fibreC inp.C z₀).IsRoot c)
    (hs : (derivative (fibreC inp.C z₀)).eval c ≠ 0) :
    ∃ Y : ℂ → ℂ, ∃ hY : AnalyticAt ℂ Y z₀, Y z₀ = c ∧
      (∀ᶠ z in nhds z₀, (fibreC inp.C z).eval (Y z) = 0) ∧ CurveBranch z₀ inp (mk z₀ Y hY.meromorphicAt) :=
  @_root_.Risch.Analytic.A8.branch_of_simple_root z₀ inp c hc hs
example : type_of% @branch_of_simple_root = type_of% @_root_.Risch.Analytic.A8.branch_of_simple_root := rfl
#same_binders branch_of_simple_root _root_.Risch.Analytic.A8.branch_of_simple_root

-- branches_of_separable
theorem branches_of_separable (z₀ : ℂ) (inp : AlgInput) (hv : inp.C.Valid = true)
    (hsep : (fibreC inp.C z₀).Separable) :
    ∃ Ys : Fin inp.C.n → M z₀, Function.Injective Ys ∧ (∀ i, CurveBranch z₀ inp (Ys i)) ∧
      ∀ W : M z₀, CurveBranch z₀ inp W → ∃ i, W = Ys i :=
  @_root_.Risch.Analytic.A8.branches_of_separable z₀ inp hv hsep
example : type_of% @branches_of_separable = type_of% @_root_.Risch.Analytic.A8.branches_of_separable := rfl
#same_binders branches_of_separable _root_.Risch.Analytic.A8.branches_of_separable

-- realization_of_separable
theorem realization_of_separable (z₀ : ℂ) (inp : AlgInput) (hv : inp.C.Valid = true)
    (hsep : (fibreC inp.C z₀).Separable) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra ℂ L) (_ : CharZero L),
      Nonempty (AlgReal inp ℂ L) :=
  @_root_.Risch.Analytic.A8.realization_of_separable z₀ inp hv hsep
example : type_of% @realization_of_separable = type_of% @_root_.Risch.Analytic.A8.realization_of_separable := rfl
#same_binders realization_of_separable _root_.Risch.Analytic.A8.realization_of_separable

-- branch_along
theorem branch_along (inp : AlgInput) (hv : inp.C.Valid = true) (J : Set ℝ) (hJo : IsOpen J)
    (hJc : IsPreconnected J) (hsep : ∀ t ∈ J, (fibreC inp.C t).Separable) {t₀ : ℝ} (ht₀ : t₀ ∈ J) {c : ℂ}
    (hc : (fibreC inp.C t₀).IsRoot c) :
    ∃ Y : ℂ → ℂ, BranchAlong inp.C J Y ∧ Y t₀ = c :=
  @_root_.Risch.Analytic.A8.branch_along inp hv J hJo hJc hsep t₀ ht₀ c hc
example : type_of% @branch_along = type_of% @_root_.Risch.Analytic.A8.branch_along := rfl
#same_binders branch_along _root_.Risch.Analytic.A8.branch_along

-- curveBranch_of_along
theorem curveBranch_of_along {inp : AlgInput} {J : Set ℝ} {Y : ℂ → ℂ} (hY : BranchAlong inp.C J Y) {t : ℝ}
    (ht : t ∈ J) : CurveBranch (t : ℂ) inp (mk (t : ℂ) Y (hY t ht).1.meromorphicAt) :=
  @_root_.Risch.Analytic.A8.curveBranch_of_along inp J Y hY t ht
example : type_of% @curveBranch_of_along = type_of% @_root_.Risch.Analytic.A8.curveBranch_of_along := rfl
#same_binders curveBranch_of_along _root_.Risch.Analytic.A8.curveBranch_of_along

end A8Bp

end Adr67Check
