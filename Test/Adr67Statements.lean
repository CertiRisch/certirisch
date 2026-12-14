import Risch.Analytic.BranchReal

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

end Adr67Check
