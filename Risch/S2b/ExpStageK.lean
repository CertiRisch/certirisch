import Risch.S2b.OfQSound
import Risch.Const.StageTK

/-!
# ADR 0051 (S2b), stage S2b-E: the exp stage over `K₀` (B-D8c)

`expLogStageK` (signature and docstring moved from the signed-off draft, B-D8c; body S2b-E's):
today's `expLogStage` (`Exp/ExpStep`) with `ℚ ↦ K₀`, written **beside** it, as ADR 0039's
`logStageK` is beside `logStageBH` (signed-off bodies are not edited). The derivation of the root
sums is the exp level's `Dt = tp = η₀·t`, so ADR 0039's producers (derivation `C η₀`) are given
`tp`-variants (defined here at S2b-E; moved to `Const/StageTK` at E1b-T1): `rootSumOfSTK`, `rootSumsBTK`, `rootSumFTK`, `logPartBTK`,
`logPartFTK` (today's `rootSumOfST`, `rootSumsBT`, `rootSumFT`, `logPartT`), each with today's `ℚ`
reads replaced by the factor producer's fields (`readMonic ↦ fp.read`, `sqfreeQ ↦ fp.sqfree`,
`Poly.fastRationalRoots ↦ fp.roots`, `Rs ↦ fp.factors`, `toK K ↦ mapRingHom ι`).

The stage's `ok` is the one the run checks (`checkOkEK`, B-D2: `rootOkC` on every root sum, the
recomputed remainder a Laurent polynomial), so the stage never returns an `ok` the run would reject;
the run re-checks it anyway (H-1). The resultant is `rtResultantM` (no `FastResultant` instance;
today's `rtResultantF` equals it, `rtResultantF_eq`).

`expLogStageK_ofQ` (proved): at `K₀ = ℚ` with `FactorProducer.ofQ`, it is today's stage through
`LogResE.toC` (v3.10 item 6's pin, "equality through `.toC`").
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.Run Risch.Exp Polynomial CompPoly Risch.Rde
open scoped Differential

set_option linter.unusedSectionVars false

section Stage

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]

/-- `expLogTail` over `K₀`: an `ok` only when the run's check `checkOkEK` (B-D2) passes. -/
def expLogTailK (ι : K₀ →+* K) (η₀ : K) (f v₀ : Frac K)
    (lr : Option (List (K₀ × Frac K) × List (RootSumC K₀ (Frac K)))) : Option (ExpResC K₀ K) :=
  match lr with
  | none => none
  | some (logs, roots) =>
    match checkOkEK ι η₀ f v₀ logs roots with
    | none => none
    | some _ => some (.ok v₀ logs roots)

/-- **B-D8c. The exp stage over `K₀`** (`expLogStage` re-typed: `logPartT`'s `readMonic` into
`Poly ℚ` becomes `readMonicK` into `Poly K₀`, its root sums `RootSumC K₀`, the factor source a
`FactorProducer`). Body at S2b-4; `ℚ` pin B-S5b. -/
def expLogStageK {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]
    (ι : K₀ →+* K) (fp : FactorProducer K₀ K) (η₀ : K) (f : Frac K) : ExpResC K₀ K :=
  let tp : Poly K := CPolynomial.C η₀ * CPolynomial.X
  let ghr := RatFn.hermiteReduceM tp f.1
  let qad := residueInputsX ghr.2.1
  let a := qad.2.1
  let d := qad.2.2
  let B := Poly.polyDM tp d
  let R := rtResultantM a B d
  if 0 < d.natDegree ∧ monicConstB R = false then .no else
  let v₀ := Frac.mk ghr.1
  match expLogTailK ι η₀ f v₀ (logPartFTK ι fp tp a B d R) with
  | some r => r
  | none =>
    match expLogTailK ι η₀ f v₀ (logPartBTK ι fp tp a B d R) with
    | some r => r
    | none => .err

end Stage

/-! ## The `ℚ` instance is today's stage (`expLogStageK_ofQ`) -/

section OfQ

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ToRat K] [Differential K]

theorem rootSumOfSTK_ofQ (tp : Poly K) (R : Poly ℚ) (S : List (Poly K)) :
    rootSumOfSTK (Rat.castHom K) tp R S = (rootSumOfST tp R S).map RootSumC.ofQ := by
  unfold rootSumOfSTK rootSumOfST
  simp only [fracC_comp_castHom, toK]
  split_ifs <;> (try contradiction)
  all_goals simp only [*, ↓reduceIte, Option.map_none, Option.map_some]
  all_goals rfl

theorem rootSumsBTK_ofQ (tp : Poly K) (a B d : Poly K) : ∀ (fuel : ℕ) (R : Poly ℚ),
    rootSumsBTK (Rat.castHom K) (FactorProducer.ofQ K) tp a B d fuel R =
      (rootSumsBT tp a B d fuel R).map (List.map RootSumC.ofQ)
  | 0, _ => rfl
  | fuel + 1, R => by
    unfold rootSumsBTK rootSumsBT
    simp only [toK] at *
    rw [dynGcdK_ofQ]
    cases dynGcd R (d.natDegree + 2) (tConst d) (tRT (CPolynomial.mapRingHom (Rat.castHom K) R) a B) with
    | gcd S =>
      simp only [DynGcd.toC, rootSumOfSTK_ofQ]
      cases rootSumOfST tp R S <;> rfl
    | split G H =>
      simp only [DynGcd.toC, rootSumsBTK_ofQ tp a B d fuel G, rootSumsBTK_ofQ tp a B d fuel H]
      cases rootSumsBT tp a B d fuel G <;> cases rootSumsBT tp a B d fuel H <;>
        simp [List.map_append]
    | fail => rfl

theorem rootSumFTK_ofQ (tp : Poly K) (a B d R : Poly K) (Ri : Poly ℚ) :
    rootSumFTK (Rat.castHom K) tp a B d R Ri = (rootSumFT tp a B d R Ri).map RootSumC.ofQ := by
  unfold rootSumFTK rootSumFT
  simp only [toK]
  split
  · rename_i heq
    simp only [heq, Option.map_none]
  · rename_i G heq
    simp only [heq]
    split
    · rename_i heq2
      simp only [heq2, Option.map_none]
    · rename_i li heq2
      simp only [heq2, Risch.S2.fracC_comp_castHom]
      split_ifs
      · rfl
      · simp only [Option.map_map]
        rfl

theorem logPartBTK_ofQ (tp : Poly K) (a B d R : Poly K) :
    logPartBTK (Rat.castHom K) (FactorProducer.ofQ K) tp a B d R =
      (logPartT false tp (fun R => [R]) a B d R).map fun lr => (lr.1, lr.2.map RootSumC.ofQ) := by
  unfold logPartBTK logPartT
  simp only [FactorProducer.ofQ_read]
  cases readMonic R with
  | none => rfl
  | some Rm =>
    simp only [Option.bind_some]
    unfold logPartBodyBTK
    simp only [FactorProducer.ofQ_sqfree, FactorProducer.ofQ_roots, FactorProducer.ofQ_factors,
      restQ, logOfRootK_ofQ, linK_ofQ, factorsOfK_ofQ, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hc
    · simp only [hc, ↓reduceIte, Option.map_some, List.map_nil]
    · simp only [hc, ↓reduceIte]
      rw [mapM_map_ofQ (List.map RootSumC.ofQ) _ _ (fun Ri => rootSumsBTK_ofQ tp a B d _ Ri)]
      simp only [Option.map_map]
      congr 1
      funext rss
      simp only [Function.comp_apply, List.map_flatten]

theorem logPartFTK_ofQ (tp : Poly K) (a B d R : Poly K) :
    logPartFTK (Rat.castHom K) (FactorProducer.ofQ K) tp a B d R =
      (logPartT true tp (fun R => [R]) a B d R).map fun lr => (lr.1, lr.2.map RootSumC.ofQ) := by
  unfold logPartFTK logPartT
  simp only [FactorProducer.ofQ_read]
  cases readMonic R with
  | none => rfl
  | some Rm =>
    simp only [Option.bind_some]
    unfold logPartBodyFTK
    simp only [FactorProducer.ofQ_sqfree, FactorProducer.ofQ_roots, FactorProducer.ofQ_factors,
      restQ, logOfRootK_ofQ, linK_ofQ, factorsOfK_ofQ, ↓reduceIte]
    split_ifs with hc
    · simp only [hc, ↓reduceIte, Option.map_some, List.map_nil]
    · simp only [hc, ↓reduceIte]
      rw [mapM_map_ofQ RootSumC.ofQ _ _ (fun Ri => rootSumFTK_ofQ tp a B d R Ri)]
      simp only [Option.map_map]
      rfl

theorem expLogTailK_ofQ (η₀ : K) (f v₀ : Frac K)
    (lr : Option (List (ℚ × Frac K) × List (RootSumG (Frac K)))) :
    expLogTailK (Rat.castHom K) η₀ f v₀ (lr.map fun lr => (lr.1, lr.2.map RootSumC.ofQ)) =
      (expLogTail (CPolynomial.C η₀ * CPolynomial.X) f v₀ lr).map LogResE.toC := by
  let _ : Differential (Frac K) :=
    ⟨Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)⟩
  cases lr with
  | none => rfl
  | some lr =>
    obtain ⟨logs, roots⟩ := lr
    unfold expLogTailK expLogTail
    simp only [Option.map_some]
    rw [checkOkEK_ofQ]
    by_cases hr : roots.all rootOkG = true
    · simp only [hr, ↓reduceIte, Bool.true_eq_false]
      split <;> rename_i heq <;> simp only [heq, Option.map_none, Option.map_some, LogResE.toC]
    · simp only [Bool.not_eq_true] at hr
      simp only [hr, ↓reduceIte, Bool.false_eq_true]
      rfl

variable [FastResultant K]

/-- **(proved; v3.10 item 6's pin, "equality through `.toC`") The exp stage with today's producer
is today's stage**: `expLogStageK` at `ℚ` with `FactorProducer.ofQ` is `expLogStage` with
`Rs := fun R => [R]` (the run's call, `stepExpR`, `RunParamsE.ofQ`), through `LogResE.toC` (its
Laurent data dropped: the run recomputes them). Both of today's paths are covered, in today's order:
the residue exit, the fast path, then on its `none` the dynamic-evaluation path. -/
theorem expLogStageK_ofQ (η₀ : K) (f : Frac K) :
    expLogStageK (Rat.castHom K) (FactorProducer.ofQ K) η₀ f =
      (expLogStage η₀ (fun R => [R]) f).toC := by
  unfold expLogStageK expLogStage
  simp only [rtResultantF_eq]
  split_ifs with hc
  · rfl
  · rw [logPartFTK_ofQ, expLogTailK_ofQ]
    cases expLogTail (CPolynomial.C η₀ * CPolynomial.X) f _
        (logPartT true (CPolynomial.C η₀ * CPolynomial.X) (fun R => [R]) _ _ _ _) with
    | some r => rfl
    | none =>
      simp only [Option.map_none]
      rw [logPartBTK_ofQ, expLogTailK_ofQ]
      cases expLogTail (CPolynomial.C η₀ * CPolynomial.X) f _
          (logPartT false (CPolynomial.C η₀ * CPolynomial.X) (fun R => [R]) _ _ _ _) with
      | some r => rfl
      | none => rfl

end OfQ

end Risch.S2b
