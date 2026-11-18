import Risch.Const.Reader
import Risch.Run.RischSound
import Risch.Run.LimIntX

/-!
# ADR 0039 D6d: the run over `TowerK K₀` on log towers

D6d signed off by the lead (ADR 0039 Part 2, 2026-11-18; Appendix C): `runX`'s recursion over
`TowerK K₀ n` with its per-level components as parameters (`RunParamsK`: the base stage, the log
stage, limited integration); a stage's `ok` is checked by the run (`checkOkK`), not trusted. The
`ℚ` parameters are today's code, and `runXK_ofQ` proves the recursion conservative.
-/

namespace Risch.S2

open Risch Risch.Run
open scoped Differential

set_option linter.unusedSectionVars false

/-! ## D6d. The run over `TowerK K₀` on log towers (`runX`'s recursion, components as parameters) -/

section Run
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

/-- **D6d.** A run's answer over `K₀` (`RunResG` with `ℚ ↦ K₀`). -/
inductive RunResC (K₀ F : Type) [Field K₀] [Field F] where
  | int (v : F) (logs : List (K₀ × F)) (roots : List (RootSumC K₀ F))
  | no
  | internalError
  | notYetImplemented

/-- **D6d (v2, H-1).** The log stage's answer over `K₀`. **v2:** `ok` carries no remainder: the
run recomputes it from `f` and the stage's `(v₀, logs, roots)` and checks it (`checkOkK`). -/
inductive LogResC (K₀ K : Type) [Field K₀] [Field K] [DecidableEq K] where
  | ok (v₀ : Frac K) (logs : List (K₀ × Frac K)) (roots : List (RootSumC K₀ (Frac K)))
  | no
  | err

/-- Today's answers at `K₀ = ℚ`. -/
def _root_.Risch.Run.RunResG.toC {F : Type} [Field F] [DecidableEq F] : RunResG F → RunResC ℚ F
  | .int v logs roots => .int v logs (roots.map RootSumC.ofQ)
  | .no => .no
  | .internalError => .internalError
  | .notYetImplemented => .notYetImplemented

/-- Today's stage answer at `K₀ = ℚ` (its remainder `p` dropped: the run recomputes it). -/
def _root_.Risch.Run.LogRes.toC {K : Type} [Field K] [DecidableEq K] : LogRes K → LogResC ℚ K
  | .ok v₀ logs roots _ => .ok v₀ logs (roots.map RootSumC.ofQ)
  | .no => .no
  | .err => .err

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]

/-- **D6d (v2, H-1). The remainder** after the stage's `v₀`, logs and root sums (`logRemH` with
`ℚ ↦ K₀`, coefficients through `ι`), computed by the run from `f`. -/
def remK (ι : K₀ →+* K) (η₀ : K) (f v₀ : Frac K) (logs : List (K₀ × Frac K))
    (roots : List (RootSumC K₀ (Frac K))) : Frac K :=
  letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
  f - v₀′ - (logs.map fun cu => Frac.C (ι cu.1) * (cu.2′ / cu.2)).sum -
    (roots.map (contribK (Frac.C.comp ι))).sum

/-- **D6d (v2, H-1). The run's check of a stage's `ok`** (`logStageTailH`'s checks): every root sum
passes `rootOkC`, and the recomputed remainder is a polynomial `p` in `t` (`ippEntryX`), which the
run then uses. A stage's `ok` is **checked by the run, not trusted**: `f = Dv₀ + Σ ι(cᵢ)·Duᵢ/uᵢ +
Σ contributions + p` holds by construction, so `f` is elementary iff `p` is, whatever the stage. -/
def checkOkK (ι : K₀ →+* K) (η₀ : K) (f v₀ : Frac K) (logs : List (K₀ × Frac K))
    (roots : List (RootSumC K₀ (Frac K))) : Option (Poly K) :=
  letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
  if roots.all (rootOkC (Frac.C.comp ι)) then ippEntryX (remK ι η₀ f v₀ logs roots).1 else none

/-- **D6d (v2, H-1). One log level** `K(t)`, `Dt = η₀` (`stepRunG` with `ℚ ↦ K₀`): the stage's
answer, **checked** (`checkOkK`; a failed check is an internal error, never a `no`), the IPP loop
with `LI` on the recomputed `p`, then `down` on the degree-0 remainder. -/
def stepRunK (ι : K₀ →+* K) (stage : LogResC K₀ K) (η₀ : K) (f : Frac K) (LI : K → LIAnswer K)
    (down : K → RunResC K₀ K) : RunResC K₀ (Frac K) :=
  match stage with
  | .no => .no
  | .err => .internalError
  | .ok v₀ logs roots =>
    match checkOkK ι η₀ f v₀ logs roots with
    | none => .internalError
    | some p =>
    match ippLoop η₀ LI (p.natDegree + 1) p 0 with
    | .no => .no
    | .err => .internalError
    | .done a₀ acc =>
      match down a₀ with
      | .int v' logs' roots' =>
        .int (v₀ + acc + Frac.C v') (logs ++ logs'.map fun cu => (cu.1, Frac.C cu.2))
          (roots ++ roots'.map (RootSumC.map Frac.C))
      | .no => .no
      | .internalError => .internalError
      | .notYetImplemented => .notYetImplemented

/-- **(proved; v2)** at `K₀ = ℚ`, the run's check of a stage's `ok` is `logStageTailH`'s. -/
theorem checkOkK_ofQ (η₀ : K) (f v₀ : Frac K) (logs : List (ℚ × Frac K))
    (roots : List (RootSumG (Frac K))) :
    letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
    checkOkK (Rat.castHom K) η₀ f v₀ logs (roots.map RootSumC.ofQ) =
      if roots.all rootOkG then ippEntryX (logRemH η₀ f v₀ logs roots).1 else none := by
  let _ : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
  have hι : (Frac.C : K →+* Frac K).comp (Rat.castHom K) = Rat.castHom (Frac K) :=
    Subsingleton.elim _ _
  have hl : ∀ q : ℚ, (Frac.C : K →+* Frac K) (Rat.castHom K q) = (q : Frac K) := by
    intro q; rw [← RingHom.comp_apply, hι]; rfl
  unfold checkOkK remK logRemH
  simp only [List.all_map, Function.comp_def, hι, rootOkC_ofQ, List.map_map, contribK_ofQ, hl]

variable [ToRat K] [FastResultant K]

/-- **(proved; conservativity)** at `K₀ = ℚ`, `stepRunK` on today's stage is `stepRunG`: today's
`ok` always passes the run's check, with today's remainder (`logStage_ok_cond`). -/
theorem stepRunK_ofQ (η₀ : K) (LI : K → LIAnswer K) (down : K → RunResG K) (f : Frac K) :
    stepRunK (Rat.castHom K) (logStage η₀ f).toC η₀ f LI (fun a => (down a).toC) =
      (stepRunG η₀ LI down f).toC := by
  unfold stepRunG
  cases h : logStage η₀ f with
  | no => rfl
  | err => rfl
  | ok v₀ logs roots p =>
    let _ : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
    obtain ⟨hr, hp⟩ := logStage_ok_cond η₀ f h
    have hck : checkOkK (Rat.castHom K) η₀ f v₀ logs (roots.map RootSumC.ofQ) = some p := by
      rw [checkOkK_ofQ]
      have : roots.all rootOkG = true := List.all_eq_true.mpr hr
      simp only [this, ↓reduceIte]
      exact hp
    simp only [LogRes.toC, stepRunK, hck]
    cases ippLoop η₀ LI (p.natDegree + 1) p 0 with
    | no => rfl
    | err => rfl
    | done a₀ acc =>
      simp only
      cases down a₀ with
      | int v' logs' roots' =>
        simp only [RunResG.toC, List.map_append, List.map_map]
        rfl
      | no => rfl
      | internalError => rfl
      | notYetImplemented => rfl

end Run

section Tower
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

/-- **D6d. The run's parameters** (the per-level components; the tower check is `rischK₀`'s). -/
structure RunParamsK (K₀ : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] where
  /-- the base level's log stage (`Dx = 1`, `D = 0` on `K₀`) -/
  stage0 : Frac K₀ → LogResC K₀ K₀
  /-- the log stage at `T.snoc (log u)`, `Dt = Du/u` (M1: `logStageK` with a `FactorProducer`) -/
  stage : {n : ℕ} → (T : TowerK K₀ n) → (u : LvlK K₀ n) → LvlK K₀ (n + 1) →
    LogResC K₀ (LvlK K₀ n)
  /-- limited integration on level `T` (M2: `limitedIntegrateX` re-typed) -/
  LI : {n : ℕ} → (T : TowerK K₀ n) → LvlK K₀ n → LvlK K₀ n → LIAnswer (LvlK K₀ n)

/-- `∫ p dx` for `p ∈ K₀[x]` (`polyIntQ` with `ℚ ↦ K₀`). -/
def polyIntK (p : Poly K₀) : Poly K₀ :=
  CompPoly.CPolynomial.ofArray ((List.range (p.natDegree + 2)).map fun i =>
    if i = 0 then 0 else p.coeff (i - 1) / i).toArray

/-- **D6d (v2, H-1). The base level** over `K₀` (`baseRun`): the stage, its `ok` checked as at a
log level (`checkOkK`, `Dx = 1`, `D = 0` on `K₀`), the recomputed polynomial part integrated. -/
def baseRunK (stage0 : Frac K₀ → LogResC K₀ K₀) (f : Frac K₀) : RunResC K₀ (Frac K₀) :=
  letI : Differential K₀ := ⟨0⟩
  match stage0 f with
  | .ok v₀ logs roots =>
    match checkOkK (RingHom.id K₀) 1 f v₀ logs roots with
    | some p => .int (v₀ + Frac.mk (RatFn.ofPoly (polyIntK p))) logs roots
    | none => .internalError
  | .no => .internalError
  | .err => .internalError

/-- **D6d. The run on a tower over `K₀`** (`runX`'s recursion; an exp step is S2b). -/
def runXK (P : RunParamsK K₀) : {n : ℕ} → (T : TowerK K₀ n) → LvlK K₀ n → RunResC K₀ (LvlK K₀ n)
  | 0, .base, f => baseRunK P.stage0 f
  | _, .snoc T (.log u _), f =>
    letI : Differential (LvlK K₀ _) := ⟨T.D⟩
    stepRunK (LvlK.cst _) (P.stage T u f) (T.D u / u) f (fun lc => P.LI T lc (T.D u / u))
      (runXK P T)
  | _, .snoc _ (.exp _), _ => .notYetImplemented

/-- **D6d. The `ℚ` parameters are today's code:** `logStage` (factor source `[rest]`, i.e.
`FactorProducer.ofQ`'s) and `limitedIntegrateX`. Through `logStageK`: `ofFP_ofQ`. -/
def RunParamsK.ofQ : RunParamsK ℚ where
  stage0 f := letI : Differential ℚ := ⟨0⟩; (logStage (1 : ℚ) f).toC
  stage T u f := letI : Differential (Lvl _) := ⟨T.D⟩; (logStage (T.D u / u) f).toC
  LI T lc w := limitedIntegrateX T lc w

theorem polyIntK_ofQ (p : Poly ℚ) : polyIntK p = polyIntQ p := rfl

theorem cst_eq_castHom' (n : ℕ) : (LvlK.cst n : ℚ →+* Lvl n) = Rat.castHom (Lvl n) :=
  Subsingleton.elim _ _

/-- **(proved; conservativity at the base, v2)** today's base stage passes the run's check. -/
theorem baseRunK_ofQ (f : Frac ℚ) : baseRunK RunParamsK.ofQ.stage0 f = (baseRun f).toC := by
  let _ : Differential ℚ := ⟨0⟩
  let _ : Differential (Frac ℚ) := ⟨Frac.derivation (CompPoly.CPolynomial.C (1 : ℚ))⟩
  unfold baseRunK baseRun
  simp only [RunParamsK.ofQ]
  have hid : RingHom.id ℚ = Rat.castHom ℚ := Subsingleton.elim _ _
  cases h : logStage (1 : ℚ) f with
  | no => rfl
  | err => rfl
  | ok v₀ logs roots p =>
    obtain ⟨hr, hp⟩ := logStage_ok_cond (1 : ℚ) f h
    have hck : checkOkK (RingHom.id ℚ) 1 f v₀ logs (roots.map RootSumC.ofQ) = some p := by
      rw [hid, checkOkK_ofQ]
      have : roots.all rootOkG = true := List.all_eq_true.mpr hr
      simp only [this, ↓reduceIte]
      exact hp
    simp only [LogRes.toC, hck, RunResG.toC]
    rfl

/-- **(proved; conservativity of the recursion)** with today's parameters, `runXK` is `runX`. -/
theorem runXK_ofQ : {n : ℕ} → (T : Tower n) → (f : Lvl n) →
    runXK RunParamsK.ofQ T f = (runX T f).toC
  | 0, .base, f => baseRunK_ofQ f
  | _, .snoc T (.log u hu), f => by
    let _ : Differential (Lvl _) := ⟨T.D⟩
    show stepRunK _ _ _ _ _ (runXK RunParamsK.ofQ T) = _
    have ih : runXK RunParamsK.ofQ T = fun a => (runX T a).toC := funext (runXK_ofQ T)
    rw [ih, cst_eq_castHom']
    exact stepRunK_ofQ (T.D u / u) (fun lc => limitedIntegrateX T lc (T.D u / u)) (runX T) f
  | _, .snoc _ (.exp _), _ => rfl

end Tower

end Risch.S2
