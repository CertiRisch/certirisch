import Risch.Analytic.QI.Rebase
import Risch.BuildK.Totality
import Risch.S2b.E2.DynOrcSound

/-!
# ADR 0076 Q2: the route's result and run (QI-D4, QI-D5 v2), and QI-T

Signed off (ADR 0076 §2, v2 §4; texts as in the frozen draft v2): `QRefuse`, `QResult`, `runOn`, and `runQ` (a
provenance body: it fixes the expression the run builds). **QI-T**: the route never answers `unknown` or
`invalidTower`, and the builder never fails.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace Risch.Analytic.QI

open CompPoly Risch Risch.GC Risch.NumField Risch.S2 Risch.S2b Risch.M2I Risch.Analytic Risch.Printed Risch.Trig

/-! ## QI-D4, QI-D5: the result and the run -/

section Run

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstCoords K]

/-- **QI-D4.** Why the route refuses. -/
inductive QRefuse (K : Type) [Field K] [DecidableEq K] [CharZero K] where
  | notInFragment
  | report (r : ReportK K)
  | buildFailed

/-- **QI-D4.** The route's answer: the built expression `k'`, its checked representation, and the run's result on
the tower (`integral`, `notElementary`; `unknown` and `invalidTower` never occur: QI-T); or a refusal. -/
inductive QResult (K : Type) [Field K] [DecidableEq K] [CharZero K] [ConstCoords K] where
  | ran (k' : ExprK K) (rc : RepCertK) (o : RepOutK K) (h : repOfK k' rc = .ok o) (r : RischResultK o.T o.top)
  | refused (why : QRefuse K)

/-- Build `k'` and run. -/
def runOn (P : RunParamsE K) (k' : ExprK K) : QResult K :=
  match buildK k' with
  | .report rw => .refused (.report rw.rep)
  | .failed _ => .refused .buildFailed
  | .rep rc =>
    match h : repOfK k' rc with
    | .error _ => .refused .buildFailed
    | .ok o => .ran k' rc o h (rischK₀E P checkTowerS o.T o.top)

/-- **QI-D5 (v2; a provenance body).** Lower `e` to `k`; with the producer's witness `w = pr k`: if it lists
arguments, all of them `exp` arguments of `k` (`coordsIn`), and every identity is `0` in the tower built from
`chkQ w`, run on `rebase w k`; otherwise run on `k`. If the listed arguments themselves need rebasing (nested
exponentials), `chkQ w` is refused by the builder and the run uses `k` (a typed refusal). The expression the run
builds, so every cited position, is a function of `e` and of the checked witness (rule 9c). -/
def runQ (P : RunParamsE K) (ι : K) (pr : ExprK K → RebaseW K) (e : DExpr) : QResult K :=
  if InQI e then
    match lowerQ ι e with
    | none => .refused .notInFragment
    | some k =>
      let w := pr k
      if w.coords.isEmpty || !coordsIn w k then runOn P k
      else
        let c := chkQ w
        match buildK c with
        | .rep rc =>
          match repOfK c rc with
          | .ok o => if idsZero w c o then runOn P (rebase w k) else runOn P k
          | .error _ => runOn P k
        | _ => runOn P k
  else .refused .notInFragment

end Run

/-! ## The shape of a run -/

section Shape

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstCoords K]

/-- What `runOn` returns when it runs: the run on the built tower. -/
theorem runOn_ran {P : RunParamsE K} {k' k'' : ExprK K} {rc : RepCertK} {o : RepOutK K} {h : repOfK k'' rc = .ok o}
    {r : RischResultK o.T o.top} (hr : runOn P k' = .ran k'' rc o h r) :
    r = rischK₀E P checkTowerS o.T o.top := by
  unfold runOn at hr
  split at hr
  · cases hr
  · cases hr
  · split at hr
    · cases hr
    · cases hr; rfl

/-- `runQ`'s answers are `runOn`'s, on some expression. -/
theorem runQ_cases (P : RunParamsE K) (ι : K) (pr : ExprK K → RebaseW K) (e : DExpr) :
    runQ P ι pr e = .refused .notInFragment ∨ ∃ k', runQ P ι pr e = runOn P k' := by
  unfold runQ
  split
  · split
    · exact .inl rfl
    · dsimp only
      split
      · exact .inr ⟨_, rfl⟩
      · split
        · split
          · split
            · exact .inr ⟨_, rfl⟩
            · exact .inr ⟨_, rfl⟩
          · exact .inr ⟨_, rfl⟩
        · exact .inr ⟨_, rfl⟩
  · exact .inl rfl

/-- `runOn` never answers `buildFailed` (`buildK_total`). -/
theorem runOn_ne_buildFailed (P : RunParamsE K) (k' : ExprK K) : runOn P k' ≠ .refused .buildFailed := by
  obtain ⟨hf, hrep⟩ := buildK_total k'
  unfold runOn
  split
  · intro h; cases h
  · rename_i m hb; exact absurd hb (hf m)
  · rename_i c hb
    obtain ⟨o, ho⟩ := hrep c hb
    split
    · rename_i m he; rw [ho] at he; cases he
    · intro h; cases h

/-- A run's tower is regular. -/
theorem runOn_regular {P : RunParamsE K} {k' k'' : ExprK K} {rc : RepCertK} {o : RepOutK K}
    {h : repOfK k'' rc = .ok o} {r : RischResultK o.T o.top} (hr : runOn P k' = .ran k'' rc o h r) :
    IsRegularTowerK o.T := by
  obtain ⟨s, -, -, hreg, v, -, ho⟩ := repOfK_ok h
  subst ho; exact hreg

end Shape

/-! ## QI-T -/

section Total

open Risch.S2b.E1b Risch.Roots

theorem PE_total : PE.TotalE checkTowerS :=
  RunParamsE.dyn_total _ (rootSystemNF Pi).complete
    (fun orc hc => RunParamsE.dynOrc_sound _ orc hc)

/-- **QI-T.** The route never answers `unknown` (GC's `dyn_total_NF` with `rischK₀E_total`). -/
theorem runQ_ne_unknown (pr : ExprK KI → RebaseW KI) (e : DExpr)
    (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o) :
    runQ PE ιI pr e ≠ .ran k' rc o h .unknown := by
  intro hr
  rcases runQ_cases PE ιI pr e with h0 | ⟨k₁, h1⟩
  · rw [h0] at hr; cases hr
  · rw [h1] at hr
    have := runOn_ran hr
    exact rischK₀E_total PE checkTowerS PE_total (fun T h => checkTowerS_regular T h) o.T o.top this.symm

/-- **QI-T.** The route never answers `invalidTower` (the built tower is regular: `repOfK_sound`). -/
theorem runQ_ne_invalid (pr : ExprK KI → RebaseW KI) (e : DExpr)
    (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o) (w : TowerRelationK o.T) :
    runQ PE ιI pr e ≠ .ran k' rc o h (.invalidTower w) := by
  intro hr
  rcases runQ_cases PE ιI pr e with h0 | ⟨k₁, h1⟩
  · rw [h0] at hr; cases hr
  · rw [h1] at hr
    have hreg := runOn_regular hr
    have hc : checkTowerS o.T = .regular := (checkTowerS_regular_iff o.T).2 hreg
    have := runOn_ran hr
    unfold rischK₀E at this
    beta_reduce at this
    simp only [hc] at this
    revert this
    split <;> (try split) <;> simp

/-- **QI-T.** The builder never fails (ADR 0008 S5's `integrateExpr_ne_failed`, ported to `buildK` over `KI`). -/
theorem runQ_ne_buildFailed (pr : ExprK KI → RebaseW KI) (e : DExpr) :
    runQ PE ιI pr e ≠ .refused .buildFailed := by
  rcases runQ_cases PE ιI pr e with h0 | ⟨k₁, h1⟩
  · rw [h0]; intro h; cases h
  · rw [h1]; exact runOn_ne_buildFailed PE k₁

end Total

end Risch.Analytic.QI
