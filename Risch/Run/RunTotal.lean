import Risch.Run.LogStageBase
import Risch.Run.ParamAnsTotal

/-!
# The run never answers `internalError` or `notYetImplemented` on regular log towers (ADR 0005
P10c, Appendix I v2 §8)

`runX_total` (signed off), by induction on the tower: level 0 by `logStage_base_ok`; a log step by
`logStage_ne_err` (the stages), `ippLoop_ne_err` (the IPP loop) and the induction hypothesis
(`down` is the run one level below). Exp steps are excluded by `IsLogTower`.
-/

namespace Risch.Run

/-- **One log level never fails** if its stages, its IPP loop and the level below never do. -/
theorem stepRunG_total {K : Type} [Field K] [DecidableEq K] [CharZero K] [ToRat K] [FastResultant K]
    [Differential K] (η₀ : K) (LI : K → LIAnswer K) (down : K → RunResG K) (f : Frac K)
    (hs : logStage η₀ f ≠ .err)
    (hipp : ∀ p : Poly K, ippLoop η₀ LI (p.natDegree + 1) p 0 ≠ .err)
    (hdown : ∀ a, down a ≠ .internalError ∧ down a ≠ .notYetImplemented) :
    stepRunG η₀ LI down f ≠ .internalError ∧ stepRunG η₀ LI down f ≠ .notYetImplemented := by
  unfold stepRunG
  cases h : logStage η₀ f with
  | no => exact ⟨fun e => (nomatch e), fun e => (nomatch e)⟩
  | err => exact absurd h hs
  | ok v₀ logs roots p =>
    simp only
    cases hl : ippLoop η₀ LI (p.natDegree + 1) p 0 with
    | no => exact ⟨fun e => (nomatch e), fun e => (nomatch e)⟩
    | err => exact absurd hl (hipp p)
    | done a₀ acc =>
      simp only
      obtain ⟨h1, h2⟩ := hdown a₀
      cases hd : down a₀ with
      | int v' logs' roots' => exact ⟨fun e => (nomatch e), fun e => (nomatch e)⟩
      | no => exact ⟨fun e => (nomatch e), fun e => (nomatch e)⟩
      | internalError => exact absurd hd h1
      | notYetImplemented => exact absurd hd h2

/-- The induction behind `runX_total`. -/
theorem runX_total_aux : {n : ℕ} → (T : Tower n) → T.IsLogTower → IsRegularTower T → (f : Lvl n) →
    runX T f ≠ .internalError ∧ runX T f ≠ .notYetImplemented
  | 0, .base, _, _, f => by
    obtain ⟨herr, hno⟩ := logStage_base_ok f (fun R => [R])
    change baseRun f ≠ _ ∧ baseRun f ≠ _
    unfold baseRun
    cases h : logStage (1 : ℚ) f with
    | ok v₀ logs roots p => exact ⟨fun e => (nomatch e), fun e => (nomatch e)⟩
    | no => exact absurd h hno
    | err => exact absurd h herr
  | _, .snoc T (.log u hu), hT, hreg, f => by
    have hT' : T.IsLogTower := hT
    have hregT := hreg.of_snoc
    let _ : Differential (Lvl _) := ⟨T.D⟩
    exact stepRunG_total (T.D u / u) (fun lc => limitedIntegrateX T lc (T.D u / u)) (runX T) f
      (logStage_ne_err T hT' hregT u hu hreg f (fun R => [R]))
      (fun p => ippLoop_ne_err T hT' hregT u p 0) (runX_total_aux T hT' hregT)
  | _, .snoc _ (.exp _), hT, _, _ => absurd hT (by simp [Tower.IsLogTower, TowerK.IsLogTower])

/-- **The run never answers unknown on regular log towers** (after the switch to `logStageB`). -/
theorem runX_total {n : ℕ} (T : Tower n) (hT : T.IsLogTower) (hreg : IsRegularTower T)
    (f : Lvl n) : runX T f ≠ .internalError ∧ runX T f ≠ .notYetImplemented :=
  runX_total_aux T hT hreg f

end Risch.Run
