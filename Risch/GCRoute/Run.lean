import Risch.GCRoute.Defs

/-!
# ADR 0045 (R1): GC-S1–GC-S4, conservativity and provenance

GC-S1–GC-S3 (Appendix A's proofs) and GC-S4 (unfolding the run, as ADR 0031's RF9).
-/

set_option linter.unusedSectionVars false

namespace Risch.GCRoute

open Risch Risch.Build Risch.Route Risch.G0 Risch.G0F Risch.G0F.Route Risch.GC Risch.GCInt

/-- The trigger's answers have no verdict. -/
lemma verdict_of_gcTrigger {e : Expr} (r : Routed5 e) (h : gcTrigger r = true) :
    r.verdict = none := by
  match r, h with
  | .base r4, h => exact verdict_of_rootOverLog4 r4 h

/-- **GC-S1 (the allowlist).** Unless `routeExpr5`'s answer is the `rootOverLog` report, the
extended run is `routeExpr5`'s answer. -/
theorem routeExpr6_base_of_not_trigger (pr : Producers) (pr2 : Producers2) (prF : ProducerF)
    (prG : ProducerGC) (e : Expr) (h : gcTrigger (routeExpr5 pr pr2 prF e) = false) :
    routeExpr6 pr pr2 prF prG e = .base (routeExpr5 pr pr2 prF e) := by
  unfold routeExpr6; dsimp only; rw [h]; rfl

/-- **GC-S2 (conservativity, rule 14).** Where `routeExpr5` has a verdict, the extended run is its
answer. -/
theorem routeExpr6_base_of_verdict (pr : Producers) (pr2 : Producers2) (prF : ProducerF)
    (prG : ProducerGC) (e : Expr) {b : Bool} (h : (routeExpr5 pr pr2 prF e).verdict = some b) :
    routeExpr6 pr pr2 prF prG e = .base (routeExpr5 pr pr2 prF e) := by
  apply routeExpr6_base_of_not_trigger
  cases hr : gcTrigger (routeExpr5 pr pr2 prF e)
  · rfl
  · rw [verdict_of_gcTrigger _ hr] at h; cases h

/-- **GC-S3 (no answer lost, no flip; same producers).** -/
theorem routeExpr6_verdict_of (pr : Producers) (pr2 : Producers2) (prF : ProducerF)
    (prG : ProducerGC) (e : Expr) (b : Bool) (h : (routeExpr5 pr pr2 prF e).verdict = some b) :
    (routeExpr6 pr pr2 prF prG e).verdict = some b := by
  rw [routeExpr6_base_of_verdict pr pr2 prF prG e h]; exact h

/-- **GC-S4 (provenance, rule 9c).** A `gc` answer comes after the trigger (so `routeExpr5` had
no verdict); its problem is `toXY e`; its stored part and certificate are the producer's, and both
checks passed; its result is `rischGC5b` on them, and an `integral` or `notElementary`. -/
theorem routeExpr6_gc (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC)
    (e : Expr) (p : XYProblem) (hp : toXY e = some p) (st : GCStored) (r : GResult5b (inpOf p st))
    (h : routeExpr6 pr pr2 prF prG e = .gc p hp st r) :
    gcTrigger (routeExpr5 pr pr2 prF e) = true ∧ (routeExpr5 pr pr2 prF e).verdict = none ∧
      ∃ c, prG p = some (st, c) ∧ checkSrcGC p st = true ∧ checkDegGC p st = true ∧
        r = rischGC5b (fun _ => c) (inpOf p st) ∧ gcAnswer r = true := by
  unfold routeExpr6 at h
  dsimp only at h
  split at h
  · rename_i hT
    refine ⟨hT, verdict_of_gcTrigger _ hT, ?_⟩
    split at h
    · cases h
    · rename_i p' hp'
      split at h
      · cases h
      · rename_i st' c' hc
        split at h
        · rename_i hck
          split at h
          · rename_i hans
            cases h
            rw [Bool.and_eq_true] at hck
            exact ⟨c', hc, hck.1, hck.2, rfl, hans⟩
          · cases h
        · cases h
  · cases h

end Risch.GCRoute
