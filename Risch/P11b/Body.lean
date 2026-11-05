import Risch.P11b.Exec
import Risch.Run.Risch

/-!
# P11b: `risch'` and the body equations (ADR 0005 "P11b draft v2", H-2, decision 8)

`risch'` is `risch` with `runUW` in place of `runU`. **It is not `risch` yet**: switching the
headline function waits for the stage statements and the lead's sign-off.

The body equations say where every step's inputs, and every cited question, come from. Each is
`rfl`: provenance holds **by definition**, which is the precondition the lead set for bringing the
statements (decision 8). They follow the draft's `*_eq` statements, with the bodies' actual names
(`stepLogW`, `stepExpR`, `drvs`).
-/

namespace Risch.P11b

open Risch Risch.Run Risch.Exp

/-- **`risch` on every tower** (draft `risch'`). -/
def risch' {n : ℕ} (T : Tower n) (f : Lvl n) : RischResult T f :=
  match runUW expFam T f with
  | .int v logs roots =>
    if h : checkTowerIntegral T f (certOf v logs roots) = true then
      .integral (certOf v logs roots) h
    else .unknown .internalError
  | .no => .notElementary
  | .undecided qs =>
    if h : qs ≠ [] then .unknown (.parametricLogDeriv qs h) else .unknown .internalError
  | .internalError => .unknown .internalError
  | .notYetImplemented => .unknown .notYetImplemented

/-! ## The run's branches (draft `runUWith'_log_eq`, `runUWith'_exp_eq`) -/

theorem runUW_base_eq (orc : ElemOracleFam) (f : Lvl 0) :
    runUW orc Tower.base f = ofRunResG (runX .base f) := rfl

theorem runUW_log_eq (orc : ElemOracleFam) {n : ℕ} (T' : Tower n) (u : Lvl n) (hu : u ≠ 0)
    (f : Lvl (n + 1)) :
    runUW orc (T'.snoc (.log u hu)) f =
      if T'.isLogB then ofRunResG (runX (T'.snoc (.log u hu)) f)
      else stepLogW T' u hu (drvs orc T').li (runUW orc T') f := rfl

theorem runUW_exp_eq (orc : ElemOracleFam) {n : ℕ} (T' : Tower n) (b0 : Lvl n)
    (f : Lvl (n + 1)) :
    runUW orc (T'.snoc (.exp b0)) f =
      if (T'.snoc (.exp b0)).isLogBelowExpB then runUcoreWith orc (T'.snoc (.exp b0)) f
      else stepExpR T' b0 (rdeFromParam (drvs orc T').param) (runUW orc T') f := rfl

/-! ## The drivers' branches (draft `paramRdeXWith_exp_eq`) -/

theorem drvs_base_param (orc : ElemOracleFam) : (drvs orc Tower.base).param = belowBase := rfl

theorem drvs_exp_param (orc : ElemOracleFam) {n : ℕ} (T' : Tower n) (b0 : Lvl n)
    (f : Lvl (n + 1)) (M : ℕ) (g : Fin M → Lvl (n + 1)) :
    (drvs orc (T'.snoc (.exp b0))).param f M g = paramExpX orc T' b0 (drvs orc T').param f g :=
  rfl

theorem drvs_log_param (orc : ElemOracleFam) {n : ℕ} (T' : Tower n) (u : Lvl n) (hu : u ≠ 0)
    (f : Lvl (n + 1)) (M : ℕ) (g : Fin M → Lvl (n + 1)) :
    (drvs orc (T'.snoc (.log u hu))).param f M g =
      letI : Differential (Lvl n) := ⟨T'.D⟩
      (paramPrimX (T'.D u / u) (drvs orc T').li (logDeriv3 orc T') (drvs orc T').param (ofL f)
        (fun i => ofL (g i))).map fun r => (r.1, r.2.map (PLDQ.lift (.log u hu))) := rfl

theorem drvs_exp_li (orc : ElemOracleFam) {n : ℕ} (T' : Tower n) (b0 : Lvl n)
    (f w : Lvl (n + 1)) :
    (drvs orc (T'.snoc (.exp b0))).li f w =
      letI : Differential (Lvl n) := ⟨T'.D⟩
      liFromParam (n := n + 1) ((paramExpLI (T'.D b0) (drvs orc T').param (m := 2)
        ![ofL f, -ofL w]).map fun r => (r.1, r.2.map (PLDQ.lift (.exp b0)))) := rfl

/-- **On P11a towers `runUW` is P11a's run** (draft `runUWith'_of_logBelowExp`; no regression):
at an exp top by `runUW_exp_eq`; at a log top over a log tower by `runUW_log_eq`. -/
theorem runUW_exp_of_logBelowExp (orc : ElemOracleFam) {n : ℕ} (T' : Tower n) (b0 : Lvl n)
    (h : (T'.snoc (.exp b0)).isLogBelowExpB = true) (f : Lvl (n + 1)) :
    runUW orc (T'.snoc (.exp b0)) f = runUcoreWith orc (T'.snoc (.exp b0)) f := by
  rw [runUW_exp_eq, ite_eq_left_iff.mpr (fun h' => absurd h h')]

end Risch.P11b
