import Risch.B1.Comb
import Risch.Structure.Statements

/-!
# B1 (ADR 0007, signed off 2026-11-07): D5 and D6, the run with the combined family and the tower check

`rischB` is the run on every tower with the combined family (`runUW combFam`, D4c), its
certificate checked; `rischW` checks the tower first. Ported verbatim from the signed-off draft v3
(ADR 0007 Appendix A), stage P2 of the approved proof plan. The switch (D7, `risch := rischW`) is
stage P3; until then `risch` is unchanged.
-/

namespace Risch.B1

open Risch Risch.Exp Risch.Run Risch.P11b

/-- **D5.** The run on every tower with the combined family (D4c; v1: the B1 family alone), its
certificate checked (as `risch'` with `expFam`). -/
def rischB {n : ℕ} (T : Tower n) (f : Lvl n) : RischResult T f :=
  match runUW combFam T f with
  | .int v logs roots =>
    if h : checkTowerIntegral T f (certOf v logs roots) = true then
      .integral (certOf v logs roots) h
    else .unknown .internalError
  | .no => .notElementary
  | .undecided qs =>
    if h : qs ≠ [] then .unknown (.parametricLogDeriv qs h) else .unknown .internalError
  | .internalError => .unknown .internalError
  | .notYetImplemented => .unknown .notYetImplemented

/-- **D6.** The tower check, then `rischB` (as `rischV` with `risch'`). -/
def rischW {n : ℕ} (T : Tower n) (f : Lvl n) : RischResult T f :=
  match checkTower T with
  | .regular => rischB T f
  | .relation w => .invalidTower w
  | .failed => .unknown .internalError

end Risch.B1
