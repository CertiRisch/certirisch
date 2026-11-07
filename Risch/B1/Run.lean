import Risch.B1.Comb
import Risch.Structure.Statements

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
