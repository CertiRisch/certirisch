import Risch

/-!
# P10c acceptance test: `∫ log(log x)` answers `notElementary` (ADR 0005 P10.3 item 5, P10c)

On `ℚ(x)(t = log x)(s = log t)`, `risch` runs every stage with computed outputs (no stand-ins):
- IPP's reduce step at level 2;
- LimitedIntegrate(`1`, `1/(x log x)`) at level 1, which answers `sol` with F-1. The pipeline's
  Liouvillian rounds use the level-0 oracle;
- `down` to `∫ −1/log x`;
- the residue exit at level 1.

`risch_sound` then gives `¬ HasElementaryIntegralAnyConstants` in every realization.
**Honest control:** `∫ Ds = ∫ 1/(x log x)` answers `integral`.

**Time:** 37 s interpreted with O3 and O4 (2026-11-03; 474 s before, ADR 0005 "P10c status 4"),
against the lead's 5-minute bound. Signed off as complete (computed path, no stand-ins; "P10c
status 5"). The same check is also in the opt-in compiled tool `lake exe slowtests`.
-/

namespace Risch.Test.P10cAccept

open Risch

def T0 : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
def T1 : Tower 1 := T0.snoc (.log x (Lvl.x_ne_zero 0))
def t : Lvl 1 := Lvl.t 0
/-- `ℚ(x)(log x)(log log x)`; `t ≠ 0` is `Lvl.t_ne_zero` (proved in `Risch/Tower/Level.lean`). -/
def T2 : Tower 2 := T1.snoc (.log t (Lvl.t_ne_zero 0))
def s : Lvl 2 := Lvl.t 1

def kind {n : ℕ} {T : Tower n} {f : Lvl n} : RischResult T f → String
  | .integral _ _ => "integral"
  | .notElementary => "notElementary"
  | .unknown .internalError => "internalError"
  | .unknown .notYetImplemented => "notYetImplemented"
  | .unknown _ => "unknown"
  | .invalidTower _ => "invalidTower"

#guard kind (risch T2 s) == "notElementary"
-- honest control
#guard kind (risch T2 (T2.D s)) == "integral"

end Risch.Test.P10cAccept
