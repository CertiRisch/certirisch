import Risch

/-!
# P11a (1): the RDE at a log level below an exp step

* The stages (`Risch/Exp/LogLevel.lean`): `cancelPrimStageX` on honest inputs and on forged
  oracle answers (a wrong `z`, a wrong or too-high `p`, a wrong level-below solution), and
  `boundPrimX`.
* P9b (`logDerivO` at `ℚ(x)` and at a log level): honest yes/no, and non-integer residues.
* The run `runU` on `ℚ(x)(log x)(eˣ)` (it answered `internalError` before):
  - `∫ log x · eˣ` is **no**; `∫ eˣ/x` is **no**; `∫ eˣ/log x` is **no**;
  - `∫ (log x + 1/x)·eˣ = eˣ log x` is `int`, and `∫ (log² x + 2 log x/x)·eˣ = eˣ log² x`;
  - each `int` certificate passes `checkTowerIntegral`, and a wrong `v` is rejected.
-/

namespace Risch.Test.RunULog

open Risch Risch.Exp Risch.Run Risch.Rde

/-! ### `cancelPrimStageX` (p.212) over `ℚ(x)` -/

section Stage

local instance : Differential (Lvl 0) := ⟨Tower.base.D⟩

def x : Lvl 0 := Lvl.x 0
def C (a : Lvl 0) : Poly (Lvl 0) := CompPoly.CPolynomial.C a
def t : Poly (Lvl 0) := CompPoly.CPolynomial.X

def isSol (q : Poly (Lvl 0)) : SolOut (Poly (Lvl 0)) → Bool
  | .sol q' => decide (q' = q) | _ => false
def isRej : SolOut (Poly (Lvl 0)) → Bool | .reject => true | _ => false
def isNo : SolOut (Poly (Lvl 0)) → Bool | .no => true | _ => false

def noRde : Lvl 0 → Option (Lvl 0) := fun _ => none

-- `Dt = 1/x` (log x), `b = 1/x = Dx/x`, `c = 1`: `p = x²/2` (`Dp = x = z·c`), `q = x/2`.
#guard isSol (C (x / 2)) (cancelPrimStageX (1 / x) (1 / x) (.yes x) (some (C (x ^ 2 / 2))) noRde 1 0)
-- forged `z` (`1/x ≠ D(x²)/x²`): reject
#guard isRej (cancelPrimStageX (1 / x) (1 / x) (.yes (x ^ 2)) (some (C (x ^ 2 / 2))) noRde 1 0)
-- forged `z = 0` (degenerate): reject
#guard isRej (cancelPrimStageX (1 / x) 0 (.yes 0) (some 0) noRde 1 0)
-- forged `p` (`D(x²) ≠ x`): reject
#guard isRej (cancelPrimStageX (1 / x) (1 / x) (.yes x) (some (C (x ^ 2))) noRde 1 0)
-- no integral: `no`
#guard isNo (cancelPrimStageX (1 / x) (1 / x) (.yes x) none noRde 1 0)
-- `Dt = 1`: `p = t` solves `Dp = 1 = x·(1/x)`; `deg p = 1` is above the bound `n = 0`: reject;
-- with `n = 1` the answer is `t/x`
#guard isRej (cancelPrimStageX 1 (1 / x) (.yes x) (some t) noRde (C (1 / x)) 0)
#guard isSol (C (1 / x) * t) (cancelPrimStageX 1 (1 / x) (.yes x) (some t) noRde (C (1 / x)) 1)

-- The loop (`b = 1` is not a log derivative): `Ds + s = 1` has `s = 1`, so `q = 1` for `c = 1`.
def rdeOk : Lvl 0 → Option (Lvl 0) := fun γ => some γ
#guard isSol 1 (cancelPrimStageX (1 / x) 1 .no none rdeOk 1 0)
-- a wrong level-below solution (`s = 2`): reject
#guard isRej (cancelPrimStageX (1 / x) 1 .no none (fun _ => some 2) 1 0)
-- a level-below "no": `no`
#guard isNo (cancelPrimStageX (1 / x) 1 .no none noRde 1 0)
-- `deg c` above the bound: `no`
#guard isNo (cancelPrimStageX (1 / x) 1 .no none rdeOk t 0)
-- `c = 0`: the zero solution
#guard isSol 0 (cancelPrimStageX (1 / x) 1 .no none noRde 0 0)

-- `boundPrimX`: `deg b > deg a` gives `deg c − deg b`; `deg b = deg a − 1` takes the oracle's `m`
#guard boundPrimX (C 1) (t ^ 2) 5 .no .no .no = 3
#guard boundPrimX t (C 1) 2 (.yes 7 0) .no .no = 7
#guard boundPrimX t (C 1) 2 .no .no .no = 2
#guard boundPrimX (C 1) (C 1) 2 .no (.yes 1) (.yes 4 0) = 4
#guard boundPrimX (C 1) (C 1) 2 .no .no (.yes 4 0) = 3

end Stage

/-! ### P9b -/

def sm {k : Type} : Option (LogDerivAns k) → String
  | some (.yes _) => "yes" | some .no => "no" | none => "none"

def x0 : Lvl 0 := Lvl.x 0
#guard sm (logDerivO Tower.base (2 * x0 / (x0 ^ 2 + 1))) = "yes"
#guard sm (logDerivO Tower.base (-3 / x0)) = "yes"
#guard sm (logDerivO Tower.base (1 / (2 * x0))) = "no"   -- residue 1/2
#guard sm (logDerivO Tower.base x0) = "no"               -- polynomial part
#guard sm (logDerivO Tower.base (1 / x0 ^ 2)) = "no"     -- non-simple part
#guard sm (logDerivO Tower.base 0) = "yes"

def TL : Tower 1 := Tower.base.snoc (.log x0 (Lvl.x_ne_zero 0))
def L : Lvl 1 := Lvl.t 0
def X : Lvl 1 := Lvl.up x0
#guard sm (logDerivO TL (1 / (X * L))) = "yes"                    -- D(log x)/log x
#guard sm (logDerivO TL (1 / X + 2 / (X * L))) = "yes"            -- z = x·log² x
#guard sm (logDerivO TL (-3 / (X * L) + 2 * X / (X ^ 2 + 1))) = "yes"
#guard sm (logDerivO TL (1 / (2 * X * L))) = "no"                 -- residue 1/2
#guard sm (logDerivO TL (1 / L)) = "no"                           -- residue x, not constant
#guard sm (logDerivO TL L) = "no"                                 -- polynomial part in t
#guard sm (logDerivO TL (1 / (X * L ^ 2))) = "no"                 -- non-simple part
#guard sm (logDerivO TL (1 / (2 * X))) = "no"                     -- the level below says no

/-! ### `runU` on `ℚ(x)(log x)(eˣ)` -/

def T : Tower 2 := TL.snoc (.exp X)
def θ : Lvl 2 := Lvl.t 1
def Lu : Lvl 2 := Lvl.up L
def Xu : Lvl 2 := Lvl.up X

def summary {n : ℕ} {T : Tower n} : RunResU T → String
  | .int _ _ _ => "int" | .no => "no" | .undecided _ => "undecided"
  | .internalError => "internalError" | .notYetImplemented => "notYetImplemented"
def certOk {n : ℕ} (T : Tower n) (f : Lvl n) : Bool := match runU T f with
  | .int v logs roots => checkTowerIntegral T f (certOf v logs roots) | _ => false

#guard summary (runU T (Lu * θ)) = "no"
#guard summary (runU T (θ / Xu)) = "no"
#guard summary (runU T (θ / Lu)) = "no"
#guard certOk T ((Lu + 1 / Xu) * θ)
#guard certOk T (Lu ^ 2 * θ + 2 * Lu / Xu * θ)
-- control: a wrong `v` is rejected, the right one accepted
#guard !checkTowerIntegral T ((Lu + 1 / Xu) * θ) (certOf (2 * Lu * θ) [] [])
#guard checkTowerIntegral T ((Lu + 1 / Xu) * θ) (certOf (Lu * θ) [] [])

/-! ### In-field derivatives at a log level (regression: `derivX` gave a wrong "none")

`∫ 1/x = t` lies in `ℚ(x)(log x)`, but the log-tower run writes it as a new `log x`. `derivLog`
read any log part as "not in the field", so `derivX TL (1/x)` was `none` (found while writing
`derivX_spec`). It now solves `Dy = γ` with `rdeLog`. -/

def dsm {A Q : Type} : Ans3 A Q → String | .some _ => "some" | .none => "none" | .undecided _ => "undecided"
#guard dsm (derivX TL (1 / X)) = "some"
#guard match derivX TL (1 / X) with | .some v => decide (TL.D v = 1 / X) | _ => false
#guard dsm (derivX TL (L / X)) = "some"                -- `D(t²/2)`
-- controls: `1/(x·t)` (`= D log t`) and `t` (`∫ t = x·t − x`, in the field) / `1/t` (not)
#guard dsm (derivX TL (1 / (X * L))) = "none"
#guard dsm (derivX TL L) = "some"
#guard dsm (derivX TL (1 / L)) = "none"

end Risch.Test.RunULog
