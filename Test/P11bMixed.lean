import Risch
import Risch.P11b.Exec

/-!
# P11b: the run on mixed towers (`runUW`), end to end

`ℚ(x)(eˣ)(log x)` (`Tel`, a log step over an exp step) and the exp step `xˣ = e^{x·log x}` over it.
The new stages each case reaches:
- **On `Tel`:** `stepLogW`, the 3-valued IPP, LimitedIntegrate at the exp level
  (LimitedIntegrateReduce, the exp core, the base parametric RDE), and P11a's run below.
- **On `xˣ`:** `stepExpR` with `rdeFromParam`, the parametric RDE at `Tel`'s log level
  (`paramPrimX`: weak normalization, the normal denominator, the bound, NoCancel1).
- **`logDeriv3` at an exp level** (decision 5) is checked directly.

Every `int` is certified by `checkTowerIntegral`; each `no` is the expected one (`Ei`, `∫ xˣ`).
The slower exp steps over `Tel` are recorded under P14 (`notes/p14-slow-inputs.md`).
-/

open Risch Risch.Exp Risch.Run Risch.P11b

def T0 : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
def Texp : Tower 1 := T0.snoc (.exp x)
def Tel : Tower 2 := Texp.snoc (.log (Lvl.up x) ((_root_.map_ne_zero _).mpr (Lvl.x_ne_zero 0)))
def θ : Lvl 2 := Lvl.up (Lvl.t 0)
def L : Lvl 2 := Lvl.t 1
def X : Lvl 2 := Lvl.up (Lvl.up x)

def kindR {n : ℕ} (T : Tower n) (f : Lvl n) : RunResU T → String
  | .int v logs roots => s!"int (cert ok? {checkTowerIntegral T f (certOf v logs roots)})"
  | .no => "no" | .undecided qs => s!"undecided {qs.length}"
  | .internalError => "internalError" | .notYetImplemented => "notYetImplemented"

def go2 (f : Lvl 2) : String := kindR Tel f (runUW expFam Tel f)

-- the draft's target class answered `notYetImplemented` before P11b
#guard go2 (θ * L + θ / X) = "int (cert ok? true)"   -- θ·log x
#guard go2 (θ * L) = "no"                            -- eˣ log x − Ei(x)
#guard go2 L = "int (cert ok? true)"                 -- x log x − x
#guard go2 (L / X) = "int (cert ok? true)"           -- (log x)²/2
#guard go2 (Tel.D (θ * L ^ 2 + X * L)) = "int (cert ok? true)"

-- an exp step over `Tel`: `ψ = xˣ`
def T3 : Tower 3 := Tel.snoc (.exp (X * L))
def ψ : Lvl 3 := Lvl.t 2
#guard kindR T3 ψ (runUW expFam T3 ψ) = "no"         -- ∫ xˣ is not elementary

-- P9b at an exp level (decision 5): `α = Dz/z` in `ℚ(x)(eˣ)`
def θ1 : Lvl 1 := Lvl.t 0
def ld (α : Lvl 1) : String :=
  match logDeriv3 expFam Texp α with
  | some (.yes z, _) => s!"yes {decide (z ≠ 0 ∧ α = Texp.D z / z)}"
  | some (.no, qs) => s!"no {qs.length}"
  | none => "none"
#guard ld 1 = "yes true"                              -- z = eˣ
#guard ld (1 / Lvl.up x) = "yes true"                 -- z = x
#guard ld (θ1 / (θ1 + 1)) = "yes true"                -- z = eˣ + 1
#guard ld (1 + 2 / Lvl.up x) = "yes true"             -- z = x²eˣ
#guard ld (1 / 2) = "no 0"                            -- e^{x/2} ∉ ℚ(x)(eˣ)
#guard ld (1 / (θ1 + 1)) = "yes true"                 -- z = eˣ/(eˣ + 1)
