import Risch
import Risch.P11b.Exec

/-!
# P11b checkpoint: one log level above an exp level, end to end

The lead's checkpoint (ADR 0005, "P11b draft v2", decisions of 2026-11-05) on
`ℚ(x)(eˣ)(t = log(eˣ+1))`. The run is `stepLogExpX`:
- P10's stages at the log level;
- IPP with LimitedIntegrate over `ℚ(x)(eˣ)` (`limIntExpX`: LimitedIntegrateReduce, the exp core,
  and (7.23)'s parametric RDEs `Dy + j·y = …` on `ℚ(x)` by `baseParamX`);
- P11a's run `runU` on the degree-0 remainder.

Each `int` is checked by `checkTowerIntegral`. The `no` answers are the expected ones
(polylogarithms); their soundness proofs come with the generalization (decision 8).
-/

open Risch Risch.Exp Risch.Run Risch.P11b


def T0 : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
def Texp : Tower 1 := T0.snoc (.exp x)
def θ1 : Lvl 1 := Lvl.t 0
def u1 : Lvl 1 := θ1 + 1
theorem hu1 : u1 ≠ 0 := by decide +kernel
def Tlog : Tower 2 := Texp.snoc (.log u1 hu1)
def θ : Lvl 2 := Lvl.up θ1
def t : Lvl 2 := Lvl.t 1
/-- `t·eˣ/(eˣ+1)`, `t = log(eˣ+1)`: `∫ = t²/2`. -/
def f1 : Lvl 2 := t * θ / (θ + 1)
#guard Tlog.D (t ^ 2 / 2) = f1

def run (f : Lvl 2) : RunResU Tlog :=
  stepLogExpX Texp u1 hu1 (fun f w => limIntExpX T0 x belowBase f w) (runU Texp) f

def show' : RunResU Tlog → String
  | .int v _ _ => s!"int (D v = f? {decide (Tlog.D v = f1)})"
  | .no => "no" | .undecided qs => s!"undecided {qs.length}"
  | .internalError => "internalError" | .notYetImplemented => "notYetImplemented"

#guard show' (run f1) = "int (D v = f? true)"

def X : Lvl 2 := Lvl.up (Lvl.up x)
def kindU (f : Lvl 2) : RunResU Tlog → String
  | .int v logs roots => s!"int (cert ok? {checkTowerIntegral Tlog f (certOf v logs roots)})"
  | .no => "no" | .undecided qs => s!"undecided {qs.length}"
  | .internalError => "internalError" | .notYetImplemented => "notYetImplemented"
def go (f : Lvl 2) : String := kindU f (run f)

-- integrals
#guard go f1 = "int (cert ok? true)"  -- t²/2
#guard go (t ^ 2 * θ / (θ + 1)) = "int (cert ok? true)"  -- t³/3
#guard go (t + X * θ / (θ + 1)) = "int (cert ok? true)"  -- x·t
#guard go (θ * t) = "int (cert ok? true)"  -- (θ+1)·t − θ
#guard go (Tlog.D (t / θ)) = "int (cert ok? true)"  -- t/θ
#guard go (Tlog.D (X * t ^ 2 + θ * t)) = "int (cert ok? true)"  -- x t² + θ t
-- not elementary (polylogarithms)
#guard go t = "no"  -- ∫ log(eˣ+1) = −Li₂(−eˣ)
#guard go (X * t) = "no"
-- the instrumented limited integration at the exp level (`f = Db + c·w`)
def w1 : Lvl 1 := Texp.D u1 / u1
def li (a : Lvl 1) : String :=
  match limIntExpX T0 x belowBase a w1 with
  | .sol b c => s!"sol (check {decide (a = Texp.D b + c * w1)}; c = {decide (c = 1)} or 0: {decide (c = 0)})"
  | .no => "no" | .fail => "fail"
#guard li w1 = "sol (check true; c = true or 0: false)"  -- b = 0, c = 1
#guard li (Lvl.up x) = "sol (check true; c = false or 0: true)"  -- b = x²/2, c = 0
#guard li θ1 = "sol (check true; c = false or 0: true)"  -- b = θ, c = 0
#guard li (1 / θ1) = "sol (check true; c = false or 0: true)"  -- b = −1/θ
#guard li (1 / (θ1 + 1)) = "sol (check true; c = false or 0: false)"  -- 1/(θ+1) = 1 − w: b = x, c = −1
#guard li (θ1 / (θ1 + 1) ^ 2) = "sol (check true; c = false or 0: true)"  -- = D(−1/(θ+1)), c = 0
#guard li (Lvl.up x * θ1) = "sol (check true; c = false or 0: true)"  -- (x−1)θ
#guard li (1 / Lvl.up x) = "no"  -- log x is not in ℚ(x)(eˣ), and not a multiple of w: no
