import Risch
import Risch.P11b.Exec

/-!
# P11b: the parametric RDE at a log level for any `f` (`paramPrimX`)

`Dy + f·y = g₀` over `ℚ(x)(log x)` through `paramPrimX`: ParamRdeNormalDenominator, LinearConstraints,
ParamRdeBoundDegreePrim (p.227, with LimitedIntegrate and P9b on `ℚ(x)`), ParSPDE, then NoCancel1
(p.234) or the primitive rounds (7.22) with `b ≠ 0`. Each solution found is checked; the two `no`
cases (`Ei`, `log log x`) have none in the field.
-/

open Risch Risch.Exp Risch.Run Risch.P11b


def T0 : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
def Tl : Tower 1 := T0.snoc (.log x (Lvl.x_ne_zero 0))
def t : Lvl 1 := Lvl.t 0
def X : Lvl 1 := Lvl.up x

def solveP (f g0 : Lvl 1) : String :=
  letI : Differential (Lvl 0) := ⟨T0.D⟩
  match paramPrimX (Q := PLDQ T0) (T0.D x / x) (fun a w => some (limitedIntegrateX T0 a w, []))
      (fun a => some (logDerivX T0 a, [])) belowBase (m := 1) (ofL f) ![ofL g0] with
  | none => "fail"
  | some (ans, qs) =>
    let A := ans.A
    match Risch.Linear.solveSel (Rat.castHom (Frac (Lvl 0))) ToRat.toRat? ans.s ans.r
        (Risch.Linear.Arr.ofMatrix fun l j => A l (Fin.natAdd 1 j))
        (Array.ofFn fun l => -A l 0) with
    | .inl dv =>
      let d := Risch.Linear.Arr.toVec ans.r dv
      let y : Lvl 1 := toL (∑ j, d j * ans.f j)
      s!"sol ok={decide (Tl.D y + f * y = g0)} r={ans.r} qs={qs.length}"
    | .inr _ => s!"no r={ans.r} qs={qs.length}"

#guard (solveP 1 (t + 1 / X)).startsWith "sol ok=true"  -- y = t
#guard (solveP 1 t).startsWith "no"  -- Ei: no
#guard (solveP (1 / X) (1 / X + t / X)).startsWith "sol ok=true"  -- y = t
#guard (solveP (2 * t / X) (2 * t / X + 2 * t ^ 3 / X)).startsWith "sol ok=true"  -- NoCancel1: y = t²
#guard (solveP (-1 / X) 1).startsWith "sol ok=true"  -- bound question: y = x·t
#guard (solveP 0 (t / X)).startsWith "sol ok=true"  -- y = t²/2
#guard (solveP 0 (1 / (X * t))).startsWith "no"  -- log log x: no
#guard (solveP 0 1).startsWith "sol ok=true"  -- y = x
#guard (solveP (2 / X) 0).startsWith "sol ok=true"  -- weak normalization: y = 0 (and 1/x² in the span)
