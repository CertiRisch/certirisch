import Risch
import Risch.P11b.Exec

/-!
# P11b: the parametric RDE at an exp level (`paramExpX`) and weak normalization

`Dy + f·y = g₀` over `ℚ(x)(eˣ)` through `paramExpX` (ParamRdeNormalDenominator, the special
denominator p.221 and the degree bound p.229 with their questions, LinearConstraints, ParSPDE,
NoCancel1 p.234 or the cancellation rounds (7.23) on `ℚ(x)`). Each solution found is checked
(`ok=true`); the two `no` cases have no solution in the field. The special-denominator and
degree-bound cases reach their questions, which the oracle decides (`qs=0`).
Weak normalization (Thm 6.1.1): `Dy + (2/x)·y = 0` has `y = 1/x²`, found only after it.
-/

open Risch Risch.Exp Risch.Run Risch.P11b


def T0 : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
def Texp : Tower 1 := T0.snoc (.exp x)
def θ : Lvl 1 := Lvl.t 0
def X : Lvl 1 := Lvl.up x

/-- Solve `Dy + f·y = g₀` (`c₀ = 1`) from `paramExpX`'s answer; report the solution's check. -/
def solve1 (f g0 : Lvl 1) : String :=
  match paramExpX expFam T0 x belowBase (m := 1) f ![g0] with
  | none => "fail"
  | some (ans, qs) =>
    let A := ans.A
    -- unknowns d (r of them); equations Σ_j A l (1+j) d_j = −A l 0
    match Risch.Linear.solveSel (Rat.castHom (Frac (Lvl 0))) ToRat.toRat? ans.s ans.r
        (Risch.Linear.Arr.ofMatrix fun l j => A l (Fin.natAdd 1 j))
        (Array.ofFn fun l => -A l 0) with
    | .inl dv =>
      let d := Risch.Linear.Arr.toVec ans.r dv
      let y : Lvl 1 := toL (∑ j, d j * ans.f j)
      s!"sol ok={decide (Texp.D y + f * y = g0)} r={ans.r} qs={qs.length}"
    | .inr _ => s!"no r={ans.r} qs={qs.length}"

#guard (solve1 1 θ).startsWith "sol ok=true"  -- y = θ/2
#guard (solve1 (-1) 0).startsWith "sol ok=true"  -- homogeneous: y = 0 works (c₀ = 1, g₀ = 0)
#guard (solve1 (-1) X).startsWith "sol ok=true"  -- Dy − y = x: y = −x − 1
#guard (solve1 θ θ).startsWith "sol ok=true"  -- NoCancel1: y = 1
#guard (solve1 1 (1 / θ)).startsWith "sol ok=true"  -- special denominator: y = x/θ (question −1 = s·1 + Dz/z)
#guard (solve1 (-1) θ).startsWith "sol ok=true"  -- Dy − y = θ: y = xθ (degree-bound question 1 = s + Dz/z)
#guard solve1 0 (θ / (θ + 1)) = "no r=4 qs=0"  -- y = log(θ+1) ∉ field: no
#guard solve1 0 (1 / X) = "no r=4 qs=0"  -- no
#guard (solve1 (1 / X) 1).startsWith "sol ok=true"  -- Dy + y/x = 1: y = x/2
#guard (solve1 2 (θ ^ 2)).startsWith "sol ok=true"  -- Dy + 2y = θ²: y = θ²/4
#guard (solve1 (-2) (θ ^ 2)).startsWith "sol ok=true"  -- Dy − 2y = θ²: y = xθ²

-- weak normalization at the base: `Dy + (2/x)·y = 0` has `y = 1/x²` (residue 2)
def x0 : Frac ℚ := ofL0 (Lvl.x 0)
def hasInvSq : Bool :=
  match baseParamW (m := 1) ((2 : Frac ℚ) / x0) ![(0 : Frac ℚ)] with
  | none => false
  | some ans =>
    -- is `1/x²` in the span with `c₀ = 0`: solve `A·(0, d) = 0`, `Σ dⱼ fⱼ = 1/x²` via the
    -- coefficient rows of `Σ dⱼ (fⱼ·x²)` against `1`
    let v : Fin ans.r → Frac ℚ := fun j => ans.f j * x0 ^ 2
    decide ((List.finRange ans.r).any fun j => decide (v j = 1))
#guard hasInvSq
-- negative control: without weak normalization `1/x²` is missed
#guard ((baseParamX (m := 1) ((2 : Frac ℚ) / x0) ![(0 : Frac ℚ)]).map fun a =>
    (List.finRange a.r).any fun j => decide (a.f j * x0 ^ 2 = 1)) = some false
