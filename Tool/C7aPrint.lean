import Tool.DispCheck
import Tool.RoundTrip
import Tool.RealRoots

/-!
# ADR 0065 C7a: the numeric checks of a typed curve's printed answer (untrusted, display only)

A typed curve's answer (`r where F(x, y) = 0`) is printed in `x` and the curve's `y`. Its checks run along the curve's
real branches (the lead, 2026-12-20: step 1 of the printing plan, ADR 0065 §29.16):
- **the branch check** (`branchCheck`): at sample points `x = t`, the real roots `y₀` of `F(t, ·)` are isolated exactly
  by Sturm sequences over `ℚ` (`RealRoots.realRoots`); each branch is followed to `t ± h` by Newton's method on
  `F(t ± h, ·)` from `y₀`; the printed formula's central difference along the branch is compared with the integrand at
  `(t, y₀)`. Every branch at every sample point where both are defined must pass, at least three in all;
- **the round trip** (`displayOkXY`): the printed formula against its exact form at the same points `(t, y₀)`, with
  `log u` read as `log|u|` (as `RoundTrip.displayOk` in `x` alone).

Nothing here is trusted: a formula that fails is not printed (the answer is still proved; only its printing is
withheld). `evalXY` is `DispCheck.evalSrc` with a second variable `y` (a copy: `evalSrc` is the main session's, with one
variable).
-/

namespace Risch.Tool.C7aPrint

open Risch Risch.Build Risch.Tool

/-- A source tree in doubles, with `x` and `y`. `none` where undefined or not finite (as `DispCheck.evalSrc`). -/
partial def evalXY (s : Src) (x y : Float) : Option Float := do
  let r ← match s with
    | .num t => match parseNum t with
      | some q => some (Float.ofInt q.num / Float.ofNat q.den)
      | none => none
    | .ident n =>
      if n == "x" then some x else if n == "y" then some y
      else if n == "pi" || n == "π" then some 3.141592653589793 else if n == "e" then some (Float.exp 1) else none
    | .paren a => evalXY a x y
    | .add a b => return (← evalXY a x y) + (← evalXY b x y)
    | .sub a b => return (← evalXY a x y) - (← evalXY b x y)
    | .mul a b => return (← evalXY a x y) * (← evalXY b x y)
    | .div a b => do
      let d ← evalXY b x y
      if d == 0 then none else return (← evalXY a x y) / d
    | .neg a => return -(← evalXY a x y)
    | .pow a b => return Float.pow (← evalXY a x y) (← evalXY b x y)
    | .app f a => do
      let u ← evalXY a x y
      match f with
      | "exp" => some (Float.exp u)
      | "log" | "ln" => if u > 0 then some (Float.log u) else none
      | "sqrt" => if u ≥ 0 then some (Float.sqrt u) else none
      | "cbrt" => if u < 0 then some (-(Float.pow (-u) (1 / 3))) else some (Float.pow u (1 / 3))
      | "∜" => if u ≥ 0 then some (Float.pow u (1 / 4)) else none
      | "abs" => some (Float.abs u)
      | "arctan" | "atan" => some (Float.atan u)
      | "inv" => if u == 0 then none else some (1 / u)
      | _ => none
    | .call _ _ => none
  if r.isNaN || r.isInf then none else some r

/-- `Σ cᵢ·yⁱ` at `y` (`cs` lowest degree first). -/
def hornerF (cs : List Float) (y : Float) : Float := cs.foldr (fun c acc => acc * y + c) 0

/-- The derivative's coefficients. -/
def derivF (cs : List Float) : List Float := (cs.zipIdx.drop 1).map fun (c, i) => c * Float.ofNat i

/-- A root of `Σ cᵢ·yⁱ` near `y₀` by Newton's method: `none` unless it converges and stays within `tol` of `y₀`. -/
def newton (cs : List Float) (y₀ tol : Float) : Option Float := Id.run do
  let ds := derivF cs
  let mut y := y₀
  for _ in [0:40] do
    let d := hornerF ds y
    if d == 0 then return none
    y := y - hornerF cs y / d
  let scale := cs.foldl (fun m c => max m (Float.abs c)) 1
  if (y - y₀).abs > tol || (hornerF cs y).abs > 1e-9 * scale * (1 + Float.abs y) ^ (Float.ofNat cs.length) then none
  else some y

/-- The sample points (rationals, so that the branches at them are isolated exactly). -/
def branchSamples : List ℚ :=
  [-37/10, -23/10, -29/20, -61/100, 37/100, 83/100, 131/100, 137/50, 413/100, 69/10, -93/100, -71/100, -21/50,
   -17/100, 2/25, 21/100, 23/50, 29/50, 69/100, 47/50, 28/25, 173/100, -107/100, -121/100, -34/25, -153/100,
   -46/25, 107/100, 121/100, 34/25, 153/100, 46/25]

/-- The points `(t, y₀)` on the curve's real branches over `branchSamples`, with `y₀` to `1e-12`, leaving out points where
two real roots are within `1e-6` (near a branch point, where following a branch is unreliable). `fib t` is `F(t, ·)`. -/
def branchPoints (fib : ℚ → Poly ℚ) : List (Float × Float) :=
  branchSamples.flatMap fun t =>
    let p := fib t
    if p.natDegree = 0 then [] else
    let rs := (RealRoots.realRoots p (1 / 1000000000000)).map fun r => Float.ofInt r.num / Float.ofNat r.den
    let close := (rs.zip (rs.drop 1)).any fun (a, b) => (b - a).abs < 1e-6
    if close then [] else rs.map fun y => (Float.ofInt t.num / Float.ofNat t.den, y)

/-- **The branch check.** `disp`: the printed formula; `integrand`: the user's `r(x, y)`; `fib t = F(t, ·)` over `ℚ`;
`fibF x` its coefficients at a double `x`. At every point `(t, y₀)` of `branchPoints` where the integrand is finite
(and not huge) and the formula is defined on both sides of the branch, the central difference along the branch matches
the integrand; at least three such points, none failing. -/
def branchCheck (disp : String) (integrand : Src) (fib : ℚ → Poly ℚ) (fibF : Float → List Float) : Bool :=
  match parse (DispCheck.prep disp) with
  | .error _ => false
  | .ok G => Id.run do
    let mut good := 0
    for (x, y₀) in branchPoints fib do
      let h := 1e-5 * (1 + Float.abs x)
      match newton (fibF (x + h)) y₀ 1e-2, newton (fibF (x - h)) y₀ 1e-2 with
      | some yp, some ym =>
        match evalXY integrand x y₀, evalXY G (x + h) yp, evalXY G (x - h) ym with
        | some f, some a, some b =>
          if Float.abs f < 1e4 then
            let d := (a - b) / (2 * h)
            if Float.abs (d - f) > 1e-5 * (1 + Float.abs f) then return false
            good := good + 1
        | _, _, _ => pure ()
      | _, _ => pure ()
    return good ≥ 3

/-- **The round trip in `x` and `y`:** the display against its exact form, equal (to `1e-9` relative) at every branch
point where both are defined, at least three, with `log u` read as `log|u|` on both (`RoundTrip.absLogs`). -/
def displayOkXY (display exact : String) (fib : ℚ → Poly ℚ) : Bool := Id.run do
  let some d := (parse (DispCheck.prep display)).toOption.map RoundTrip.absLogs | return false
  let some e := (parse (DispCheck.prep exact)).toOption.map RoundTrip.absLogs | return false
  let mut good := 0
  for (x, y) in branchPoints fib do
    match evalXY d x y, evalXY e x y with
    | some a, some b =>
      if (a - b).abs > 1e-9 * (1 + b.abs) then return false
      good := good + 1
    | _, _ => pure ()
  return good ≥ 3

end Risch.Tool.C7aPrint
