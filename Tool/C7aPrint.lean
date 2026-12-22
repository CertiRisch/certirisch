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
  `(t, y₀)`, at two step sizes; points where the two disagree are ill-conditioned in doubles and skipped, and of the
  rest none may fail and at least `minGood` (6), spread over the defined points, must pass (§29.17b);
- **the round trip** (`displayOkXY`): the printed formula against its exact form at the same points `(t, y₀)`, with
  `log u` read as `log|u|` (as `RoundTrip.displayOk` in `x` alone); points where either form's second difference
  along the branch shows rounding noise are skipped, with the same rule for the rest.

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

/-- The least number of accepted points for a check that skips ill-conditioned points (lead, 2026-12-21: such a check
must still rest on at least six points spread over the interval; with fewer, the answer stays proved and is not
printed). Shared by the branch check, the round trip in `x` and `y` and `C7aRootSum`'s checks. -/
def minGood : Nat := 6

/-- The spread rule: the accepted points span (largest minus smallest) at least half of what the defined points span
(the points where everything is defined: accepted, failed or skipped). Relative, not absolute, so that a display defined
only on a short interval (`(0, 1)` for 1.1.3.4:880's exact form) can pass, while accepted points bunched in one part of
the interval, the rest skipped, cannot. -/
def spreadOk (good defined : List Float) : Bool :=
  let span (xs : List Float) : Float := xs.foldl max (-1e300) - xs.foldl min 1e300
  !good.isEmpty && 2 * span good ≥ span defined

/-- A classification `(accepted, failed, skipped)` passes: no point failed, at least `minGood` accepted, spread over
the defined ones (`spreadOk`). -/
def passes (r : List Float × List Float × List Float) : Bool :=
  r.2.1.isEmpty && r.1.length ≥ minGood && spreadOk r.1 (r.1 ++ r.2.1 ++ r.2.2)

/-- **The branch check's points, classified** `(accepted, failed, skipped)`, each by its `x` (ADR 0065 §29.17b; the
lead, 2026-12-21: the root-sum check's two-step rule, for consistency). At every point `(t, y₀)` of `branchPoints` where
the integrand is finite (and not huge) and the formula is defined along the branch, the formula's central difference
along the branch (`y` followed to `t ± h/2` and `t ± h` by Newton's method), extrapolated by Richardson, is taken at the
two step sizes `1e-6·(1 + |t|)` and `1e-4·(1 + |t|)`. If the two disagree by more than `1e-5·(1 + |f|)`, the point is
ill-conditioned in doubles and is skipped; otherwise it is accepted when the derivative is the integrand (to the same
tolerance) and failed when not. A formula that does not parse: no points. -/
def branchClassify (disp : String) (integrand : Src) (fib : ℚ → Poly ℚ) (fibF : Float → List Float) :
    List Float × List Float × List Float :=
  match parse (DispCheck.prep disp) with
  | .error _ => ([], [], [])
  | .ok G => Id.run do
    let mut good : List Float := []
    let mut bad : List Float := []
    let mut skip : List Float := []
    for (x, y₀) in branchPoints fib do
      let cd (h : Float) : Option Float := do
        let yp ← newton (fibF (x + h)) y₀ 1e-2
        let ym ← newton (fibF (x - h)) y₀ 1e-2
        pure (((← evalXY G (x + h) yp) - (← evalXY G (x - h) ym)) / (2 * h))
      let deriv (h : Float) : Option Float := do pure ((4 * (← cd (h / 2)) - (← cd h)) / 3)
      match evalXY integrand x y₀, deriv (1e-6 * (1 + Float.abs x)), deriv (1e-4 * (1 + Float.abs x)) with
      | some f, some d1, some d2 =>
        let tol := 1e-5 * (1 + Float.abs f)
        if Float.abs f < 1e4 then
          if Float.abs (d1 - d2) ≤ tol then
            if Float.abs (d1 - f) > tol then bad := x :: bad else good := x :: good
          else skip := x :: skip
      | _, _, _ => pure ()
    return (good.reverse, bad.reverse, skip.reverse)

/-- **The branch check.** `disp`: the printed formula; `integrand`: the user's `r(x, y)`; `fib t = F(t, ·)` over `ℚ`;
`fibF x` its coefficients at a double `x`. The points of `branchClassify` pass (`passes`): none failed, at least
`minGood` accepted, spread over the defined ones. -/
def branchCheck (disp : String) (integrand : Src) (fib : ℚ → Poly ℚ) (fibF : Float → List Float) : Bool :=
  passes (branchClassify disp integrand fib fibF)

/-- **The round trip's points, classified** `(accepted, failed, skipped)`, each by its `x` (ADR 0065 §29.17b; the lead,
2026-12-21: a shifted-point test). At every point `(t, y)` of `branchPoints` where both forms are defined at `t` and at
`t ± δ` along the branch (`δ = 1e-7·(1 + |t|)`, `y` followed by Newton's method), with `log u` read as `log|u|` on both
(`RoundTrip.absLogs`): if either form's second difference `g(t + δ) − 2·g(t) + g(t − δ)` exceeds a tenth of the
tolerance `1e-9·(1 + |e(t)|)`, its value at `t` is rounding noise in doubles (a smooth function's second difference
is of order `δ²`), and the point is skipped; otherwise it is accepted when the two forms agree to the tolerance and
failed when not. A wrong but well-conditioned form is smooth, so it is compared, not skipped. -/
def displayClassify (display exact : String) (fib : ℚ → Poly ℚ) (fibF : Float → List Float) :
    List Float × List Float × List Float := Id.run do
  let some d := (parse (DispCheck.prep display)).toOption.map RoundTrip.absLogs | return ([], [], [])
  let some e := (parse (DispCheck.prep exact)).toOption.map RoundTrip.absLogs | return ([], [], [])
  let mut good : List Float := []
  let mut bad : List Float := []
  let mut skip : List Float := []
  for (x, y) in branchPoints fib do
    let δ := 1e-7 * (1 + Float.abs x)
    let vals : Option (Float × Float × Float × Float × Float × Float) := do
      let yp ← newton (fibF (x + δ)) y 1e-2
      let ym ← newton (fibF (x - δ)) y 1e-2
      pure (← evalXY d x y, ← evalXY e x y, ← evalXY d (x + δ) yp, ← evalXY d (x - δ) ym,
        ← evalXY e (x + δ) yp, ← evalXY e (x - δ) ym)
    match vals with
    | some (a, b, ap, am, bp, bm) =>
      let tol := 1e-9 * (1 + b.abs)
      if (ap - 2 * a + am).abs > tol / 10 || (bp - 2 * b + bm).abs > tol / 10 then skip := x :: skip
      else if (a - b).abs > tol then bad := x :: bad
      else good := x :: good
    | none => pure ()
  return (good.reverse, bad.reverse, skip.reverse)

/-- **The round trip in `x` and `y`:** the display against its exact form along the branches (`displayClassify`),
passing (`passes`): none failed, at least `minGood` accepted, spread over the defined ones. -/
def displayOkXY (display exact : String) (fib : ℚ → Poly ℚ) (fibF : Float → List Float) : Bool :=
  passes (displayClassify display exact fib fibF)

end Risch.Tool.C7aPrint
