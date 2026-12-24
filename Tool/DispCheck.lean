import Tool.Display
import Tool.SelfCheck

/-!
# ADR 0070 U4: the numerical check of a printed formula (U3c's self-check, on the printed text)

The formula as printed (sin, cos, tan, arctan, log|…|, …) is read back by the tool's own parser and evaluated in
doubles; its central difference is compared with the integrand's value at sample points where both are finite. Used
for trigonometric answers on intervals (ADR 0070 §14.3, the lead, 2026-12-16): such a formula is checked
numerically, never "Proved in Lean".
-/

namespace Risch.Tool.DispCheck

open Risch.Tool Risch.Build

/-- `log|A|` → `log(abs(A))`, other `|A|` → `abs(A)` (the parser does not read bars). -/
def bars (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let mut out := ""
  let mut stack : List String := []
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    if c == '|' then
      -- an opening bar follows an operator, `(`, a space or `log`; a closing one follows an operand
      let prev := if out.isEmpty then ' ' else out.back
      let opening := stack.isEmpty || prev == '(' || prev == ' ' || prev == '*' || prev == '/' || prev == '+' ||
        prev == '-' || out.endsWith "log"
      if opening then
        if out.endsWith "log" then
          out := out ++ "(abs("
          stack := "))" :: stack
        else
          out := out ++ "abs("
          stack := ")" :: stack
      else
        match stack with
        | t :: r => out := out ++ t; stack := r
        | [] => out := out.push c
    else out := out.push c
    i := i + 1
  return out

/-- The printed formula, ready for the parser: ASCII, bars as `abs`. -/
def prep (disp : String) : String := bars (Display.asciiText disp)

/-- A source tree in doubles, `v` at `x`. `none` where undefined or not finite. -/
partial def evalSrc (v : String) (s : Src) (x : Float) : Option Float := do
  let r ← match s with
    | .num t => match parseNum t with
      | some q => some (Float.ofInt q.num / Float.ofNat q.den)
      | none => none
    | .ident n =>
      if n == v then some x else if n == "pi" || n == "π" then some 3.141592653589793
      else if n == "e" then some (Float.exp 1) else none
    | .paren a => evalSrc v a x
    | .add a b => return (← evalSrc v a x) + (← evalSrc v b x)
    | .sub a b => return (← evalSrc v a x) - (← evalSrc v b x)
    | .mul a b => return (← evalSrc v a x) * (← evalSrc v b x)
    | .div a b => do
      let d ← evalSrc v b x
      if d == 0 then none else return (← evalSrc v a x) / d
    | .neg a => return -(← evalSrc v a x)
    | .pow a b => return Float.pow (← evalSrc v a x) (← evalSrc v b x)
    | .app f a => do
      let y ← evalSrc v a x
      match f with
      | "sin" => some (Float.sin y) | "cos" => some (Float.cos y) | "tan" => some (Float.tan y)
      | "cot" => some (1 / Float.tan y) | "sec" => some (1 / Float.cos y) | "csc" => some (1 / Float.sin y)
      | "exp" => some (Float.exp y)
      | "log" | "ln" => if y > 0 then some (Float.log y) else none
      | "sqrt" => if y ≥ 0 then some (Float.sqrt y) else none
      | "cbrt" => if y < 0 then some (-(Float.pow (-y) (1 / 3))) else some (Float.pow y (1 / 3))
      | "∜" => if y ≥ 0 then some (Float.pow y (1 / 4)) else none
      | "abs" => some (Float.abs y)
      -- trig answers' `⌊…⌋` (read as `floor`, a known name since §28.18, so an application, not a `call`)
      | "floor" => some (Float.floor y)
      | "arctan" | "atan" => some (Float.atan y)
      -- U6 (§14.9): routed radical answers print arcsin
      | "arcsin" | "asin" => if Float.abs y ≤ 1 then some (Float.asin y) else none
      | "arccos" | "acos" => if Float.abs y ≤ 1 then some (Float.acos y) else none
      | "inv" => if y == 0 then none else some (1 / y)
      | "sinh" => some (Float.sinh y) | "cosh" => some (Float.cosh y) | "tanh" => some (Float.tanh y)
      | _ => none
    -- `⌊…⌋` prints as `floor(…)`, which the input parser does not apply (a `call`): evaluated here only
    | .call "floor" a => return Float.floor (← evalSrc v a x)
    | .call _ _ => none
  if r.isNaN || r.isInf then none else some r

/-- **The stretch rule** (ADR 0077 B2, the lead, 2026-12-23): a sample point where the integrand is defined but the
formula is undefined, at `x` and at `x ± 10⁻³`, all three (a stretch, not an isolated point such as `tan(x/2)` at an odd multiple
of π, which the sample points miss and which cannot cover all three). Such a formula is not an antiderivative on the
part of the integrand's domain it misses (for example `log(x)` for `1/x` at `x < 0`). -/
def stretchMiss (F integrand : Src) (v : String) (x : Float) : Bool :=
  -- defined = a finite value (`evalSrc` can return `some NaN` for a power of a negative number)
  let dfn (e : Src) (p : Float) : Bool := match evalSrc v e p with | some r => !r.isNaN && !r.isInf | none => false
  -- the integrand defined at the same three points (the lead, 2026-12-23): a stretch of its domain, not its edge
  [x, x + 1e-3, x - 1e-3].all (dfn integrand) && [x, x + 1e-3, x - 1e-3].all (fun p => !dfn F p)

/-- The sample points where the stretch rule fails, when the formula is defined at some sample point (a formula this
evaluator cannot read anywhere, such as a sum over roots, is not refused by it). -/
def stretchMisses (F integrand : Src) (v : String) (pts : List Float) : Nat :=
  let dfn (p : Float) : Bool := match evalSrc v F p with | some r => !r.isNaN && !r.isInf | none => false
  if pts.any dfn then (pts.filter (stretchMiss F integrand v)).length else 0

/-- **The check:** at the sample points where the integrand is finite (and not huge) and the formula is defined on
both sides, the formula's central difference matches the integrand; at least three such points, none failing; and
no point where the integrand is defined and the formula is undefined on a stretch (`stretchMisses`). -/
def check (disp : String) (integrand : Src) (v : String) (pts : List Float := SelfCheck.candidates) : Bool :=
  match parse (prep disp) with
  | .error _ => false
  | .ok F => Id.run do
    if stretchMisses F integrand v pts > 0 then return false
    let mut good := 0
    for x in pts do
      let h := 1e-5 * (1 + Float.abs x)
      match evalSrc v integrand x, evalSrc v F (x + h), evalSrc v F (x - h) with
      | some f, some a, some b =>
        if Float.abs f < 1e4 then
          let d := (a - b) / (2 * h)
          if Float.abs (d - f) > 1e-5 * (1 + Float.abs f) then return false
          good := good + 1
      | _, _, _ => pure ()
    return good ≥ 3

/-- **The final check's count** (the lead, 2026-12-22): `(agreeing, disagreeing)` sample points, where the integrand
is finite and the formula defined on both sides. A point that disagrees at step `h` is tried at `10h` and `100h`:
agreeing there, it agrees (`h` was too small for the formula's rounding, e.g. cancellation near a removable point);
a **stable** wrong value (the estimates at `h` and `10h` agree with each other, not with the integrand) disagrees;
an unstable one (a jump between `x − h` and `x + h`, or rounding noise) is not counted. So a formula whose derivative is
wrong on an interval (as `x + (2/3)·arctan(tan(3x/2))` for 1) is caught, and one that is right but badly conditioned
in doubles is not refused. -/
def counts (disp : String) (integrand : Src) (v : String) (pts : List Float := SelfCheck.candidates) : Nat × Nat :=
  match parse (prep disp) with
  | .error _ => (0, 0)
  | .ok F => Id.run do
    let mut good := 0
    let mut bad := 0
    let tol (f : Float) : Float := 1e-5 * (1 + Float.abs f)
    for x in pts do
      let deriv (h : Float) : Option Float := do
        let a ← evalSrc v F (x + h)
        let b ← evalSrc v F (x - h)
        pure ((a - b) / (2 * h))
      let h := 1e-5 * (1 + Float.abs x)
      match evalSrc v integrand x, deriv h with
      | some f, some d =>
        if Float.abs f < 1e4 then
          if Float.abs (d - f) ≤ tol f then good := good + 1 else
          match deriv (10 * h), deriv (100 * h) with
          | some d10, some d100 =>
            if Float.abs (d10 - f) ≤ 1e-4 * (1 + Float.abs f) || Float.abs (d100 - f) ≤ 1e-3 * (1 + Float.abs f) then
              good := good + 1
            else if Float.abs (d10 - d) ≤ 1e-3 * (1 + Float.abs d) then bad := bad + 1
            else pure ()
          | _, _ => pure ()
      | _, _ => pure ()
    -- the stretch rule: each such point disagrees
    return (good, bad + stretchMisses F integrand v pts)

/-- **U4c: the jump check.** The points `x₀ = (2k + 1)π/q` (`|k| ≤ 3`), where `tan(qx/2)` is undefined, at which the
integrand is finite (so continuous there) but the printed formula's one-sided values differ: there the formula is not
an antiderivative across `x₀`. A formula undefined at `x₀` itself with equal one-sided limits does not jump. -/
def jumps (disp : String) (integrand : Src) (v : String) (q : ℚ) : List Int :=
  match parse (prep disp) with
  | .error _ => []
  | .ok F =>
    let qf := Float.ofInt q.num / Float.ofNat q.den
    (List.range 7).filterMap fun i =>
      let k : Int := (i : Int) - 3
      let x0 := Float.ofInt (2 * k + 1) * 3.141592653589793 / qf
      let e := 1e-7 * (1 + Float.abs x0)
      match evalSrc v integrand (x0 - e), evalSrc v integrand (x0 + e), evalSrc v F (x0 - e), evalSrc v F (x0 + e) with
      | some fl, some fr, some a, some b =>
        if Float.abs fl < 1e4 && Float.abs fr < 1e4 && Float.abs (a - b) > 1e-4 * (1 + Float.abs a) then some k else none
      | _, _, _, _ => none


/-- **The whole-line trig branch's choice** (the lead, 2026-12-21): the sin/cos form `s` is shown instead of the proved
`tan(qx/2)` form `tform` only if it is different and not longer, passes `check` against the integrand, and has no
jump at a pole of `tan(qx/2)` (`jumps`, as the interval branch requires): the answer says "Holds for every real x",
which a display with the right derivative but a jump would not satisfy. -/
def wholeLineOk (s tform : String) (integrand : Src) (v : String) (q : ℚ) : Bool :=
  s != tform && s.length ≤ tform.length && check s integrand v && (jumps s integrand v q).isEmpty

end Risch.Tool.DispCheck
