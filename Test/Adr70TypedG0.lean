import Tool.Run

/-!
# ADR 0070 §28.27: typed curves with exp/log in `r`, genus 0, through ADR 0009's G0-Q (the lead, 2026-12-22)

- **Answers:** `exp(1/(3*y^2 + 1)) where y = x` (Christian Nassau's) is not elementary; `exp(y) where y² = x` is
  `(2y − 2)·exp(y)`; `log(y) where y² = x³` (a cusp, genus 0) and `x·log(y)` on it are integrals; the display is
  checked along each real branch.
- **Refusals:** genus ≥ 1 names the genus (`y² = x³ + 1`: genus 1); a curve not of the form `yⁿ = a(x)` says so
  (phase B); trig in `r` keeps the function reason.
- **The translation `(r, F) ↦ G0Input` is unproved** (ADR 0070 §29's list): until its Lean correspondence lemma, it is
  checked here numerically on every typed input of the parity set and on the inputs above. At real points `(x, y)`
  of the curve (`C7aPrint.branchPoints`), G0's source, evaluated step by step, equals the user's `r`
  (`C7aPrint.evalXY`), and, for curves of the form `c·yⁿ − b`, `yⁿ = a(x)` holds.
- **Controls:** a translation with a step's kind swapped, with `y` read as `x`, or with `a` off by one, fails the same
  check; algebraic typed inputs still go to C7a unchanged.
-/

open Risch Risch.Tool Risch.G0 Risch.Tool.C7a

namespace Risch.Tool.TestTypedG0

def r (s : String) : Outcome := run s

/-! ## Answers and refusals -/

#guard (r "exp(1/(3*y^2 + 1)) where y = x").verdict == "notElementary"
#guard (r "exp(y) where y^2 = x").verdict == "integral" && (r "exp(y) where y^2 = x").display == some "(2*y - 2)*exp(y)"
#guard (r "log(y) where y^2 = x^3").verdict == "integral"
#guard (r "x*log(y) where y^2 = x^3").verdict == "integral"
#guard (r "exp(y)/y where y^2 = x").display == some "2*exp(y)"
#guard ((r "exp(y) where y^2 = x^3 + 1").plainReason.getD "").startsWith "y² = x³ + 1 has genus 1"
#guard ((r "exp(y) where y^3 + y = x").plainReason.getD "").startsWith "With exp or log before \"where\", the curve must be"
#guard ((r "sin(y) where y^3 + y = x").plainReason.getD "").startsWith "Functions like sin aren't supported"
-- controls: algebraic typed inputs are C7a's, unchanged
#guard (r "1/(3*y^2 + 1) where y^3 + y = x^3 + 1").verdict == "notElementary"
#guard (r "y where y^2 = x").verdict == "integral" && (r "y where y^2 = x").display == some "(2/3)*x*y"

-- the reading names an existing theorem (G3), and the answers cite it
example := @Risch.G0.rischG0_sound
#guard rG0Typed.thm == "Risch.G0.rischG0_sound"
-- (rule 14, the lead's decision for Preview.4, 2026-12-24: a typed curve's answer has no claim, and no theorem is named;
-- was: main reading rischG0_sound)
#guard (r "exp(y) where y^2 = x").main.isNone && (r "exp(y) where y^2 = x").claim.kind == .noClaim
#guard (r "exp(1/(3*y^2 + 1)) where y = x").main.map (·.thm) == some "Risch.G0.rischG0_sound"

/-! ## The translation, checked numerically (until its correspondence lemma) -/

def fl (q : ℚ) : Float := Float.ofInt q.num / Float.ofNat q.den
def polyAt (p : Poly ℚ) (x : Float) : Float := ((List.range (p.natDegree + 1)).map fun j => fl (p.coeff j) * x ^ (Float.ofNat j)).sum
def lvlAt (a : Lvl 0) (x : Float) : Float := polyAt (Prod.numP a) x / polyAt (Prod.denP a) x

partial def xyAt (x y : Float) (g : Array Float) : XYExpr → Option Float
  | .x => some x
  | .y => some y
  | .gen i => g[i]?
  | .rat q => some (fl q)
  | .add a b => return (← xyAt x y g a) + (← xyAt x y g b)
  | .neg a => return -(← xyAt x y g a)
  | .mul a b => return (← xyAt x y g a) * (← xyAt x y g b)
  | .inv a => do let v ← xyAt x y g a; if v == 0 then none else some (1 / v)
  | .pow a k => return (← xyAt x y g a) ^ (Float.ofNat k)

/-- G0's source at `(x, y)`: each step's generator from its argument, then `f`. -/
def srcAt (src : Source) (x y : Float) : Option Float := do
  let mut g : Array Float := #[]
  for st in src.steps do
    let u ← xyAt x y g st.arg
    g := g.push (match st.kind with | .exp => Float.exp u | .log => if u > 0 then Float.log u else 0.0 / 0.0)
  let v ← xyAt x y g src.f
  if v.isNaN || v.isInf then none else some v

def close (a b : Float) : Bool := (a - b).abs ≤ 1e-7 * (1 + a.abs + b.abs)

/-- `RootOf(…)` read as `y` (the reference evaluator `evalXY` does not read `RootOf`). -/
partial def rootOfY : Src → Src
  | .call "RootOf" _ => .ident "y"
  | .add a b => .add (rootOfY a) (rootOfY b)
  | .sub a b => .sub (rootOfY a) (rootOfY b)
  | .mul a b => .mul (rootOfY a) (rootOfY b)
  | .div a b => .div (rootOfY a) (rootOfY b)
  | .pow a b => .pow (rootOfY a) (rootOfY b)
  | .neg a => .neg (rootOfY a)
  | .paren a => .paren (rootOfY a)
  | .app f a => .app f (rootOfY a)
  | e => e

/-- The typed input's parts: `r`'s tree and `F`. -/
def parts (s : String) : Option (Src × List (Poly ℚ)) := do
  match whereParts? s with
  | some (rS, f) =>
    let F ← match f.splitOn "=" with
      | [l, rhs] => (parseRaw s!"({l}) - ({rhs})").toOption.bind (toXYE false) |>.bind curveOfXY?
      | _ => none
    pure (← (parseRaw rS).toOption, F)
  | none =>
    let src ← (parseRaw s).toOption
    pure (src, ← (rootOfArg src).bind (toXYE false) |>.bind curveOfXY?)

/-- `(compared points, disagreements)` of a translation against the input, at the curve's real points. -/
def check (s : String) (perturb : Source × ℕ × Lvl 0 → Source × ℕ × Lvl 0 := id) : ℕ × ℕ := Id.run do
  let some (rSrc, F) := parts s | return (0, 0)
  let (fx?, steps) := ((tyXY rSrc).run).run #[]
  let some fx := fx? | return (0, 0)
  let radical := (g0Typed? rSrc F).map perturb
  let src := match radical with | some (src, _, _) => src | none => (perturb (⟨steps.toList, fx⟩, 0, 0)).1
  let mut good := 0
  let mut bad := 0
  for (x, y) in C7aPrint.branchPoints (fibreAt F) do
    match srcAt src x y, C7aPrint.evalXY (rootOfY rSrc) x y with
    | some a, some b => if close a b then good := good + 1 else bad := bad + 1
    | _, _ => pure ()
    match radical with
    | some (_, n, a) => if !close (y ^ (Float.ofNat n)) (lvlAt a x) then bad := bad + 1
    | none => pure ()
  return (good, bad)

def ok (s : String) : Bool := let (g, b) := check s; g ≥ 3 && b == 0

-- every typed input of the parity set
#guard ok "y/x where y^2 = x^3 - x"
#guard ok "x*y where y^3 = x + 1"
#guard ok "y/x where x*y^2 = 1"
#guard ok "x*RootOf(y^3 - x - 1)"
#guard ok "y/x where y^3 + y^2 - x^3 - x^2 = 0"
#guard ok "1/(3*y^2 + 1) where y^3 + y = x^3 + 1"
-- the exp/log inputs
#guard ok "exp(1/(3*y^2 + 1)) where y = x"
#guard ok "exp(y) where y^2 = x"
#guard ok "log(y) where y^2 = x^3"
#guard ok "x*log(y) where y^2 = x^3"
#guard ok "exp(y)/y where y^2 = x"
#guard ok "log(y)*exp(x*y) where y^2 = x^2 + 1"

/-! ## Controls: wrong translations fail the same check -/

def swapKind (v : Source × ℕ × Lvl 0) : Source × ℕ × Lvl 0 :=
  match v.1.steps with
  | st :: rest => ({ v.1 with steps := { st with kind := if st.kind == .exp then .log else .exp } :: rest }, v.2)
  | [] => v
partial def yToX : XYExpr → XYExpr
  | .y => .x
  | .add a b => .add (yToX a) (yToX b)
  | .neg a => .neg (yToX a)
  | .mul a b => .mul (yToX a) (yToX b)
  | .inv a => .inv (yToX a)
  | .pow a k => .pow (yToX a) k
  | e => e
def yAsX (v : Source × ℕ × Lvl 0) : Source × ℕ × Lvl 0 :=
  ({ v.1 with steps := v.1.steps.map fun st => { st with arg := yToX st.arg }, f := yToX v.1.f }, v.2)
def aOff (v : Source × ℕ × Lvl 0) : Source × ℕ × Lvl 0 := (v.1, v.2.1, v.2.2 + 1)

#guard (check "exp(y) where y^2 = x" swapKind).2 > 0
#guard (check "log(y) where y^2 = x^3" swapKind).2 > 0
#guard (check "exp(y) where y^2 = x" yAsX).2 > 0
#guard (check "y/x where y^2 = x^3 - x" yAsX).2 > 0
#guard (check "log(y) where y^2 = x^3" aOff).2 > 0
#guard (check "x*y where y^3 = x + 1" aOff).2 > 0

end Risch.Tool.TestTypedG0
