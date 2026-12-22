import Tool.RealForm

/-!
# ADR 0076 Q3a: `RealForm.ofTower` (untrusted display), tests

Single circular generator `E = e^{ix}` (plan A's case): the display is judged by ADR 0074's own `checkT` (exact:
`derivD(display)` and the integrand have the same encoding in `ℚ(i)(E)`). Two generators and non-trig answers:
`checkT` does not cover them yet (Q3b), so the display's derivative is compared numerically with the integrand.
Refusals: each refused shape is pinned by its message, with an honest control beside it.
-/

namespace Adr76RealForm

open Risch Risch.Printed Risch.Trig Risch.Display Risch.Tool.RealForm

/-- A plain format for pinning outputs in these tests only. Tool has no printer of its own here: main's single
DForm printer prints the display (ADR 0074's wiring). -/
partial def fmt : DExpr → String
  | .x => "x"
  | .rat q => if q.den == 1 then toString q.num else s!"({q.num}/{q.den})"
  | .pi => "pi"
  | .add a b => s!"({fmt a} + {fmt b})"
  | .mul a b => s!"{fmt a}*{fmt b}"
  | .neg a => s!"-{fmt a}"
  | .inv a => s!"1/({fmt a})"
  | .zpow a k => s!"{fmt a}^{k}"
  | .exp a => s!"exp({fmt a})"
  | .log a => s!"log({fmt a})"
  | .abs a => s!"|{fmt a}|"
  | .sin a => s!"sin({fmt a})"
  | .cos a => s!"cos({fmt a})"
  | .tan a => s!"tan({fmt a})"
  | .arctan a => s!"arctan({fmt a})"
  | _ => "?"

/-- `a + b·i`. -/
def qi (a b : ℚ) : QI := ⟨a, b⟩

/-! ## Towers -/

/-- `E = e^{ix}` over `ℚ(i)(x)`. -/
def TE : TowerK QI 1 := .snoc .base (.exp (LvlK.const ι * LvlK.x 0))
def E : LvlK QI 1 := LvlK.t 0
def c1 (a : QI) : LvlK QI 1 := LvlK.cst 1 a

/-- `t = eˣ` (real). -/
def TX : TowerK QI 1 := .snoc .base (.exp (LvlK.x 0))
def tX : LvlK QI 1 := LvlK.t 0

/-- `t₁ = eˣ`, `t₂ = e^{ix}`. -/
def T2 : TowerK QI 2 := .snoc TX (.exp (LvlK.up (LvlK.const ι * LvlK.x 0)))
def t1 : LvlK QI 2 := LvlK.up (LvlK.t 0)
def t2 : LvlK QI 2 := LvlK.t 1
def c2 (a : QI) : LvlK QI 2 := LvlK.cst 2 a

/-- A mixed exponential `e^{(1+i)x}` (refused). -/
def TM : TowerK QI 1 := .snoc .base (.exp (LvlK.const (qi 1 1) * LvlK.x 0))

def ok? (r : Except Refuse DForm) : Bool := match r with | .ok _ => true | .error _ => false
def err (r : Except Refuse DForm) : Option Refuse := match r with | .ok _ => none | .error e => some e
def show? (r : Except Refuse DForm) : String := match r with | .ok d => fmt d.main | .error e => "error: " ++ reprStr e

/-- `checkT` on the result. -/
def checks (r : Except Refuse DForm) (fD : DExpr) : Bool :=
  match r with | .ok d => checkT d fD | .error _ => false

/-- The display's derivative (central difference) equals `f` at the sample points, to `1e-6` relative. -/
def numCheck (r : Except Refuse DForm) (f : Float → Float) (pts : List Float) : Bool :=
  match r with
  | .error _ => false
  | .ok d => pts.all fun t =>
    let h := 1e-5
    match evalF (t + h) d.main, evalF (t - h) d.main with
    | some a, some b => ((a - b) / (2 * h) - f t).abs ≤ 1e-6 * (1 + (f t).abs)
    | _, _ => false

def pts : List Float := [-2.7, -1.3, -0.4, 0.3, 0.9, 1.7, 2.5, 3.6]

/-! ## Plan A's classics (sanity checks, not rules), judged by ADR 0074's `checkT` -/

/-- `∫ dx/(5 + 3 cos x) = x/4 − ½·arctan(sin x/(3 + cos x))`: the answer over `ℚ(i)(E)` is
`(−i/4)·log(E + 1/3) + (i/4)·log(E + 3)`. Item 16's winding test: `E + 1/3` winds once per period, and the display
carries the linear term instead of a jump. -/
def r53 := ofTower conjQI TE 0 [(qi 0 (-1/4), E + c1 (qi (1/3) 0)), (qi 0 (1/4), E + c1 (qi 3 0))]
def f53 : DExpr := .inv (.add (.rat 5) (.mul (.rat 3) (.cos .x)))
#guard checks r53 f53
#guard numCheck r53 (fun t => 1 / (5 + 3 * Float.cos t)) pts
-- no jump: the display is continuous across x = π (it is a smooth function; sample just either side)
#guard match r53 with
  | .ok d => match evalF (3.14159265 - 1e-4) d.main, evalF (3.14159265 + 1e-4) d.main with
    | some a, some b => (a - b).abs < 1e-3 | _, _ => false
  | .error _ => false

/-- `∫ tan x = i·x − log(E² + 1)` over `ℚ(i)(E)`; the real form is `−½·log(2 + 2·cos 2x)` (`= −log|2 cos x|`). -/
def rtan := ofTower conjQI TE (c1 ι * LvlK.up (LvlK.x 0)) [(qi (-1) 0, E ^ 2 + 1)]
#guard checks rtan (.tan .x)
#guard numCheck rtan Float.tan [-1.2, -0.5, 0.2, 0.8, 1.4, 2.0, 2.9, 4.0]

/-- `∫ sin x·cos x = −(E² + E⁻²)/8`, real form `−cos(2x)/4`. -/
def rsc := ofTower conjQI TE (-(E ^ 2 + E⁻¹ ^ 2) / 8) []
#guard checks rsc (.mul (.sin .x) (.cos .x))
#guard show? rsc == "(-1/4)*cos(2*x)"

/-- A rational part with a self-reciprocal denominator: `sin x/(2 + cos x)` (its derivative
`(1 + 2 cos x)/(2 + cos x)²`). -/
def rq := ofTower conjQI TE ((E - E⁻¹) / (c1 (qi 0 2) * (2 + (E + E⁻¹) / 2))) []
#guard ok? rq
#guard numCheck rq (fun t => (1 + 2 * Float.cos t) / (2 + Float.cos t) ^ 2) pts

-- Controls: `checkT` is not vacuous here. A wrong coefficient (`∓i/3` for `∓i/4`) and a dropped linear term
-- (the principal argument's form, which jumps at `x = π`) are both rejected.
#guard !checks (ofTower conjQI TE 0 [(qi 0 (-1/3), E + c1 (qi (1/3) 0)), (qi 0 (1/3), E + c1 (qi 3 0))]) f53
#guard !checks (.ok ⟨.mul (.rat (-1/2)) (.arctan (.mul (.sin .x) (.inv (.add (.rat 3) (.cos .x))))), []⟩) f53
#guard !checks rtan (.cot .x)

/-! ## Two generators: `∫ eˣ·sin x = eˣ·(sin x − cos x)/2` -/

/-- `v = e^{(1+i)x}/(2i(1+i)) − e^{(1−i)x}/(2i(1−i))` in `ℚ(i)(x)(eˣ)(e^{ix})`. -/
def rexs := ofTower conjQI T2
  (t1 * t2 / c2 (qi 0 2 * qi 1 1) - t1 * t2⁻¹ / c2 (qi 0 2 * qi 1 (-1))) []
#guard numCheck rexs (fun t => Float.exp t * Float.sin t) pts
#guard match rexs with
  | .ok d => pts.all fun t => match evalF t d.main with
    | some a => (a - Float.exp t * (Float.sin t - Float.cos t) / 2).abs ≤ 1e-9 * (1 + Float.exp t)
    | none => false
  | .error _ => false

/-! ## Rioboo over a real generator and over `x` -/

/-- `∫ eˣ/(1 + e^{2x}) = arctan(eˣ)`: `(−i/2)·log(t − i) + (i/2)·log(t + i)`, `t = eˣ`. -/
def rat1 := ofTower conjQI TX 0 [(qi 0 (-1/2), tX - c1 ι), (qi 0 (1/2), tX + c1 ι)]
#guard numCheck rat1 (fun t => Float.exp t / (1 + Float.exp (2 * t))) pts

/-- `∫ 1/(1 + x²) = arctan x` over `ℚ(i)(x)`. -/
def rx := ofTower conjQI .base 0
  [(qi 0 (-1/2), LvlK.x 0 - LvlK.const ι), (qi 0 (1/2), LvlK.x 0 + LvlK.const ι)]
#guard numCheck rx (fun t => 1 / (1 + t * t)) pts
#guard show? rx == "arctan(x)"
#guard show? r53 == "((1/4)*x + (-1/2)*arctan(sin(x)*1/((3 + cos(x)))))"
#guard show? rtan == "(-1/2)*log((1 + cos(2*x)))"
#guard show? rexs == "((-1/2)*cos(x)*exp(x) + (1/2)*exp(x)*sin(x))"
#guard show? rat1 == "arctan(exp(x))"

/-- `∫ 1/(x² + 2x + 2)`: a longer chain is not needed (`B | A`), but the shift is: `arctan(x + 1)`. -/
def rx2 := ofTower conjQI .base 0
  [(qi 0 (-1/2), LvlK.x 0 + LvlK.const (qi 1 (-1))), (qi 0 (1/2), LvlK.x 0 + LvlK.const (qi 1 1))]
#guard numCheck rx2 (fun t => 1 / (t * t + 2 * t + 2)) pts

/-- A real log coefficient: `∫ 2x/(x² + 1) = log|x² + 1|`. -/
def rlog := ofTower conjQI .base 0 [(1, LvlK.x 0 ^ 2 + 1)]
#guard numCheck rlog (fun t => 2 * t / (t * t + 1)) pts

/-! ## The normal form drops a constant inside a log only in a top-level log term (regression, 2026-12-22: it was
dropped inside every log; the display checks caught `cos(log(3x + 6))` and `sin x·log(½ − ½cos 2x)`) -/

def k2x : DExpr := .mul (.rat 2) .x
-- top level, constant coefficient: dropped (changes the antiderivative by a constant)
#guard fmt (D.simpTop (.mul (.rat 3) (.log k2x))) == "3*log(x)"
-- times a non-constant: kept
#guard fmt (D.simpTop (.mul (.sin .x) (.log k2x))) == "log(2*x)*sin(x)"
-- inside another function: kept
#guard fmt (D.simpTop (.cos (.log (.add (.mul (.rat 3) .x) (.rat 6))))) == "cos(log((3*x + 6)))"

/-! ## Refusals (each with its message), and honest controls -/

-- A mixed exponential is refused.
#guard err (ofTower conjQI TM 0 []) == some .mixedExp
-- Control: the same tower shape with an imaginary argument is accepted.
#guard ok? (ofTower conjQI TE 0 [])

-- An argument over `E` of degree 2 is refused (`E² + 3iE − 1`, an imaginary log coefficient).
#guard err (ofTower conjQI TE 0 [(qi 0 1, E ^ 2 + c1 (qi 0 3) * E - 1)]) == some .circDeg2
-- Control: the same factor with a real coefficient (no argument needed) is accepted.
#guard ok? (ofTower conjQI TE 0 [(1, E ^ 2 + c1 (qi 0 3) * E - 1)])

-- A root on the unit circle (`E − i`: the integrand has a real pole) is refused.
#guard err (ofTower conjQI TE 0 [(qi 0 1, E - c1 ι)]) == some .unitCircleRoot
-- Control: `E − 2i` is accepted.
#guard ok? (ofTower conjQI TE 0 [(qi 0 1, E - c1 (qi 0 2))])

end Adr76RealForm
