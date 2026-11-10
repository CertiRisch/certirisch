import Risch.Route.XY

/-!
# ADR 0014, R1: tests of `toXY` (F1–F3)

From ADR 0014's Appendix B (signed off 2026-11-10): the `toXY` part, unchanged, and the
`toXY` guards of its routing tests. Each problem is compared as a printed string; the radicand
separately (`ra`). The routing tests come with R2.
-/



namespace Risch.Route.Tests

open Risch Risch.Build Risch.G0 Risch.G0.Sub Risch.Route

def sx : XYExpr → String
  | .x => "x" | .y => "y" | .gen i => s!"g{i}" | .rat q => s!"{q}"
  | .add a b => s!"({sx a} + {sx b})" | .neg a => s!"-{sx a}"
  | .mul a b => s!"{sx a}*{sx b}" | .inv a => s!"1/({sx a})" | .pow a k => s!"{sx a}^{k}"

def sk : RouteKind → String
  | .g0 => "g0" | .sub (.exp q) => s!"sub exp {q}" | .sub .log => "sub log"

def sst (s : SrcStep) : String := (match s.kind with | .log => "log " | .exp => "exp ") ++ sx s.arg

/-- The problem, printed: route, `n`, steps, integrand (the radicand is compared separately). -/
def sp : Option XYProblem → String
  | none => "none"
  | some p => s!"{sk p.kind} n={p.n} steps={p.src.steps.map sst} f={sx p.src.f}"

def ra (e : Expr) : Option (Lvl 0) := (toXY e).map (·.a)

abbrev u : Lvl 0 := Lvl.x 0
abbrev xE : Expr := .x
def q (r : ℚ) : Expr := .rat r
def rt (c : ℚ) (a : Expr) : Expr := .exp (.mul (.rat c) (.log a))   -- aᶜ, as the sugar writes it
def lx (q₀ : ℚ) : Expr := .exp (.mul (.rat q₀) .x)                   -- exp(q₀·x)
instance : Add Expr := ⟨.add⟩
instance : Mul Expr := ⟨.mul⟩

/-! ### Route g0 (`a ∈ ℚ(x)`) -/

-- √x: one step, `log x` (the radicand's log), last
#guard sp (toXY (rt (1/2) xE)) == "g0 n=2 steps=[log x] f=y^1"
#guard ra (rt (1/2) xE) == some u
-- x^{3/2}, x^{-1/2}
#guard sp (toXY (rt (3/2) xE)) == "g0 n=2 steps=[log x] f=y^3"
#guard sp (toXY (rt (-1/2) xE)) == "g0 n=2 steps=[log x] f=1/(y^1)"
-- √x·log x: `log x` visible, shared (one step)
#guard sp (toXY (rt (1/2) xE * .log xE)) == "g0 n=2 steps=[log x] f=y^1*g0"
-- R-exp-345 shape, exp(√(3x+5)): the radicand's log goes last
#guard sp (toXY (.exp (rt (1/2) (q 3 * xE + q 5)))) ==
  "g0 n=2 steps=[exp y^1, log (3*x + 5)] f=g0"
#guard ra (.exp (rt (1/2) (q 3 * xE + q 5))) == some (3 * u + 5)
-- several roots of one radicand: `n` is the lcm; an integer `c` with the same radicand is `y^{n·c}`
#guard sp (toXY (rt (1/2) xE * rt (1/3) xE)) == "g0 n=6 steps=[log x] f=y^3*y^2"
#guard sp (toXY (rt (1/2) xE * rt 2 xE)) == "g0 n=2 steps=[log x] f=y^1*y^4"
-- a cube root
#guard sp (toXY (rt (1/3) (xE * xE + q 1))) == "g0 n=3 steps=[log (x*x + 1)] f=y^1"

/-! ### Route sub (`a ∈ ℚ(θ₀)`) -/

-- √(eˣ + 1): θ₀ = exp(1·x) first
#guard sp (toXY (rt (1/2) (lx 1 + q 1))) == "sub exp 1 n=2 steps=[exp 1*x, log (g0^1 + 1)] f=y^1"
#guard ra (rt (1/2) (lx 1 + q 1)) == some (u + 1)
-- `exp x` is `q = 1`
#guard sp (toXY (rt (1/2) (.exp xE + q 1))) == "sub exp 1 n=2 steps=[exp 1*x, log (g0^1 + 1)] f=y^1"
-- R-exp-1223: e^{3x}/√(16e^{2x} + 25), q₀ = 1
#guard sp (toXY (lx 3 * rt (-1/2) (q 16 * lx 2 + q 25))) ==
  "sub exp 1 n=2 steps=[exp 1*x, log (16*g0^2 + 25)] f=g0^3*1/(y^1)"
#guard ra (lx 3 * rt (-1/2) (q 16 * lx 2 + q 25)) == some (16 * u ^ 2 + 25)
-- q₀ the rational gcd: e^{x/3}·√(e^{x/2} + 1), θ₀ = e^{x/6}
#guard sp (toXY (lx (1/3) * rt (1/2) (lx (1/2) + q 1))) ==
  "sub exp 1/6 n=2 steps=[exp 1/6*x, log (g0^3 + 1)] f=g0^2*y^1"
-- a negative q: e^{−x}·√(eˣ + 1)
#guard sp (toXY (lx (-1) * rt (1/2) (lx 1 + q 1))) ==
  "sub exp 1 n=2 steps=[exp 1*x, log (g0^1 + 1)] f=1/(g0^1)*y^1"
-- a later step is `gen (i + 1)` (θ₀ is `gen 0`): √(eˣ + 1)·log x (killing test: mutant `offZero`)
#guard sp (toXY (rt (1/2) (lx 1 + q 1) * .log xE)) ==
  "sub exp 1 n=2 steps=[exp 1*x, log x, log (g0^1 + 1)] f=y^1*g1"
-- θ₀ = log x: √(log x)
#guard sp (toXY (rt (1/2) (.log xE))) == "sub log n=2 steps=[log x, log g0] f=y^1"
#guard ra (rt (1/2) (.log xE)) == some u
-- the exp-pair route (no radical, n = 1, y = θ₀): R-exp-1183, e^{3x}/(e^{2x} + 1)
#guard sp (toXY (lx 3 * .inv (lx 2 + q 1))) == "sub exp 1 n=1 steps=[exp 1*x] f=g0^3*1/((g0^2 + 1))"
#guard ra (lx 3 * .inv (lx 2 + q 1)) == some u

/-! ### Degenerate inputs and negative controls: `none` -/

-- two radicands
#guard sp (toXY (rt (1/2) xE * rt (1/2) (xE + q 1))) == "none"
-- two syntactically different spellings of one radicand: two radicands (syntactic, conservative)
#guard sp (toXY (rt (1/2) (xE + q 1) * rt (1/2) (q 1 + xE))) == "none"
-- a radicand mixing x and θ₀
#guard sp (toXY (rt (1/2) (xE + lx 1))) == "none"
-- a radicand with a non-linear exponential, or a log other than log x
#guard sp (toXY (rt (1/2) (.exp (xE * xE) + q 1))) == "none"
#guard sp (toXY (rt (1/2) (.log (xE + q 1)))) == "none"
-- a radicand with both a linear exponential and log x
#guard sp (toXY (rt (1/2) (lx 1 + .log xE))) == "none"
-- no radical and fewer than two linear exponentials: nothing to route
#guard sp (toXY (lx 1 * .inv xE)) == "none"
#guard sp (toXY (lx 1 * lx 1)) == "none"
#guard sp (toXY (rt 2 xE)) == "none"
#guard sp (toXY xE) == "none"
-- an inverse of zero in the radicand: no radicand value
#guard sp (toXY (rt (1/2) (.inv (xE + .neg xE)))) == "none"
-- a zero radicand is computed (`log 0`: `e` is defined nowhere; G0's check then fails)
#guard ra (rt (1/2) (xE + .neg xE)) == some 0
-- `exp(0·x)` is not a linear exponential
#guard linExp? (lx 0) == none

/-! ### More problems (from ADR 0014's routing tests: `toXY`'s part) -/

#guard sp (toXY (lx 1 + lx 2)) == "sub exp 1 n=1 steps=[exp 1*x] f=(g0^1 + g0^2)"
#guard sp (toXY (rt (-1/2) (xE * xE * xE + q 1))) == "g0 n=2 steps=[log (x*x*x + 1)] f=1/(y^1)"
#guard sp (toXY (.zpow xE 2 * rt (-1/2) (xE * xE * xE + q 1))) ==
  "g0 n=2 steps=[log (x*x*x + 1)] f=x^2*1/(y^1)"
#guard sp (toXY (rt (1/2) (q 2))) == "g0 n=2 steps=[log 2] f=y^1"
-- two dependent source steps (ADR 0014 L-1's inputs; the routed run gives the report back, R2)
def eL1 : Expr := rt (1/2) xE * .log (xE * xE) * .log xE
#guard sp (toXY eL1) == "g0 n=2 steps=[log x, log x*x] f=y^1*g1*g0"
def eL1s : Expr := rt (1/2) (lx 1 + q 1) * .log (lx 1 + q 1) * .log ((lx 1 + q 1) * (lx 1 + q 1))
#guard sp (toXY eL1s) ==
  "sub exp 1 n=2 steps=[exp 1*x, log (g0^1 + 1), log (g0^1 + 1)*(g0^1 + 1)] f=y^1*g1*g2"

end Risch.Route.Tests
