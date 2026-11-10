import Risch.Route.NoFlip

/-!
# ADR 0014, R2: the routed `invalidTower` on route `sub` falls back to the report (L-1)

From ADR 0014's Appendix B, split out because it takes about 100 s (the re-review's answer 6):
√(eˣ + 1)·log(eˣ + 1)·log((eˣ + 1)²), stored `log(t² − 1)`, `log(t²)`, `log(t⁴)` (the last two
dependent). The signed-off run answers `invalidTower`; the routed answer is the report.
-/


namespace Risch.Route.Tests

open Risch Risch.Build Risch.G0 Risch.G0.Sub Risch.Hyp Risch.Route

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

def tagR {e : Expr} : Routed e → String
  | .direct (.ran ..) => "direct ran"
  | .direct (.report ..) => "direct report"
  | .direct (.failed _) => "direct failed"
  | .g0 _ _ _ _ (.answer _ _ _ (.integral ..)) => "g0 integral"
  | .g0 _ _ _ _ (.answer _ _ _ .notElementary) => "g0 notElementary"
  | .g0 _ _ _ _ (.answer _ _ _ (.invalidTower _)) => "g0 invalidTower"
  | .g0 _ _ _ _ (.answer _ _ _ (.unknown _)) => "g0 unknown"
  | .g0 _ _ _ _ (.refused _) => "g0 refused"
  | .sub _ _ _ _ _ (.answer _ _ _ (.integral ..)) => "sub integral"
  | .sub _ _ _ _ _ (.answer _ _ _ .notElementary) => "sub notElementary"
  | .sub _ _ _ _ _ (.answer _ _ _ (.invalidTower _)) => "sub invalidTower"
  | .sub _ _ _ _ _ (.answer _ _ _ (.unknown _)) => "sub unknown"
  | .sub _ _ _ _ _ (.refused _) => "sub refused"
  | .hyp _ _ _ _ _ (.integral ..) => "hyp integral"
  | .hyp _ _ _ _ _ (.notElementary ..) => "hyp notElementary"
  | .hyp _ _ _ _ _ (.refused _) => "hyp refused"

def Xs : Lvl 0 := u ^ 2 - 1
def subS : G0Stored :=
  ⟨[0, 1], 2, (Tower.base.snoc (.log Xs (by decide +kernel))).snoc
    (.log (from0 1 (u ^ 2)) (by decide +kernel)), from0 2 u⟩
def subC : ParamCert := ⟨Xs, u⟩
-- the same on route `sub`: √(eˣ + 1)·log(eˣ + 1)·log((eˣ + 1)²), stored `log(t² − 1)`, `log(t²)`,
-- `log(t⁴)` (the last two dependent)
def eL1s : Expr := rt (1/2) (lx 1 + q 1) * .log (lx 1 + q 1) * .log ((lx 1 + q 1) * (lx 1 + q 1))
def subL1 : G0Stored :=
  ⟨[0, 1], 3, ((Tower.base.snoc (.log Xs (by decide +kernel))).snoc
    (.log (from0 1 (u ^ 2)) (by decide +kernel))).snoc (.log (from0 2 (u ^ 4)) (by decide +kernel)),
    from0 3 u * Lvl.up (Lvl.t 1) * Lvl.t 2⟩
#guard sp (toXY eL1s) ==
  "sub exp 1 n=2 steps=[exp 1*x, log (g0^1 + 1), log (g0^1 + 1)*(g0^1 + 1)] f=y^1*g1*g2"
#guard (match toXY eL1s with
  | some p => match p.kind with
    | .sub k => subInvalid (rischSubWith (fun _ => some subC) (p.toSub k subL1))
    | _ => false
  | none => false)
#guard tagR (routeExpr ⟨fun _ => none, fun _ => some (subL1, subC), fun _ => none⟩ eL1s)
  == "direct report"


end Risch.Route.Tests
