import Risch.Route.NoFlip

/-!
# ADR 0014, R2: tests of the routed run (Appendix B)

ADR 0014's Appendix B (signed off 2026-11-10), against `Risch/Route/`: the problem `toXY`
computes, the routing (`routeExpr`) end to end with hand producers (stand-ins for R3's), the
degenerate inputs and forgeries, the routed `invalidTower` falling back to the report (L-1), and
the statement-level controls S1–S4 on the `K(t)` side. The route-`sub` irregular-tower case is in
`Test/RouteRunSlow.lean` (about 100 s).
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

/-! ### The report kinds that route -/

def kindOf (e : Expr) : String :=
  match integrateExpr e with
  | .ran .. => "ran"
  | .report _ o _ => match o.kind with
    | .rootOverLog => "rootOverLog" | .expPair => "expPair" | .undefined => "undefined"
    | .logConst => "logConst" | .expConst => "expConst" | .logPair => "logPair"
  | .failed m => s!"failed {m}"

#guard kindOf (rt (1/2) xE) == "rootOverLog"
#guard routable (integrateExpr (rt (1/2) xE))
#guard kindOf (lx 3 * .inv (lx 2 + q 1)) == "expPair"
#guard routable (integrateExpr (lx 3 * .inv (lx 2 + q 1)))
#guard kindOf xE == "ran"
#guard !routable (integrateExpr xE)
-- `log 2` is a constant (`logConst`): not routed
#guard kindOf (.log (q 2)) == "logConst"
#guard !routable (integrateExpr (.log (q 2)))

/-! ### The run, end to end (hand producers: stand-ins for R3's front end) -/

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

def none₃ : Producers := ⟨fun _ => none, fun _ => none, fun _ => none⟩

-- no producer: the report comes back
#guard tagR (routeExpr none₃ (rt (1/2) xE)) == "direct report"
#guard tagR (routeExpr none₃ xE) == "direct ran"

/-! √x: `x = t²`, `y = t`, `t = y`; stored tower `log(t²)`, integrand `t`. -/
def sq : G0Stored := ⟨[0, 1], 1, Tower.base.snoc (.log (u ^ 2) (by decide +kernel)), from0 1 u⟩
def sqC : ParamCert := ⟨u ^ 2, u⟩
def prSq : Producers := ⟨fun _ => some (sq, sqC), fun _ => none, fun _ => none⟩
#guard tagR (routeExpr prSq (rt (1/2) xE)) == "g0 integral"
-- x^{3/2} with the same producer: the stored integrand is not `y³`, a source mismatch: the report
#guard tagR (routeExpr prSq (rt (3/2) xE)) == "direct report"
-- the stored step forgotten (a v1 tower without the radicand's log): a source mismatch
def sqNoLog : G0Stored := ⟨[0, 1], 0, Tower.base, u⟩
#guard tagR (routeExpr ⟨fun _ => some (sqNoLog, sqC), fun _ => none, fun _ => none⟩ (rt (1/2) xE))
  == "direct report"
-- a forged parametrization (`Y = −t`, `coord` unchanged): rejected, the report
#guard tagR (routeExpr ⟨fun _ => some (sq, ⟨u ^ 2, -u⟩), fun _ => none, fun _ => none⟩
  (rt (1/2) xE)) == "direct report"
-- the producer is never asked on a non-routable answer
#guard tagR (routeExpr prSq xE) == "direct ran"
-- … even when `toXY` recognizes `e` and the producer's certificate passes: eˣ + e^{2x} is ADR 0008's
-- (`ran`), never routed (killing test: mutant `routeAll`)
def epS2 : G0Stored := ⟨[0, 1], 1, Tower.base.snoc (.log u (by decide +kernel)), from0 1 (u + u ^ 2)⟩
#guard kindOf (lx 1 + lx 2) == "ran"
#guard sp (toXY (lx 1 + lx 2)) == "sub exp 1 n=1 steps=[exp 1*x] f=(g0^1 + g0^2)"
#guard tagR (routeExpr ⟨fun _ => none, fun _ => some (epS2, ⟨u, u⟩), fun _ => none⟩ (lx 1 + lx 2))
  == "direct ran"

/-! `1/√(x³ + 1)` (genus 1): G0 has no certificate, Hyp answers. -/
def P3 : Lvl 0 := u ^ 3 + 1
def hypS : HypStored := ⟨0, P3⁻¹⟩
def hypC : HypCert := ⟨1, -(u / 3), 0, .incons [1]⟩
def prHyp : Producers := ⟨fun _ => none, fun _ => none, fun _ => some (hypS, hypC)⟩
#guard kindOf (rt (-1/2) (xE * xE * xE + q 1)) == "rootOverLog"
#guard sp (toXY (rt (-1/2) (xE * xE * xE + q 1))) == "g0 n=2 steps=[log (x*x*x + 1)] f=1/(y^1)"
#guard tagR (routeExpr prHyp (rt (-1/2) (xE * xE * xE + q 1))) == "hyp notElementary"
-- Hyp is tried only after G0 refuses: a G0 producer that answers wins
-- (here a forged G0 certificate is refused, and Hyp answers)
#guard tagR (routeExpr ⟨fun _ => some (sq, sqC), fun _ => none, fun _ => some (hypS, hypC)⟩
  (rt (-1/2) (xE * xE * xE + q 1))) == "hyp notElementary"
-- a stored integrand that is not the source (`B = 1`): Hyp's source check, the report
#guard tagR (routeExpr ⟨fun _ => none, fun _ => none, fun _ => some (⟨0, 1⟩, hypC)⟩
  (rt (-1/2) (xE * xE * xE + q 1))) == "direct report"
-- `x²/√(x³ + 1)`: Hyp's `integral` (HypPath's certificate, `b = 2/3`)
#guard sp (toXY (.zpow xE 2 * rt (-1/2) (xE * xE * xE + q 1))) ==
  "g0 n=2 steps=[log (x*x*x + 1)] f=x^2*1/(y^1)"
#guard tagR (routeExpr ⟨fun _ => none, fun _ => none, fun _ => some (⟨0, u ^ 2 * P3⁻¹⟩,
  ⟨1, -(u / 3), 0, .sol (2 / 3)⟩)⟩ (.zpow xE 2 * rt (-1/2) (xE * xE * xE + q 1))) == "hyp integral"
-- `n = 3`: Hyp is not tried
#guard tagR (routeExpr prHyp (rt (-1/3) (xE * xE * xE + q 1))) == "direct report"

/-! √(eˣ + 1): `θ₀ = t² − 1`, `y = t`; stored `log(t² − 1)` (x's inverted step), `log(t²)`. -/
def Xs : Lvl 0 := u ^ 2 - 1
def subS : G0Stored :=
  ⟨[0, 1], 2, (Tower.base.snoc (.log Xs (by decide +kernel))).snoc
    (.log (from0 1 (u ^ 2)) (by decide +kernel)), from0 2 u⟩
def subC : ParamCert := ⟨Xs, u⟩
def prSub : Producers := ⟨fun _ => none, fun _ => some (subS, subC), fun _ => none⟩
#guard kindOf (rt (1/2) (lx 1 + q 1)) == "rootOverLog"
#guard tagR (routeExpr prSub (rt (1/2) (lx 1 + q 1))) == "sub integral"
-- the stored steps in the other order: a source mismatch
def subSwap : G0Stored :=
  ⟨[0, 1], 2, (Tower.base.snoc (.log (u ^ 2) (by decide +kernel))).snoc
    (.log (from0 1 Xs) (by decide +kernel)), from0 2 u⟩
#guard tagR (routeExpr ⟨fun _ => none, fun _ => some (subSwap, subC), fun _ => none⟩
  (rt (1/2) (lx 1 + q 1))) == "direct report"

/-! R-exp-1183 (an `expPair` report), `e^{3x}/(e^{2x} + 1)`: `n = 1`, `θ₀ = y = t`. -/
def epS : G0Stored :=
  ⟨[0, 1], 1, Tower.base.snoc (.log u (by decide +kernel)), from0 1 (u ^ 3 * (u ^ 2 + 1)⁻¹)⟩
def epC : ParamCert := ⟨u, u⟩
#guard tagR (routeExpr ⟨fun _ => none, fun _ => some (epS, epC), fun _ => none⟩
  (lx 3 * .inv (lx 2 + q 1))) == "sub integral"

/-! ### Degenerate settings (checklist item 2) -/

-- a constant radicand (√2): computed, but ADR 0008 reports `log 2` first (`logConst`): not routed
#guard sp (toXY (rt (1/2) (q 2))) == "g0 n=2 steps=[log 2] f=y^1"
#guard !routable (integrateExpr (rt (1/2) (q 2)))
-- a zero radicand: `log 0` is reported `undefined` (not routed)
#guard kindOf (rt (1/2) (xE + .neg xE)) == "undefined"
#guard !routable (integrateExpr (rt (1/2) (xE + .neg xE)))
-- a repeated factor (√(x·x), reducible `y² = x²`): the honest-looking `X = t, Y = t` fails
-- `degX X = n`; no certificate exists (ADR 0009, G1b): the report
#guard kindOf (rt (1/2) (xE * xE)) == "rootOverLog"
#guard tagR (routeExpr ⟨fun _ => some (⟨[0, 1], 1, Tower.base.snoc (.log (u ^ 2) (by decide +kernel)),
  from0 1 u⟩, ⟨u, u⟩), fun _ => none, fun _ => none⟩ (rt (1/2) (xE * xE))) == "direct report"
-- zero witnesses: G0's `⟨0, 0⟩`, G0.Sub's `⟨0, 0⟩`, Hyp's all-zero certificate: rejected, the report
#guard tagR (routeExpr ⟨fun _ => some (sq, ⟨0, 0⟩), fun _ => none, fun _ => none⟩ (rt (1/2) xE))
  == "direct report"
#guard tagR (routeExpr ⟨fun _ => none, fun _ => some (subS, ⟨0, 0⟩), fun _ => none⟩
  (rt (1/2) (lx 1 + q 1))) == "direct report"
#guard tagR (routeExpr ⟨fun _ => none, fun _ => none, fun _ => some (⟨0, 0⟩, ⟨0, 0, 0, .sol 0⟩)⟩
  (rt (-1/2) (xE * xE * xE + q 1))) == "direct report"
-- an empty stored part with a zero integrand for a nonzero source: the source check
#guard tagR (routeExpr ⟨fun _ => some (⟨[0, 1], 0, Tower.base, 0⟩, sqC), fun _ => none,
  fun _ => none⟩ (rt (1/2) xE)) == "direct report"


/-! ### v2: a routed `invalidTower` falls back to the report (L-1) -/

-- √x·log(x²)·log x: the source steps `log x`, `log(x·x)`, stored `log(t²)`, `log(t⁴)` (dependent:
-- an irregular tower). Both checks pass; v1 answered `g0 invalidTower`, v2 gives the report.
def eL1 : Expr := rt (1/2) xE * .log (xE * xE) * .log xE
def g0L1 : G0Stored := ⟨[0, 1], 2, (Tower.base.snoc (.log (u ^ 2) (by decide +kernel))).snoc
    (.log (from0 1 (u ^ 4)) (by decide +kernel)), from0 2 u * Lvl.t 1 * Lvl.up (Lvl.t 0)⟩
#guard sp (toXY eL1) == "g0 n=2 steps=[log x, log x*x] f=y^1*g1*g0"
#guard (match toXY eL1 with
  | some p => g0Invalid (rischG0With (fun _ => some sqC) (p.toG0 g0L1))
  | none => false)
#guard tagR (routeExpr ⟨fun _ => some (g0L1, sqC), fun _ => none, fun _ => none⟩ eL1)
  == "direct report"

/-! ### v2: statement-level controls S1–S4 (H-1), on the `K(t)` side

Through a realization `ρ` (injective, `ρ(D a) = ρ(w)·(ρ a)′`), v2's identity
`e = certRHS ρ ic` is the checked equation `f·w = D v + …` read in `L`. So a forged certificate
whose equation fails in `Lvl m` makes v2's K5 false in every model. v1's meaning
(`HasElementaryIntegral`) stays true on these inputs (the review's H-1). -/

/-- For an integral answer: is `D v ≠ 0` (so S1 changes `certRHS` by `(ρ v)′ ≠ 0`), is the first
log's `D G ≠ 0` (S3 changes it by `logDeriv(ρ G) ≠ 0`), and do the S1 (`v ↦ 2v`) and S3 (first
log coefficient `+ 1`) forgeries pass `checkTowerIntegral`? -/
def mutChk {m : ℕ} {T : Tower m} {g : Lvl m} (ic : TowerIntegralCert T g) :
    Bool × Bool × Bool × Bool :=
  (decide (T.D ic.v ≠ 0), (ic.logs.head?.map fun cu => decide (T.D cu.2 ≠ 0)).getD false,
   checkTowerIntegral T g {ic with v := 2 * ic.v},
   checkTowerIntegral T g {ic with logs := ic.logs.modifyHead fun cu => (cu.1 + 1, cu.2)})

def ctrl {e : Expr} : Routed e → Option (Bool × Bool × Bool × Bool)
  | .g0 _ _ _ _ (.answer _ _ _ (.integral ic _)) => some (mutChk ic)
  | .sub _ _ _ _ _ (.answer _ _ _ (.integral ic _)) => some (mutChk ic)
  | _ => none

-- S1 and S3 on √(eˣ + 1) (two logs): both forgeries fail the equation, and both change `certRHS`
#guard ctrl (routeExpr prSub (rt (1/2) (lx 1 + q 1))) == some (true, true, false, false)
-- S1 on R-exp-1183 (no plain logs: one root sum) and on √x
#guard (ctrl (routeExpr ⟨fun _ => none, fun _ => some (epS, epC), fun _ => none⟩
  (lx 3 * .inv (lx 2 + q 1)))).map (fun t => (t.1, t.2.2.1)) == some (true, false)
#guard (ctrl (routeExpr prSq (rt (1/2) xE))).map (fun t => (t.1, t.2.2.1)) == some (true, false)

-- S2 (`checkSrcS` skipped): `subS` with the stored integrand `t³` is honest for (eˣ + 1)^{3/2}
-- (it answers there), passes `checkParamS` on √(eˣ + 1) but not `checkSrcS`, and the run without
-- `checkSrcS` would answer `integral` there; its `certRHS` is `y³ ≠ y`.
def subS3 : G0Stored := { subS with f := from0 2 (u ^ 3) }
def chkS (e : Expr) (s : G0Stored) (c : ParamCert) : Option (Bool × Bool × Bool) :=
  (toXY e).bind fun p => match p.kind with
    | .sub k => some (checkParamS (p.toSub k s) c, checkSrcS (p.toSub k s) c,
        match risch (p.toSub k s).T (gOfS (p.toSub k s) c) with
        | .integral .. => true | _ => false)
    | _ => none
#guard tagR (routeExpr ⟨fun _ => none, fun _ => some (subS3, subC), fun _ => none⟩
  (rt (3/2) (lx 1 + q 1))) == "sub integral"
#guard chkS (rt (1/2) (lx 1 + q 1)) subS3 subC == some (true, false, true)
#guard chkS (rt (1/2) (lx 1 + q 1)) subS subC == some (true, true, true)

-- S4 (`checkParam` without `degX X = n`): on an irreducible `yⁿ − a` the coordinate clause
-- forces `degX X = n`, so S4 cannot fire on R-exp-1183 or √(eˣ + 1). Its input is the reducible
-- √(x·x) with `X = t, Y = t`: every other clause passes, `degX` fails.
def chkP (e : Expr) (s : G0Stored) (c : ParamCert) : Option (Bool × Bool × Bool × Bool) :=
  (toXY e).map fun p => let inp := p.toG0 s
    (decide (1 ≤ inp.n), decide (c.Y ^ inp.n = subst c.X inp.a),
     decide (evalCoord inp.coord c.X c.Y = Lvl.x 0), decide (degX c.X = inp.n))
#guard chkP (rt (1/2) (xE * xE)) sq ⟨u, u⟩ == some (true, true, true, false)
-- … and the run without `degX` answers `integral` there: the source check passes and `risch`
-- answers `integral` on `gOf` (`v = t²/2` up to a constant; the re-review's probe, L-1(a))
def s4run (e : Expr) (s : G0Stored) (c : ParamCert) : Option (Bool × Bool) :=
  (toXY e).map fun p => let inp := p.toG0 s
    (checkSrc inp c, match risch inp.T (gOf inp c) with | .integral .. => true | _ => false)
#guard s4run (rt (1/2) (xE * xE)) sq ⟨u, u⟩ == some (true, true)
#guard chkP (rt (1/2) xE) sq sqC == some (true, true, true, true)

end Risch.Route.Tests
