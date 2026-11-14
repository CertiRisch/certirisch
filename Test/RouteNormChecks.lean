import Risch

/-! # ADR 0024: the tests and the statement-level controls

Appendix B (the tests) and Appendix E (the statement-level controls, checklist item 2b) of the
signed-off draft v2, verbatim below. -/


namespace Risch.Route.Adr24Tests
open Risch Risch.Run Risch.Build Risch.G0 Risch.G0K Risch.Hyp Risch.HypK Risch.Route CompPoly

local notation "X" => Lvl.x 0
abbrev cc {K : Type} [Field K] [DecidableEq K] [CharZero K] (q : K) : LvlK K 0 := LvlK.const q
instance : Fact (¬ IsSquare (-1 : ℚ)) := QF.fact_not_isSquare (by decide +kernel)
def px : Poly ℚ := CPolynomial.X
def pc (q : ℚ) : Poly ℚ := CPolynomial.C q

/-! ## Q1: `radNorm` (degenerate settings, checklist item 2) -/

-- √(1 + cos²x)'s radicand in `t`: `2(1 + t⁴)/(1 + t²)²`: `N·D` is not squarefree, `c = 1 + t²`
#guard (radNorm (2 * (1 + X ^ 4) / (1 + X ^ 2) ^ 2)).map (·.P) == some (2 + 2 * X ^ 4)
#guard (radNorm (2 * (1 + X ^ 4) / (1 + X ^ 2) ^ 2)).map (·.g) == some (1 / (1 + X ^ 2))
-- √(sin x)'s radicand: `2t/(1 + t²)`: `c = 1`, `D = 1 + t²`
#guard (radNorm (2 * X / (1 + X ^ 2))).map (·.P) == some (2 * X + 2 * X ^ 3)
#guard (radNorm (2 * X / (1 + X ^ 2))).map (·.g) == some (1 / (1 + X ^ 2))
-- W1's identity on the outputs
#guard (radNorm (2 * X / (1 + X ^ 2))).all (fun r => r.g ^ 2 * r.P == 2 * X / (1 + X ^ 2))
#guard (radNorm (2 * (1 + X ^ 4) / (1 + X ^ 2) ^ 2)).all
  (fun r => r.g ^ 2 * r.P == 2 * (1 + X ^ 4) / (1 + X ^ 2) ^ 2)
-- `D = 1` and `c = 1`: nothing to normalize (ADR 0014/0017's own Hyp run sees this problem)
#guard (radNorm (X ^ 3 + 1)).isNone
#guard (radNorm X).isNone
-- `D = 1`, `c ≠ 1` (repeated factors): `x³(x + 1)² = (x(x + 1))²·x`
#guard (radNorm (X ^ 3 * (X + 1) ^ 2)).map (fun r => (r.P, r.g)) == some (X, X * (X + 1))
-- `N` constant
#guard (radNorm (1 / X)).map (fun r => (r.P, r.g)) == some (X, 1 / X)
-- a rational content: `1/(4x² + 4)`
#guard (radNorm (1 / (4 * X ^ 2 + 4))).map (fun r => (r.P, r.g)) ==
  some ((X ^ 2 + 1) / 4, 1 / (X ^ 2 + 1))
-- a square part with a constant: `9/(x² + 1)²` gives the constant `P = 9`
#guard (radNorm (9 / (X ^ 2 + 1) ^ 2)).map (fun r => (r.P, r.g)) == some (9, 1 / (X ^ 2 + 1))
-- `a = 0`, `a` a constant (a square, a non-square)
#guard (radNorm 0).isNone
#guard (radNorm 4).isNone
#guard (radNorm 2).isNone

/-! ### Forged splits (rule 9b): `radNormWith` with an untrusted `(c, Q)` -/

def a1 : Lvl 0 := 2 * X / (1 + X ^ 2)   -- `N·D = 2x³ + 2x`, `lc = 2`
-- the honest split is accepted (honest-input control)
#guard (radNormWith a1 (1, px + px ^ 3)).isSome
#guard (radNormWith a1 (1, px + px ^ 3)).map (·.P) == (radNorm a1).map (·.P)
-- a zero `c`
#guard (radNormWith a1 (0, px + px ^ 3)).isNone
-- a wrong scale of `c`
#guard (radNormWith a1 (pc 2, px + px ^ 3)).isNone
-- a zero `Q`
#guard (radNormWith a1 (1, 0)).isNone
-- a wrong factor moved from `Q` into `c`
#guard (radNormWith a1 (px, 1 + px ^ 2)).isNone
-- `a = 0` with a split that satisfies `g²·P = a` (`P = 0`, `g = 2`)
#guard (radNormWith 0 (pc 2, 0)).isNone
-- a non-squarefree `Q` that satisfies the identity (`c = 1`, `Q = (x² + 1)²·…`) is accepted here:
-- squarefreeness is Hyp's `checkCurve` (the Bézout witness), as for every Hyp input
#guard (radNormWith (2 * (1 + X ^ 4) / (1 + X ^ 2) ^ 2)
  (1, (1 + px ^ 4) * (1 + px ^ 2) ^ 2)).map (·.P) == some (2 * (1 + X ^ 4) * (1 + X ^ 2) ^ 2)

/-! ## Q2: the source rewritten -/

-- `lvlXY g` read in Hyp's basis is `⟨g, 0⟩`
#guard (toH (X ^ 3 + 1) (lvlXY (1 / (1 + X ^ 2)))).map (fun u => (u.a, u.b)) == some (1 / (1 + X ^ 2), 0)
#guard (toH (X ^ 3 + 1) (lvlXY (X * (X + 1)))).map (fun u => (u.a, u.b)) == some (X * (X + 1), 0)
#guard (toH (X ^ 3 + 1) (lvlXY ((3 * X ^ 2 - 1 / 2) / (X ^ 5 + 2)))).map (fun u => (u.a, u.b)) ==
  some ((3 * X ^ 2 - 1 / 2) / (X ^ 5 + 2), 0)
-- values in `ℚ`
#guard (polyXY (px ^ 2 + pc 3)).eval (2 : ℚ) 0 (fun _ => 0) == 7
#guard (polyXY (pc (1/2) * px ^ 3 - px)).eval (2 : ℚ) 0 (fun _ => 0) == 2
#guard (lvlXY (1 / (1 + X ^ 2))).eval (2 : ℚ) 0 (fun _ => 0) == 1 / 5
#guard (lvlXY (X * (X + 1) - 7)).eval (3 : ℚ) 0 (fun _ => 0) == 5
#guard (lvlXY (X ^ 4 - 3 * X)).eval (2 : ℚ) 0 (fun _ => 0) == 10
-- `y := y·w`
#guard (ySubst (lvlXY (1 / X)) (.add .y .x)).eval (2 : ℚ) (6 : ℚ) (fun _ => 0) == 6 * (1 / 2) + 2
#guard (ySubst (.rat 3) (.pow (.inv .y) 2)).eval (1 : ℚ) (2 : ℚ) (fun _ => 0) == 1 / 36
#guard (ySubst (.rat 3) (.neg (.mul .y .y))).eval (1 : ℚ) (2 : ℚ) (fun _ => 0) == -36
#guard (ySubst (.rat 3) (.gen 0)).eval (2 : ℚ) (5 : ℚ) (fun _ => 7) == 7
#guard (ySubst (.rat 3) (.add .x (.rat 5))).eval (2 : ℚ) (5 : ℚ) (fun _ => 7) == 7
-- the steps are rewritten too
#guard (srcSubst (.rat 3) ⟨[⟨.log, .add .y .x⟩], .gen 0⟩).steps.map
  (fun st => st.arg.eval (2 : ℚ) (5 : ℚ) (fun _ => 0)) == [17]

/-! ## Q3: `normXY` -/

def pN : XYProblem := ⟨.g0, 2, (X ^ 3 + 1) / X ^ 2, ⟨[⟨.log, .x⟩], .mul .x .y⟩⟩
#guard (normXY pN).map (fun nq => (nq.q.kind == .g0, nq.q.n, nq.q.a, nq.g)) ==
  some (true, 2, X ^ 3 + 1, 1 / X)
#guard (normXY { pN with kind := .sub .log }).isNone
#guard (normXY { pN with n := 3 }).isNone
#guard (normXY { pN with a := X ^ 3 + 1 }).isNone
-- W2 on instances: the normalized source in `{1, Y}` is the original's with `b ↦ b·g`
#guard ((normXY pN).bind fun nq => (toH nq.q.a nq.q.src.f).map fun u => (u.a, u.b)) ==
  (toH pN.a pN.src.f).map fun u => (u.a, u.b * (1 / X))
def pI : XYProblem := ⟨.g0, 2, 2 * X / (1 + X ^ 2), ⟨[], .mul (.inv (.add .y .x)) (.pow .y 3)⟩⟩
#guard ((normXY pI).bind fun nq => (toH nq.q.a nq.q.src.f).map fun u => (u.a, u.b)) ==
  (toH pI.a pI.src.f).map fun u => (u.a, u.b * (1 / (1 + X ^ 2)))
#guard ((normXY pI).bind fun nq => (toH nq.q.a nq.q.src.f)).isSome
-- W2′ on an instance
#guard (normXY pN).map (fun nq => checkSrcH (nq.q.toHyp ⟨0, 1⟩)) == some true
#guard (normXY pN).map (fun nq => checkSrcH (pN.toHyp ⟨0, 1 / nq.g⟩)) == some true
-- the stored part of the original problem (`B` not multiplied by `g`) fails on the normalized one
#guard (normXY pN).map (fun nq => checkSrcH (nq.q.toHyp ⟨0, X⟩)) == some false

/-! ## Q4–Q5: `routeExpr3` (path tests, checklist item 5) -/

def tag3 {e : Expr} : Routed3 e → String
  | .base (.base (.direct (.report ..))) => "base report"
  | .base (.base (.direct _)) => "base direct"
  | .base (.base (.g0 _ _ _ _ (.answer _ _ _ (.integral ..)))) => "base g0 integral"
  | .base (.base _) => "base routed"
  | .base (.hypB _ _ _ _ _ _) => "base hypB"
  | .base (.hypK _ _ _ _ _ _ _) => "base hypK"
  | .base _ => "base other"
  | .hyp _ _ _ _ _ (.integral ..) => "norm hyp integral"
  | .hyp _ _ _ _ _ (.notElementary ..) => "norm hyp notElementary"
  | .hyp _ _ _ _ _ (.refused _) => "norm hyp refused"
  | .hypB _ _ _ _ _ (.stage2a (.integral ..)) => "norm hypB stage2a integral"
  | .hypB _ _ _ _ _ (.stage2a (.notElementary ..)) => "norm hypB stage2a notElementary"
  | .hypB _ _ _ _ _ (.integralLog ..) => "norm hypB integralLog"
  | .hypB _ _ _ _ _ (.notElementaryLog ..) => "norm hypB notElementaryLog"
  | .hypB _ _ _ _ _ _ => "norm hypB other"
  | .hypK _ _ _ _ _ _ (.integralLogK ..) => "norm hypK integralLogK"
  | .hypK _ _ _ _ _ _ _ => "norm hypK other"

def none₃ : Producers := ⟨fun _ => none, fun _ => none, fun _ => none⟩
def none₂ : Producers2 := ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩
def ra (c : ℚ) (a : Expr) : Expr := .exp (.mul (.rat c) (.log a))
def aN : Expr := .mul (.add (.zpow .x 3) (.rat 1)) (.zpow .x (-2))
def aK : Expr := .mul (.add (.zpow .x 3) (.rat (-1))) (.zpow .x (-2))

/-! Hyp `notElementary`: `x·√((x³ + 1)/x²)` (`= √(x³ + 1)` for `x > 0`; elliptic). -/
def eHn : Expr := .mul .x (ra (1/2) aN)
def sHn : HypStored := ⟨((0 : Lvl 0)), ((1 : Lvl 0))⟩
def cHn : HypCert := ⟨((1 : Lvl 0)), (((-1 : Lvl 0) * X ^ 1) / ((3 : Lvl 0))), ((0 : Lvl 0)), .incons [(-5/2 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]⟩
def prHn : Producers := ⟨fun _ => none, fun _ => none, fun _ => some (sHn, cHn)⟩
#guard (toXY eHn).map (·.a) == some ((X ^ 3 + 1) / X ^ 2)
#guard tag3 (routeExpr3 none₃ none₂ eHn) == "base report"
#guard tag3 (routeExpr3 prHn none₂ eHn) == "norm hyp notElementary"
-- ADR 0017's run with the same producer: the report (the offer fails `checkCurve` on `a`)
#guard (routeExpr2 prHn none₂ eHn).verdict == none
#guard (routeExpr3 prHn none₂ eHn).verdict == some false

/-! Hyp `integral`: `(3/2)·x/√((x³ + 1)/x²)` (`= 3x²/(2√(x³ + 1))`; `∫ = √(x³ + 1)`). -/
def eHi : Expr := .mul (.mul (.rat (3/2)) .x) (ra (-1/2) aN)
def sHi : HypStored := ⟨((0 : Lvl 0)), (((3 : Lvl 0) * X ^ 2) / ((2 : Lvl 0) * X ^ 3 + (2 : Lvl 0)))⟩
def cHi : HypCert := ⟨((1 : Lvl 0)), (((-1 : Lvl 0) * X ^ 1) / ((3 : Lvl 0))), ((0 : Lvl 0)), .sol ((1 : Lvl 0))⟩
#guard tag3 (routeExpr3 none₃ none₂ eHi) == "base report"
#guard tag3 (routeExpr3 ⟨fun _ => none, fun _ => none, fun _ => some (sHi, cHi)⟩ none₂ eHi) ==
  "norm hyp integral"

/-! HypB: `x⁻²/√((x³ + 1)/x²)` (`= 1/(x·√(x³ + 1))`, ADR 0017's `eHB`; its certificate). -/
def eHB3 : Expr := .mul (.zpow .x (-2)) (ra (-1/2) aN)
def sHB : HypStored := ⟨((0 : Lvl 0)), (((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 4 + (1 : Lvl 0) * X ^ 1))⟩
def lHB : HypLogCert := ⟨((1 : Lvl 0)), (((-1 : Lvl 0) * X ^ 1) / ((3 : Lvl 0))), ((0 : Lvl 0)), [⟨(1/3 : ℚ), ((-1 : Lvl 0)), ((1 : Lvl 0))⟩]⟩
def prHB : Producers2 := ⟨fun _ => none, fun _ => some (sHB, none, lHB), fun _ => none, fun _ => none⟩
#guard tag3 (routeExpr3 none₃ none₂ eHB3) == "base report"
#guard tag3 (routeExpr3 none₃ prHB eHB3) == "norm hypB integralLog"
-- the fallback chain: Hyp's offer (for another problem) is refused, HypB answers
#guard tag3 (routeExpr3 prHn prHB eHB3) == "norm hypB integralLog"

/-! HypK: `x⁻²/√((x³ − 1)/x²)` over `ℚ(i)` (ADR 0017's `eHK`; its certificate). -/
def eHK3 : Expr := .mul (.zpow .x (-2)) (ra (-1/2) aK)
def sHK : HypStored := ⟨((0 : Lvl 0)), (((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 4 + (-1 : Lvl 0) * X ^ 1))⟩
def cHK : HypLogCertK (QF (-1)) :=
  ⟨((-1 : Lvl 0)), (((1 : Lvl 0) * X ^ 1) / ((3 : Lvl 0))), (cc (⟨(0 : ℚ), (0 : ℚ)⟩ : QF (-1))),
   [⟨(⟨(0 : ℚ), (1/3 : ℚ)⟩ : QF (-1)), (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (-1))), (cc (⟨(0 : ℚ), (-1 : ℚ)⟩ : QF (-1)))⟩]⟩
def oHK : HypKOffer := { d := -1, c := cHK }
#guard tag3 (routeExpr3 none₃ none₂ eHK3) == "base report"
#guard tag3 (routeExpr3 none₃ ⟨fun _ => none, fun _ => none, fun _ => some (sHK, oHK), fun _ => none⟩ eHK3) ==
  "norm hypK integralLogK"
-- the fallback chain: HypB refuses (a zero log certificate), HypK answers
#guard tag3 (routeExpr3 none₃ ⟨fun _ => none, fun _ => some (sHK, none, ⟨0, 0, 0, []⟩),
  fun _ => some (sHK, oHK), fun _ => none⟩ eHK3) == "norm hypK integralLogK"

/-! ### Degenerate witnesses (checklist item 2): each gives the report back -/

-- the stored part of the original problem (`B = x`, not `x·g = 1`): `sourceMismatch`
#guard tag3 (routeExpr3 ⟨fun _ => none, fun _ => none, fun _ => some (⟨0, X⟩, cHn)⟩ none₂ eHn) == "base report"
-- a zero certificate: `notCurve`
#guard tag3 (routeExpr3 ⟨fun _ => none, fun _ => none, fun _ => some (sHn, ⟨0, 0, 0, .sol 0⟩)⟩ none₂ eHn) == "base report"
-- a zero HypK certificate
#guard tag3 (routeExpr3 none₃ ⟨fun _ => none, fun _ => none, fun _ => some (sHK, { d := -1, c := ⟨0, 0, 0, []⟩ }),
  fun _ => none⟩ eHK3) == "base report"
-- a forged `b` (`b ↦ b + 1`) in the `integral` certificate: `linRejected`
#guard tag3 (routeExpr3 ⟨fun _ => none, fun _ => none, fun _ => some (sHi, { cHi with lin := .sol 2 })⟩ none₂ eHi) == "base report"
-- a normalized radicand of degree < 3 (`x³(x + 1)² ↦ P = x`): normalized, then Hyp refuses
def eLo : Expr := .mul .x (ra (1/2) (.mul (.zpow .x 3) (.zpow (.add .x (.rat 1)) 2)))
#guard ((toXY eLo).bind normXY).map (·.q.a) == some X
#guard tag3 (routeExpr3 prHn prHB eLo) == "base report"

/-! ### Producers that read the problem they are asked about (as the real producers do) -/

-- each answers only for its normalized radicand, so the run must ask about `nq.q`
def onlyP {α : Type} (P : Lvl 0) (v : α) : XYProblem → Option α := fun q => if q.a = P then some v else none
#guard tag3 (routeExpr3 ⟨fun _ => none, fun _ => none, onlyP (X ^ 3 + 1) (sHn, cHn)⟩ none₂ eHn) ==
  "norm hyp notElementary"
#guard tag3 (routeExpr3 none₃ ⟨fun _ => none, onlyP (X ^ 3 + 1) (sHB, none, lHB), fun _ => none,
  fun _ => none⟩ eHB3) == "norm hypB integralLog"
#guard tag3 (routeExpr3 none₃ ⟨fun _ => none, fun _ => none, onlyP (X ^ 3 - 1) (sHK, oHK),
  fun _ => none⟩ eHK3) == "norm hypK integralLogK"
-- verdicts (Q7)
#guard (routeExpr3 none₃ prHB eHB3).verdict == some true
#guard (routeExpr3 none₃ ⟨fun _ => none, fun _ => none, fun _ => some (sHK, oHK), fun _ => none⟩ eHK3).verdict ==
  some true
#guard (routeExpr3 ⟨fun _ => none, fun _ => none, fun _ => some (sHi, cHi)⟩ none₂ eHi).verdict == some true
#guard (routeExpr3 none₃ none₂ eHi).verdict == none

/-! ### Conservativity (W7) -/

-- ADR 0017's `eHB` (`1/(x·√(x³ + 1))`, a polynomial radicand): `normXY` has nothing to do, and
-- `routeExpr3` is `routeExpr2`'s answer
def eHB : Expr := .mul (.rat 1) (.zpow (.mul .x (ra (1/2) (.add (.zpow .x 3) (.rat 1)))) (-1))
#guard ((toXY eHB).bind normXY).isNone
#guard tag3 (routeExpr3 none₃ prHB eHB) == "base hypB"
#guard (routeExpr3 none₃ prHB eHB).verdict == (routeExpr2 none₃ prHB eHB).verdict
-- `toXY` has no problem (two radicands, `√x·√(x + 1)`): the report
def eTwo : Expr := .mul (ra (1/2) .x) (ra (1/2) (.add .x (.rat 1)))
#guard (toXY eTwo).isNone
#guard tag3 (routeExpr3 prHn prHB eTwo) == "base report"

end Risch.Route.Adr24Tests

/-! ## Q8: the trig route (path test on a corpus entry's class: `cos³x·√(sin x)`, 4.1.0:398) -/

namespace Risch.Trig.Adr24Tests
open Risch Risch.Build Risch.M2I Risch.G0 Risch.G0K Risch.Hyp Risch.Route Risch.Trig
open Risch.Route.Adr24Tests (none₃ none₂ tag3)

local notation "X" => Lvl.x 0
abbrev E := ExprK QI
def xE : E := .x
def I : E := .cst ι
def q (r : ℚ) : E := .cst (r : QI)
def dv (a b : E) : E := .mul a (.inv b)
def sub (a b : E) : E := .add a (.neg b)
def ex (r : ℚ) : E := if r = 1 then .exp (.mul I xE) else .exp (.mul I (.mul (q r) xE))
def exn (r : ℚ) : E := .exp (.neg (.mul I (.mul (q r) xE)))
def sinE (r : ℚ) : E := dv (sub (ex r) (exn r)) (.mul (q 2) I)
def cosE (r : ℚ) : E := dv (.add (ex r) (exn r)) (q 2)
def sqrtE (a : E) : E := .exp (.mul (q (1/2)) (.log a))

def tagT3 {e : E} : TrigRouted3 e → String
  | .noRoute => "noRoute"
  | .routed _ _ r => tag3 r

def eA : E := .mul (.zpow (cosE 1) 3) (sqrtE (sinE 1))
def sA : HypStored := ⟨((0 : Lvl 0)), (((-2 : Lvl 0) * X ^ 6 + (6 : Lvl 0) * X ^ 4 + (-6 : Lvl 0) * X ^ 2 + (2 : Lvl 0)) / ((1 : Lvl 0) * X ^ 10 + (5 : Lvl 0) * X ^ 8 + (10 : Lvl 0) * X ^ 6 + (10 : Lvl 0) * X ^ 4 + (5 : Lvl 0) * X ^ 2 + (1 : Lvl 0)))⟩
def cA : HypCert := ⟨(((-9 : Lvl 0) * X ^ 1) / ((4 : Lvl 0))), ((3/4 : Lvl 0) * X ^ 2 + (1/2 : Lvl 0)), (((28 : Lvl 0) * X ^ 5 + (8 : Lvl 0) * X ^ 3 + (28 : Lvl 0) * X ^ 1) / ((21 : Lvl 0) * X ^ 8 + (84 : Lvl 0) * X ^ 6 + (126 : Lvl 0) * X ^ 4 + (84 : Lvl 0) * X ^ 2 + (21 : Lvl 0))), .sol ((0 : Lvl 0))⟩
def prA : Producers := ⟨fun _ => none, fun _ => none, fun _ => some (sA, cA)⟩
-- the normalized problem: `P = 2t³ + 2t`, `g = 1/(1 + t²)`
#guard ((toTrig eA).bind fun p => (toXY p.et).bind normXY).map (fun nq => (nq.q.a, nq.g)) ==
  some (2 * X ^ 3 + 2 * X, 1 / (1 + X ^ 2))
#guard tagT3 (routeTrig3 none₃ none₂ eA) == "base report"
#guard tagT3 (routeTrig3 prA none₂ eA) == "norm hyp integral"
-- ADR 0022's run with the same producer: no answer (S4's loss)
#guard (routeTrig prA none₂ eA).verdict == none
#guard (routeTrig3 prA none₂ eA).verdict == some true

/-! ### Conservativity on a normalizable genus-0 problem (review L-1)

Rubi 4.7.7:1336, `cos x·√(1 + 1/sin x)`: `toXY` gives route `g0`, `n = 2`, a rational radicand
that `normXY` normalizes, and `routeExpr2` answers it with G0 (the certificate is the corpus
producer's, from `~/scratch/adr24/runs/`). The Hyp producer `alwaysHyp` offers a certificate for
every problem: `routeExpr3` must still keep `routeExpr2`'s answer (W7b/W7c), and never ask it. -/

def e1336 : E := .mul (.exp (.mul (q (1/2)) (.log (.add (q 1) (.inv (.mul (sub (ex 1) (exn 1))
  (.inv (.mul (q 2) I)))))))) (.mul (.add (ex 1) (exn 1)) (.inv (q 2)))
def logS {n : ℕ} (u : Lvl n) : Step n := if h : u = 0 then .log 1 one_ne_zero else .log u h
def tl (k : ℕ) : Lvl k := from0 k X
def pr1336G : XYProblem → Option (G0Stored × ParamCert) := fun _ => some (⟨[0, (2 * tl 0) / (tl 0 + 1)],
  1, (Tower.base.snoc (logS ((tl 0 ^ 4 + 4 * tl 0 ^ 2 + 4) / (4 * tl 0 ^ 2)))),
  (-4 * tl 1 ^ 6 - 8 * tl 1 ^ 4 + 16 * tl 1 ^ 2 + 32) / (tl 1 ^ 9 + 8 * tl 1 ^ 5 + 16 * tl 1)⟩,
  ⟨tl 0 ^ 2 / 2, (tl 0 ^ 2 + 2) / (2 * tl 0)⟩)
def alwaysHyp : XYProblem → Option (HypStored × HypCert) := fun _ => some (sA, cA)
def pr1336 : Producers := ⟨pr1336G, fun _ => none, alwaysHyp⟩
def et1336 : Risch.Build.Expr := ((toTrig e1336).map (·.et)).getD (.rat 0)
-- the call-site shape: route `g0`, `n = 2`, and `normXY` normalizes it
#guard ((toXY et1336).bind normXY).isSome
-- G0 answers, as in ADR 0022's run, and the always-offering Hyp producer changes nothing
#guard tagT3 (routeTrig3 pr1336 none₂ e1336) == "base g0 integral"
#guard tag3 (routeExpr3 pr1336 none₂ et1336) == "base g0 integral"
#guard (routeExpr3 pr1336 none₂ et1336).verdict == (routeExpr2 pr1336 none₂ et1336).verdict
#guard (routeExpr3 pr1336 none₂ et1336).verdict == some true
#guard (routeTrig3 pr1336 none₂ e1336).verdict == (routeTrig pr1336 none₂ e1336).verdict

end Risch.Trig.Adr24Tests


/-! # Review controls (statement level): Hyp's `integral` identity `A + B·y = A + (w·y)′`, read in
`ℚ(x)` (`y² = P`, `y ∉ ℚ(x)`): `B = w′ + w·P′/(2P)`. Honest certificates satisfy it; forgeries
that the checks reject would make it false; W5's original-curve form uses `w/g`. -/
namespace Risch.Route.Adr24Review
open Risch Risch.Hyp Risch.Route Risch.Route.Adr24Tests
local notation "X" => Lvl.x 0
def ident (B P w : Lvl 0) : Bool := B == D0 w + w * D0 P / (2 * P)
-- eHi, normalized: `P = x³ + 1`, `w = h + b = 0 + 1`
#guard ident sHi.B (X ^ 3 + 1) (cHi.h + cHi.lin.solVal)
-- forged `b ↦ b + 1`: the identity fails
#guard !(ident sHi.B (X ^ 3 + 1) (cHi.h + cHi.lin.solVal + 1))
-- forged stored part: the original problem's `B` (not times `g`)
#guard !(ident (3 * X ^ 3 / (2 * (X ^ 3 + 1))) (X ^ 3 + 1) (cHi.h + cHi.lin.solVal))
-- W5 on the original curve `y² = a`, `a = (x³ + 1)/x²`, `g = 1/x`, `B_orig = B_norm / g`:
-- the antiderivative's `y`-part is `(h + b)/g`; `(h + b)·g` (the wrong placement) fails
#guard ((toXY eHi).bind normXY).map (·.g) == some (1 / X)
#guard ident (sHi.B / (1 / X)) ((X ^ 3 + 1) / X ^ 2) ((cHi.h + cHi.lin.solVal) / (1 / X))
#guard !(ident (sHi.B / (1 / X)) ((X ^ 3 + 1) / X ^ 2) ((cHi.h + cHi.lin.solVal) * (1 / X)))
-- the sign of `g` does not matter (`g ↦ −g`, `y ↦ −y`): `(h + b)/(−g)` with `B_orig ↦ −B_orig`
#guard ident (-(sHi.B / (1 / X))) ((X ^ 3 + 1) / X ^ 2) ((cHi.h + cHi.lin.solVal) / (-(1 / X)))
end Risch.Route.Adr24Review

namespace Risch.Trig.Adr24Review
open Risch Risch.Hyp Risch.Route Risch.Trig.Adr24Tests
local notation "X" => Lvl.x 0
def ident (B P w : Lvl 0) : Bool := B == D0 w + w * D0 P / (2 * P)
-- the trig path entry `cos³x·√(sin x)` (4.1.0:398): normalized identity, a forgery, and W5
#guard ident sA.B (2 * X ^ 3 + 2 * X) (cA.h + cA.lin.solVal)
#guard !(ident sA.B (2 * X ^ 3 + 2 * X) (cA.h + cA.lin.solVal + 1))
#guard ident (sA.B * (1 + X ^ 2)) (2 * X / (1 + X ^ 2)) ((cA.h + cA.lin.solVal) * (1 + X ^ 2))
end Risch.Trig.Adr24Review
