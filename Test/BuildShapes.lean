import Risch

/-!
# ADR 0008, S2: shapes, reports and changed expectations

From ADR 0008's Appendix B (the draft's `DraftTests.lean`, v3), split in three (re-review N-3):
`Test/BuildShapes.lean`, `Test/BuildForgeries.lean`, `Test/BuildTotality.lean`; the path test
(Appendix C) is `Test/BuildPath.lean`. Guards unchanged; they now run on the library's
definitions (`Risch/Build/`).

Honest controls, rewrites within ℚ, the base-generator-first order with its negative control, the reports, degenerate inputs, the conditions, log groups and the free reading.

`shape e` runs the builder and then the checker on its output (no `risch`): `ok n=…` (a checked
representation over a regular tower of `n` steps), `report …` (a checked report and its computed
kind), or `failed …` / `rejected …`. `chk e c` and `chkR e w` run the checkers on hand-written
(forged) certificates.
-/

open Risch Risch.Build Expr

namespace Risch.Test.BuildShapes

namespace T

instance : Add Expr := ⟨Expr.add⟩
instance : Mul Expr := ⟨Expr.mul⟩
instance : Neg Expr := ⟨Expr.neg⟩
instance : OfNat Expr n := ⟨Expr.rat n⟩
def q (r : ℚ) : Expr := .rat r
def X : Expr := .x
def E (a : Expr) : Expr := .exp a
def Lg (a : Expr) : Expr := .log a
def sub (a b : Expr) : Expr := a + -b
def dv (a b : Expr) : Expr := a * .inv b
def pw (a : Expr) (k : ℤ) : Expr := .zpow a k

def kindS : ReportKind → String
  | .undefined => "undefined" | .logConst => "logConst" | .expConst => "expConst"
  | .rootOverLog => "rootOverLog" | .expPair => "expPair" | .logPair => "logPair"

def chk (e : Expr) (c : RepCert) : String :=
  match repOf e c with
  | .ok o => s!"ok n={o.n}"
  | .error m => s!"rejected: {m}"

def chkR (e : Expr) (w : ReportCert) : String :=
  match checkReport e w with
  | .ok o => s!"report {kindS o.kind} at {o.pos}"
  | .error m => s!"rejected: {m}"

def shape (e : Expr) (baseFirst : Bool := true) : String :=
  match build e baseFirst with
  | .rep c => chk e c
  | .report w => chkR e w
  | .failed m => s!"failed: {m}"

/-! ## Honest controls: regular inputs build one generator per step, no rewrite, no report -/

#guard shape (Lg X * Lg (X + 1)) == "ok n=2"
#guard shape (E X + E (X * X)) == "ok n=2"
#guard shape (E (X * Lg X)) == "ok n=2"              -- xˣ: log x, exp(x·t₁)
#guard shape (E (X + 1)) == "ok n=1"                 -- e^{x+1} alone: a generator, not a report

/-! ## Rewrites within ℚ -/

#guard shape (Lg X + Lg (X * X)) == "ok n=1"           -- log(x²) = 2t₁
#guard shape (Lg (X * X) + Lg X) == "ok n=1"
  -- v2 groups logs (L-5): log x first, log(x²) = 2t₁. v1: "report logPair at 3" (r = 1/2,
  -- N = 2; log rewrites need N = 1); the control keeps v1's order:
#guard shape (Lg (X * X) + Lg X) (baseFirst := false) == "report logPair at 3"
#guard shape (E X + E (2 * X)) == "ok n=1"             -- e^{2x} = t₁²
#guard shape (E X * E (X * X) + E (X + X * X)) == "ok n=2"
#guard shape (Lg X + E (Lg X)) == "ok n=1"              -- exp(log x) = x
#guard shape (E X + Lg (E X)) == "ok n=1"               -- log(eˣ) = x
#guard shape (E (2 * Lg X)) == "ok n=1"                 -- exp(2 log x) = x²
#guard shape (Lg X + E X + Lg (X * E X)) == "ok n=2"   -- log(x eˣ) = t₁ + x

/-! ## The base-generator-first order (and its negative control) -/

#guard shape (E (2 * X) + E X) == "ok n=1"
#guard shape (E (2 * X) + E X) (baseFirst := false) == "report expPair at 4"
#guard shape (E (2 * X + 2) + E (X + 1)) == "ok n=1"    -- the free reading sees 2x+2 = 2(x+1)
#guard shape (E (2 * X + 2) + E (X + 1)) (baseFirst := false) == "report expPair at 7"
#guard shape (E (q (1/2) * X) + E X) == "ok n=1"       -- base e^{x/2}: eˣ = t₁²
#guard shape (E X + E (q (1/2) * X)) == "ok n=1"
#guard shape (E X + E (q (1/2) * X)) (baseFirst := false) == "report expPair at 4"
#guard shape (E (2 * (X * Lg X)) + E (X * Lg X)) == "ok n=2"  -- free reading: log x is a variable
-- R-exp-1183/1184's shape: the base eˣ is not a subterm, so a pair report (rule 14, the ADR):
-- base-first visits e^{2x} (factor 2/3) first, and cites e^{3x} (position 3): (e^{3x})² = t₁³
#guard shape (dv (E (3 * X)) (E (2 * X) + 1)) == "report expPair at 3"
#guard shape (dv (E (3 * X)) (sub (E (2 * X)) 1)) == "report expPair at 3"

/-! ## Reports: new constants, roots over logs, pairs, undefined -/

#guard shape (Lg X + Lg (2 * X)) == "report logConst at 4"   -- log 2
#guard shape (Lg 2) == "report logConst at 1"
#guard shape (Lg X + Lg (-X)) == "report undefined at 3"     -- κ = −1: −1 ∉ P (v3; v2: logConst)
#guard shape (Lg (-1)) == "report undefined at 2"             -- log(−1) (v3)
#guard shape (Lg X + Lg (-(2 * X))) == "report logConst at 5"  -- κ = −2: can be defined (`logNegTwo_defined`)
#guard shape (Lg (-2)) == "report logConst at 2"
#guard shape (E X + E (X + 1)) == "report expConst at 4"     -- e
#guard shape (E 1) == "report expConst at 1"
#guard shape (E X + E (q (1/2) * X + 1)) == "report expConst at 6"
#guard shape (E (q (1/2) * Lg X)) == "report rootOverLog at 4"  -- √x
#guard shape (E (q (1/3) * Lg X) * E X) == "report rootOverLog at 4"
-- the kind is a label, not "not in ℚ(x)" (L-1): exp(½·log(x²)) = ±x is `rootOverLog`
#guard shape (E (q (1/2) * Lg (X * X))) == "report rootOverLog at 5"
#guard shape (Lg X + E (q (1/2) * Lg (X * X))) == "ok n=1"
#guard shape (Lg (sub X X)) == "report undefined at 3"
#guard shape (dv 1 (sub (E X) (E X))) == "report undefined at 5"
#guard shape (pw (sub X X) (-1)) == "report undefined at 3"
#guard shape (E (Lg (sub X X))) == "report undefined at 3"
-- the sign conflict: log(−(x+1)) and log(x+1) over log((x+1)²); with N = 2 log rewrites this
-- would check while being defined nowhere. v2's log groups visit log(x+1) first, so log(−(x+1))
-- gives κ = −1, which v3 reports as `undefined` (v2: `logConst`); v1's order (the control) gives
-- the log pair.
#guard shape (Lg ((X + 1) * (X + 1)) + Lg (X + 1) + Lg (-(X + 1))) == "report undefined at 8"
#guard shape (Lg ((X + 1) * (X + 1)) + Lg (X + 1) + Lg (-(X + 1))) (baseFirst := false)
  == "report logPair at 5"

/-! ## Degenerate inputs -/

#guard shape (q 3) == "ok n=0"
#guard shape X == "ok n=0"
#guard shape (Lg 1) == "ok n=0"           -- rw N = 1, k = []: value 0
#guard shape (E 0) == "ok n=0"            -- rw: value 1
#guard shape (pw X 0) == "ok n=0"
#guard shape (pw (sub X X) 0) == "ok n=0" -- 0⁰ = 1: not undefined
#guard shape (E (Lg 1)) == "ok n=0"
#guard shape (Lg (E 0)) == "ok n=0"
#guard shape (Lg X + Lg 1) == "ok n=1"    -- a zero exponent vector at level 1: rw 1 [0]
/-! ## Conditions (M-1): every `exp` argument is listed, not only `log` arguments -/

-- exp(1/x): undefined on an interval containing 0 (a pole of the exp argument); v1's
-- `obligations` (log arguments only) was empty here
#guard (E (dv 1 X)).conditions == [.nonzero X, .expArg (dv 1 X)]
#guard ((E (dv 1 X)).subterms.filterMap fun | .log a => some a | _ => none) == []
#guard (Lg X + E (pw X (-2))).conditions == [.logArg X, .nonzero X, .expArg (pw X (-2))]
#guard (pw X 2).conditions == []                -- a non-negative power has no condition

/-! ## Log groups (L-5) and their negative control -/

#guard shape (Lg (pw X 3) + Lg (pw X 2) + Lg X) == "ok n=1"        -- base log x
#guard shape (Lg (pw X 3) + Lg (pw X 2) + Lg X) (baseFirst := false) == "report logPair at 4"
#guard shape (Lg (pw (Lg X) 2) + Lg (Lg X)) == "ok n=2"            -- base log(log x)
#guard shape (Lg (pw (Lg X) 2) + Lg (Lg X)) (baseFirst := false) == "report logPair at 4"
#guard shape (Lg (pw X 2) + Lg (pw X 3)) == "report logPair at 4"  -- base log x² : log x³ = (3/2)t₁
-- S5's L-1 follow-up: `powRatio` takes a signed `a`, so log(x⁻²) groups with log x (new guard;
-- v3's builder missed this group, ADR "The visiting order"); the search stays bounded (|a| ≤ 4):
-- log(x⁻⁵) + log x is still a pair (negative control)
#guard shape (Lg (pw X (-2)) + Lg X) == "ok n=1"
#guard shape (Lg (pw X (-5)) + Lg X) == "report logPair at 3"

/-! ## The free reading and the order -/

-- positions: 0 `2`, 1 `x`, 2 `2x`, 3 `e^{2x}`, 4 `eˣ`, 5 the sum: the base `eˣ` first
#guard visitOrder (E (2 * X) + E X) == [1, 4, 0, 2, 3, 5]
#guard visitOrder (E (2 * X) + E X) false == [0, 1, 2, 3, 4, 5]




end T

end Risch.Test.BuildShapes
