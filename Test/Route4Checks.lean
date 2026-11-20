import Risch.Route.Run4

/-!
# ADR 0028 amendment R: `routeExpr4`'s tests (the amendment's Appendix B, verbatim below)

`routeExpr4` on the G0X class (answers through `g0x`), on `e = x` and on producer-backed
`routeExpr3` verdicts through ADR 0024's normalized Hyp route (review M-1: kept, route and verdict),
on `runG0X`'s refusals (O3, `b = 0`), and the report guard family (review L-4).
-/

/-! ## Appendix B: tests (draft v2) -/

namespace Risch.Route.R4Tests

open Risch.Build Risch.NLM Risch.Route

/-- Empty producers (witnesses only; R6 holds for any). -/
def pr0 : Producers := ⟨fun _ => none, fun _ => none, fun _ => none⟩
def pr20 : Producers2 := ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩

/-- `A^c` as the corpus's sugar writes it. -/
def rpow (a : Expr) (c : ℚ) : Expr := .exp (.mul (.rat c) (.log a))

/-- R-exp-1226: `(eˣ + 1)/√(x + eˣ)` (Rubi: elementary). -/
def eI : Expr := .mul (.add (.exp .x) (.rat 1)) (rpow (.add .x (.exp .x)) (-1/2))
/-- R-exp-1248: `x·eˣ/√(x + eˣ)` (Rubi: no result). -/
def eN : Expr := .mul (.mul .x (.exp .x)) (rpow (.add .x (.exp .x)) (-1/2))
/-- R-exp-1255: `x/(x + eˣ)^{1/3}` (`n = 3`, Rubi: no result). -/
def eN3 : Expr := .mul .x (rpow (.add .x (.exp .x)) (-1/3))
/-- O3 (ADR 0028's guard control): `(x − 2)/√(eˣ + x²)`, elementary; `b = x²` is a square, so
`runG0X` refuses and the run keeps `routeExpr3`'s answer. -/
def eO3 : Expr := .mul (.add .x (.rat (-2))) (rpow (.add (.exp .x) (.zpow .x 2)) (-1/2))
/-- Degenerate: `b = 0`, `√(eˣ)` (hyperexponential; `runG0X` refuses). -/
def eB0 : Expr := rpow (.exp .x) (1/2)

def isG0X {e : Expr} : Routed4 e → Bool | .g0x _ => true | .base _ => false

-- the G0X class: routeExpr3 has no verdict, routeExpr4 answers with runG0X's answer
#guard (routeExpr3 pr0 pr20 eI).verdict = none
#guard (routeExpr4 pr0 pr20 eI).verdict = some true
#guard isG0X (routeExpr4 pr0 pr20 eI)
#guard (routeExpr4 pr0 pr20 eN).verdict = some false
#guard (routeExpr4 pr0 pr20 eN3).verdict = some false
-- conservativity: where routeExpr3 answers, routeExpr4 is routeExpr3 (honest input `x`; producer-backed
-- verdicts: the reviewer's guards below)
#guard (routeExpr3 pr0 pr20 .x).verdict = some true
#guard (routeExpr4 pr0 pr20 .x).verdict = some true
#guard !isG0X (routeExpr4 pr0 pr20 .x)
-- runG0X refuses: routeExpr3's answer back (O3, and the degenerate b = 0)
#guard !isG0X (routeExpr4 pr0 pr20 eO3)
#guard (routeExpr4 pr0 pr20 eO3).verdict = (routeExpr3 pr0 pr20 eO3).verdict
#guard !isG0X (routeExpr4 pr0 pr20 eB0)
#guard (routeExpr4 pr0 pr20 eB0).verdict = (routeExpr3 pr0 pr20 eB0).verdict

end Risch.Route.R4Tests


/-! ## Review M-1 (the reviewer's 9 guards, `TestsExtra.lean`, verbatim below this line):
conservativity on producer-backed routeExpr3 verdicts -/

namespace Risch.Route.R4RevTests

open Risch Risch.Build Risch.NLM Risch.Route Risch.Hyp
open Risch.Run Risch.G0 CompPoly
local notation "X" => Lvl.x 0

def none₃ : Producers := ⟨fun _ => none, fun _ => none, fun _ => none⟩
def none₂ : Producers2 := ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩
def ra (c : ℚ) (a : Expr) : Expr := .exp (.mul (.rat c) (.log a))
def aN : Expr := .mul (.add (.zpow .x 3) (.rat 1)) (.zpow .x (-2))
-- ADR 0024's eHn: routeExpr3 answers `norm hyp notElementary` with Hyp's producer; routeExpr2 none
def eHn : Expr := .mul .x (ra (1/2) aN)
def sHn : HypStored := ⟨((0 : Lvl 0)), ((1 : Lvl 0))⟩
def cHn : HypCert := ⟨((1 : Lvl 0)), (((-1 : Lvl 0) * X ^ 1) / ((3 : Lvl 0))), ((0 : Lvl 0)), .incons [(-5/2 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]⟩
def prHn : Producers := ⟨fun _ => none, fun _ => none, fun _ => some (sHn, cHn)⟩
-- ADR 0024's eHi: `norm hyp integral`
def eHi : Expr := .mul (.mul (.rat (3/2)) .x) (ra (-1/2) aN)
def sHi : HypStored := ⟨((0 : Lvl 0)), (((3 : Lvl 0) * X ^ 2) / ((2 : Lvl 0) * X ^ 3 + (2 : Lvl 0)))⟩
def cHi : HypCert := ⟨((1 : Lvl 0)), (((-1 : Lvl 0) * X ^ 1) / ((3 : Lvl 0))), ((0 : Lvl 0)), .sol ((1 : Lvl 0))⟩
def prHi : Producers := ⟨fun _ => none, fun _ => none, fun _ => some (sHi, cHi)⟩

def isG0X' {e : Expr} : Routed4 e → Bool | .g0x _ => true | .base _ => false
/-- `routeExpr3`'s answer, read back through `routeExpr4`'s `base` (route kind). -/
def kind3 {e : Expr} : Routed3 e → String
  | .base (.base (.direct (.report ..))) => "base report"
  | .base _ => "base other"
  | .hyp _ _ _ _ _ (.integral ..) => "norm hyp integral"
  | .hyp _ _ _ _ _ (.notElementary ..) => "norm hyp notElementary"
  | _ => "norm other"
def kind4 {e : Expr} : Routed4 e → String
  | .base r => kind3 r
  | .g0x _ => "g0x"

-- the precondition: routeExpr3 answers through ADR 0024's normalized route (not routeExpr2)
#guard (routeExpr2 prHn none₂ eHn).verdict = none
#guard (routeExpr3 prHn none₂ eHn).verdict = some false
#guard (routeExpr3 prHi none₂ eHi).verdict = some true
-- conservativity: routeExpr4 is routeExpr3's answer, same route, same verdict
#guard (routeExpr4 prHn none₂ eHn).verdict = some false
#guard kind4 (routeExpr4 prHn none₂ eHn) = "norm hyp notElementary"
#guard (routeExpr4 prHi none₂ eHi).verdict = some true
#guard kind4 (routeExpr4 prHi none₂ eHi) = "norm hyp integral"
-- with empty producers the same inputs are reports in both runs (no g0x: runG0X refuses)
#guard kind4 (routeExpr4 none₃ none₂ eHn) = "base report"
#guard (runG0X eHn).verdict = "refused: not in G0X (toG0X)"

end Risch.Route.R4RevTests

/-! ## Review L-4 (option (b)): every `g0x` answer replaces a `routeExpr3` report -/

namespace Risch.Route.R4L4

open Risch.Build Risch.NLM Risch.Route Risch.Route.R4Tests Risch.Route.R4RevTests

/-- `routeExpr3`'s answer is ADR 0008's report given back (no verdict, no content beyond the
report's structural meaning). -/
def isReport3 {e : Expr} : Routed3 e → Bool
  | .base (.base (.direct (.report ..))) => true
  | _ => false

/-- Where `routeExpr4` answers through `g0x`, the answer it replaces is a report. -/
def replacesReport (pr : Producers) (pr2 : Producers2) (e : Expr) : Bool :=
  match routeExpr4 pr pr2 e with
  | .g0x _ => isReport3 (routeExpr3 pr pr2 e)
  | .base _ => true

#guard replacesReport pr0 pr20 eI
#guard replacesReport pr0 pr20 eN
#guard replacesReport pr0 pr20 eN3
#guard isG0X (routeExpr4 pr0 pr20 eI) && isReport3 (routeExpr3 pr0 pr20 eI)
#guard isG0X (routeExpr4 pr0 pr20 eN) && isReport3 (routeExpr3 pr0 pr20 eN)

end Risch.Route.R4L4
