import Risch.Route.Run4
/-! ## Amendment R2 (signed off 2026-11-16): the trigger is an allowlist

`runG0X` may replace only a checked `report rootOverLog` of `routeExpr3` (RR2′, RR15–RR17). ADR 0031
amendment R's review H-1 found `routeExpr5` replacing a checked `undefined` report; these guards
pin that `routeExpr4` keeps it, on that review's inputs `√(x−x)` and `√0` and on undefined variants
of amendment R's own G0X entries, and that the allowlist still admits the G0X entries. The guards
on `g0xTrigger` itself catch the mutant "allowlist dropped" (`runG0X` refuses all of these inputs,
so the run alone cannot show it). -/

namespace Risch.Route.R4R2

open Risch.Build Risch.NLM Risch.Route

/-- Empty producers (witnesses only). -/
def pr0 : Producers := ⟨fun _ => none, fun _ => none, fun _ => none⟩
def pr20 : Producers2 := ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩
def rpow (a : Expr) (c : ℚ) : Expr := .exp (.mul (.rat c) (.log a))
/-- Amendment R's entries (Test/Route4Checks.lean): R-exp-1226, R-exp-1248, R-exp-1255. -/
def eI : Expr := .mul (.add (.exp .x) (.rat 1)) (rpow (.add .x (.exp .x)) (-1/2))
def eN : Expr := .mul (.mul .x (.exp .x)) (rpow (.add .x (.exp .x)) (-1/2))
def eN3 : Expr := .mul .x (rpow (.add .x (.exp .x)) (-1/3))
def isG0X {e : Expr} : Routed4 e → Bool | .g0x _ => true | .base _ => false

/-- The kind of `routeExpr3`'s answer when it is ADR 0008's report. -/
def reportKind3 {e : Expr} : Routed3 e → Option ReportKind
  | .base (.base (.direct (.report _ o _))) => some o.kind
  | _ => none

def zero : Expr := .add .x (.mul (.rat (-1)) .x)   -- x − x
/-- ADR 0031 R's review H-1: `√(x − x)` and `√0`. -/
def eU1 : Expr := rpow zero (1/2)
def eU2 : Expr := rpow (.rat 0) (1/2)
/-- Amendment R's G0X entries made undefined elsewhere in `e`. -/
def eU3 : Expr := .add eI (.inv zero)
def eU4 : Expr := .mul eI (.zpow zero (-1))
def eU5 : Expr := .add eN (.inv zero)
def eU6 : Expr := .add eI (.inv (.rat 0))

-- H-1's inputs: routeExpr3 gives the checked `undefined` report; the trigger does not fire; kept
#guard reportKind3 (routeExpr3 pr0 pr20 eU1) = some .undefined
#guard reportKind3 (routeExpr3 pr0 pr20 eU2) = some .undefined
#guard !g0xTrigger (routeExpr3 pr0 pr20 eU1)
#guard !g0xTrigger (routeExpr3 pr0 pr20 eU2)
#guard !isG0X (routeExpr4 pr0 pr20 eU1) && (routeExpr4 pr0 pr20 eU1).verdict = none
#guard !isG0X (routeExpr4 pr0 pr20 eU2) && (routeExpr4 pr0 pr20 eU2).verdict = none
-- the undefined variants: toG0X refuses them, routeExpr4 keeps routeExpr3's answer
#guard [eU3, eU4, eU5, eU6].all fun e => (toG0X e).isNone
#guard [eU3, eU4, eU5, eU6].all fun e =>
  !isG0X (routeExpr4 pr0 pr20 e) && (routeExpr4 pr0 pr20 e).verdict = (routeExpr3 pr0 pr20 e).verdict
-- the allowlist admits the G0X entries: rootOverLog, the trigger fires (Test/Route4Checks.lean
-- guards that routeExpr4 answers them through g0x)
#guard [eI, eN, eN3].all fun e =>
  reportKind3 (routeExpr3 pr0 pr20 e) = some .rootOverLog && g0xTrigger (routeExpr3 pr0 pr20 e)
-- the trigger is false off reports: an answer with a verdict (`x`) and a refusal's base (O3's kind)
#guard !g0xTrigger (routeExpr3 pr0 pr20 .x)

end Risch.Route.R4R2
