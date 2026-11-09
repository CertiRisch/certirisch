import Risch

/-!
# ADR 0008, S2: the end-to-end path test (evaluated, `#guard`)

From ADR 0008's Appendix C (the draft's `DraftPathTest.lean`, v3), unchanged apart from the
namespace; it now runs on the library's definitions.

Every stage is computed, none supplied: the free reading and the base-first order, the builder's
structure-theorem witnesses (`spanQ`, `denL`, `ratOf`), the checker (`repOf`: values, identities,
`checkTower`), and `risch` on the computed tower and value (`integrateExpr`).
-/

open Risch Risch.Build Expr

namespace Risch.Test.BuildPath

instance : Add Expr := ⟨Expr.add⟩
instance : Mul Expr := ⟨Expr.mul⟩
instance : Neg Expr := ⟨Expr.neg⟩
instance : OfNat Expr n := ⟨Expr.rat n⟩
def X : Expr := .x
def E (a : Expr) : Expr := .exp a
def Lg (a : Expr) : Expr := .log a
def dv (a b : Expr) : Expr := a * .inv b

def kindS : ReportKind → String
  | .undefined => "undefined" | .logConst => "logConst" | .expConst => "expConst"
  | .rootOverLog => "rootOverLog" | .expPair => "expPair" | .logPair => "logPair"

def res (e : Expr) : String :=
  match integrateExpr e with
  | .ran _ o _ r => s!"n={o.n} " ++ match r with
    | .integral _ _ => "integral"
    | .notElementary => "notElementary"
    | .unknown _ => "unknown"
    | .invalidTower _ => "invalidTower"
  | .report _ o _ => s!"report {kindS o.kind} at {o.pos}"
  | .failed m => s!"failed: {m}"

/-- The path example: `2e^{2x} + eˣ + (log x + log(x²))/x`. Post-order meets `e^{2x}` before
`eˣ`; the base-first order visits `eˣ` first (generator), then `e^{2x} = t₁²` (exp rewrite),
`log x` (generator), `log(x²) = 2t₂` (log rewrite). The tower `eˣ, log x` is checked regular, and
`risch` integrates `2t₁² + t₁ + 3t₂/x` (`t₁² + t₁ + 3t₂²/2`). -/
def ePath : Expr := 2 * E (2 * X) + E X + dv (Lg X + Lg (X * X)) X

#guard res ePath == "n=2 integral"
-- without the base-first order the same expression is an exp pair (rule 14's coverage loss shape)
#guard (match build ePath false with
  | .report w => (match checkReport ePath w with | .ok o => kindS o.kind | .error m => m)
  | _ => "no report") == "expPair"

-- `notElementary` through the same path: `e^{x²}` and `1/log x`.
#guard res (E (X * X)) == "n=1 notElementary"
#guard res (dv 1 (Lg X)) == "n=1 notElementary"

-- Reports through `integrateExpr`.
#guard res (Lg X + Lg (2 * X)) == "report logConst at 4"
#guard res (dv (E (3 * X)) (E (2 * X) + 1)) == "report expPair at 3"
-- totality (H-1): v1 answered `failed` here (its computed citation was position 0)
#guard res (Lg 2 + E 1 + E 2) == "report expConst at 3"

end Risch.Test.BuildPath
