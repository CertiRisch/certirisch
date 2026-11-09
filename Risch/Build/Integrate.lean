import Risch.Build.Builder
import Risch.Structure.Switch

/-!
# ADR 0008: integration of expressions (D8)

Moved from the signed-off draft (ADR 0008 v3, Appendix A; signed off 2026-11-09) unchanged:
`ExprResult`, `integrateExpr` (build, check, run `risch` on the computed tower and value) and
`ExprResult.Holds` (what an answer claims in an exp/log structure). Its statements (body
equations, totality, E2E) are S5's and S6's.
-/

universe u

namespace Risch.Build

open Risch
open scoped Differential

/-! ## D8: integration of expressions -/

/-- **D8.** The answer for an expression: `risch` on a checked representation, or a checked
report, or a builder failure. `ran` records that the answer is **`risch` on the computed tower and
value** (`integrateExpr_ran`). -/
inductive ExprResult (e : Expr) where
  | ran (c : RepCert) (o : RepOut) (h : repOf e c = .ok o) (r : RischResult o.T o.top)
  | report (w : ReportCert) (o : ReportOut) (h : checkReport e w = .ok o)
  | failed (msg : String)

/-- **D8.** Build, check, integrate. -/
def integrateExpr (e : Expr) : ExprResult e :=
  match build e with
  | .rep c =>
    match h : repOf e c with
    | .ok o => .ran c o h (risch o.T o.top)
    | .error m => .failed m
  | .report w =>
    match h : checkReport e w with
    | .ok o => .report w o h
    | .error m => .failed m
  | .failed m => .failed m

section Meaning

variable {L : Type u} [Field L] [Differential L]

/-- **D8, the meaning of an answer** in `S` at `X`, through the realization the embedding gives:
`integral` and `notElementary` are claims about `e.eval S X` in `L`. -/
def ExprResult.Holds {e : Expr} (S : ExpLog L) (X : L) : ExprResult e → Prop
  | .ran _ o _ r =>
    match r with
    | .integral _ _ => HasElementaryIntegral L (e.eval S X)
    | .notElementary => ¬ HasElementaryIntegralAnyConstants L (e.eval S X)
    | .invalidTower _ => ¬ IsRegularTower o.T
    | .unknown (.parametricLogDeriv qs _) =>
        (∀ q ∈ qs, ¬ q.Holds) → ¬ HasElementaryIntegralAnyConstants L (e.eval S X)
    | .unknown _ => True
  | .report w o _ => if o.kind = .undefined then ¬ e.Defined S X else o.Holds e w.rep S X
  | .failed _ => True

end Meaning

end Risch.Build
