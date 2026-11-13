import Risch.Trig.Defs

/-!
# Trig descent: S1, provenance (ADR 0022, stage S1)

S1 `routeTrig_eq`: the trig route's verdict is `routeExpr2`'s on the computed `e_t` (signed off
2026-11-12, verbatim from Appendix A).
-/

namespace Risch.Trig

open Risch Risch.Build Risch.M2I Risch.G0 Risch.G0K Risch.Route

/-- **S1 (provenance).** `routeTrig`'s answer is `routeExpr2`'s on the computed `e_t`. -/
theorem routeTrig_eq (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) : (routeTrig pr pr2 e).verdict = (routeExpr2 pr pr2 p.et).verdict := by
  unfold routeTrig
  split
  · simp_all
  · simp_all [TrigRouted.verdict]
    subst_vars
    rfl

end Risch.Trig
