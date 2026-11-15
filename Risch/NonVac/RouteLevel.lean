import Risch.NonVac.CanonAccept
import Risch.Route.Run2

/-!
# ADR 0030 F7, R2: S7a–c, the route-level forms of K7-hyp and N7

Signed off 2026-11-15 (ADR 0030 amendment F7, draft v3, Appendix F7-C; statements verbatim apart
from the namespace). Every verdict of routes `hyp` (ADR 0014) and `hypB`/`hypK` (ADR 0017) comes
with an accepted model certificate, so S5 applies on every input these routes answer.

Existential (lead, F7 answer 3): each proof decomposes the verdict (a verdict's constructor carries
`checkCurve` and `checkSrcH`; `refused` has none) and applies `canon_accepts` to the canonical
certificate. No statement depends on the untrusted inverse helper succeeding.
-/

namespace Risch.NonVac

open Risch Risch.Build Risch.Route Risch.Hyp Risch.HypK

/-- A stage-2a result with a verdict has passed the curve and source checks. -/
theorem hyp_checks_of_verdict {inp : HypInput} (r : HypResult inp)
    (h : r matches .integral .. ∨ r matches .notElementary ..) :
    ∃ c, checkCurve inp c = true ∧ checkSrcH inp = true := by
  rcases r with ⟨c, h1, -⟩ | ⟨c, h1, -⟩ | _
  · simp only [Bool.and_eq_true] at h1; exact ⟨c, h1.1.1.1.1, h1.1.1.1.2⟩
  · simp only [Bool.and_eq_true] at h1; exact ⟨c, h1.1.1.1.1, h1.1.1.1.2⟩
  · simp at h

/-- **S7a (K7-hyp, route-level).** A verdict of ADR 0014's router on route `hyp` comes with an
accepted model certificate (so S5 applies: no flip on that input). Existential (lead, F7 answer 3):
the proof decomposes the verdict and applies `canon_accepts`; no statement depends on the
untrusted inverse helper succeeding. -/
theorem routed_check_of_hyp {pr : Producers} {e : Expr} {p : XYProblem} {hp : toXY e = some p}
    {hk : p.kind = .g0} {hn : p.n = 2} {s : HypStored} {r : HypResult (p.toHyp s)}
    (hr : routeExpr pr e = .hyp p hp hk hn s r) {b : Bool}
    (hv : (routeExpr pr e).verdict = some b) : ∃ c : MCert, modelCheck e c = true := by
  rw [hr] at hv
  obtain ⟨c, hc, hs⟩ := hyp_checks_of_verdict r (by rcases r with _ | _ | _ <;> simp_all [Routed.verdict])
  exact ⟨canonCert e, canon_accepts hp hk hn s hc hs⟩

/-- **S7b (N7 for HypB, route-level).** -/
theorem routed2_check_of_hypB {pr : Producers} {pr2 : Producers2} {e : Expr} {p : XYProblem}
    {hp : toXY e = some p} {hk : p.kind = .g0} {hn : p.n = 2} {s : HypStored}
    {r : HypBResult (p.toHyp s)} (hr : routeExpr2 pr pr2 e = .hypB p hp hk hn s r) {b : Bool}
    (hv : (routeExpr2 pr pr2 e).verdict = some b) : ∃ c : MCert, modelCheck e c = true := by
  rw [hr] at hv
  suffices ∃ c, checkCurve (p.toHyp s) c = true ∧ checkSrcH (p.toHyp s) = true by
    obtain ⟨c, hc, hs⟩ := this
    exact ⟨canonCert e, canon_accepts hp hk hn s hc hs⟩
  rcases r with r' | ⟨c, h1⟩ | ⟨c, c₂, h1, -⟩ | _
  · exact hyp_checks_of_verdict r' (by rcases r' with _ | _ | _ <;> simp_all [Routed2.verdict])
  · simp only [Bool.and_eq_true] at h1; exact ⟨c.toCert, h1.1.1, h1.1.2⟩
  · simp only [Bool.and_eq_true] at h1; exact ⟨c.toCert, h1.1.1, h1.1.2⟩
  · simp [Routed2.verdict] at hv

/-- **S7c (N7 for HypK, route-level).** -/
theorem routed2_check_of_hypK {pr : Producers} {pr2 : Producers2} {e : Expr} {p : XYProblem}
    {hp : toXY e = some p} {hk : p.kind = .g0} {hn : p.n = 2} {s : HypStored} {o : HypKOffer}
    {r : HypKResult (QF o.d) (p.toHyp s)} (hr : routeExpr2 pr pr2 e = .hypK p hp hk hn s o r)
    {b : Bool} (hv : (routeExpr2 pr pr2 e).verdict = some b) :
    ∃ c : MCert, modelCheck e c = true := by
  rw [hr] at hv
  rcases r with _ | ⟨c, h1⟩ | _
  · simp [Routed2.verdict] at hv
  · simp only [Bool.and_eq_true] at h1
    exact ⟨canonCert e, canon_accepts hp hk hn s h1.1.1 h1.1.2⟩
  · simp [Routed2.verdict] at hv

end Risch.NonVac
