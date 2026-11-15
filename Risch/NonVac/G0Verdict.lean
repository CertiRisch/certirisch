import Risch.Route.NoFlip
import Risch.Route.Run2Final
import Risch.Route.Run3

/-!
# ADR 0030, M4: a route-`g0` verdict implies K7's hypotheses (review L-1)

The reviewer's lemmas (`~/scratch/review-adr30/d/G0Verdict.lean`, `notes/reviews/2026-11-14-adr30.md`
L-1), adopted unchanged apart from the namespace (theirs was `Review30`) and this docstring:

* `g0_verdict_hmod`: a `routeExpr` answer on route `g0` with a verdict carries a checked G0
  certificate and a regular stored tower (K8's left disjunct);
* `routed_no_flip_of_g0_verdict`: so K8's conclusion for `routeExpr`;
* `routed2_no_flip_of_g0_verdict`, `routed3_no_flip_of_g0_verdict`: N8's and W8d's conclusions,
  through `routeExpr2_sound`/`routeExpr3_sound` at K7's `C` (their `hmod` fixes
  `C = AlgebraicClosure ℚ`, which K7's statement does not provide).

These cover ADR 0030's 22 route-`g0` refusals (§4.9): the algebraic case, answered by route `g0`.
-/

open Risch Risch.Build Risch.G0 Risch.G0.Sub Risch.Hyp Risch.Route
open scoped Differential

namespace Risch.NonVac


theorem g0_verdict_hmod {pr : Producers} {e : Expr} {p : XYProblem} {hp : toXY e = some p}
    {hk : p.kind = .g0} {s : G0Stored} {r : G0Result (p.toG0 s)}
    (hr : routeExpr pr e = .g0 p hp hk s r) {b : Bool} (hv : (routeExpr pr e).verdict = some b) :
    ∃ (p : XYProblem) (s : G0Stored) (c : ParamCert), toXY e = some p ∧
      p.kind = .g0 ∧ checkParam (p.toG0 s) c = true ∧ checkSrc (p.toG0 s) c = true ∧
      IsRegularTower s.T := by
  obtain ⟨-, ⟨c, -, hrc⟩, hinv⟩ := routeExpr_g0 pr e p hp hk s r hr
  rcases r with ⟨c', hc', hs', rr⟩ | why
  · have hrr := (rischG0Core_answer _ _ _ c' hc' hs' rr hrc.symm).2
    have hreg : IsRegularTower s.T := isRegularTower_of_ne_invalid (f := gOf (p.toG0 s) c')
      (fun w hw => by
        have : rr = .invalidTower w := hrr.trans hw
        subst this; simp [g0Invalid] at hinv)
    exact ⟨p, s, c', hp, hk, hc', hs', hreg⟩
  · rw [hr] at hv; simp [Routed.verdict] at hv

/-- K8 for an input with a `g0` verdict (any one run). -/
theorem routed_no_flip_of_g0_verdict {pr0 : Producers} {e : Expr} {p : XYProblem}
    {hp : toXY e = some p} {hk : p.kind = .g0} {s : G0Stored} {r : G0Result (p.toG0 s)}
    (hr : routeExpr pr0 e = .g0 p hp hk s r) {b : Bool} (hv : (routeExpr pr0 e).verdict = some b)
    (pr₁ pr₂ : Producers) (h₁ : (routeExpr pr₁ e).verdict = some true)
    (h₂ : (routeExpr pr₂ e).verdict = some false) : False :=
  routed_no_flip (Or.inl (g0_verdict_hmod hr hv)) pr₁ pr₂ h₁ h₂

/-- N8's conclusion for an input with a `g0` verdict, through K7's model (any `C`). -/
theorem routed2_no_flip_of_g0_verdict {pr0 : Producers} {e : Expr} {p : XYProblem}
    {hp : toXY e = some p} {hk : p.kind = .g0} {s : G0Stored} {r : G0Result (p.toG0 s)}
    (hr : routeExpr pr0 e = .g0 p hp hk s r) {b : Bool} (hv : (routeExpr pr0 e).verdict = some b)
    (pr pr' : Producers) (pr2 pr2' : Producers2) :
    ¬ ((routeExpr2 pr pr2 e).verdict = some true ∧ (routeExpr2 pr' pr2' e).verdict = some false) := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨p, s, c, hp, hk, hc, hs, hreg⟩ := g0_verdict_hmod hr hv
  obtain ⟨L, C, _, _, _, _, _, _, S, X, hconst, hC, hX, hgen, hdef⟩ :=
    routed_model_g0 hp hk s hc hs hreg
  exact verdict2_false_holds _ h₂ (routeExpr2_sound pr' pr2' e hconst hC S X hX hgen hdef)
    (routeExpr2_integral pr pr2 e hconst hC S X hX hgen hdef h₁)

/-- W8d's conclusion for an input with a `g0` verdict, through K7's model (any `C`). -/
theorem routed3_no_flip_of_g0_verdict {pr0 : Producers} {e : Expr} {p : XYProblem}
    {hp : toXY e = some p} {hk : p.kind = .g0} {s : G0Stored} {r : G0Result (p.toG0 s)}
    (hr : routeExpr pr0 e = .g0 p hp hk s r) {b : Bool} (hv : (routeExpr pr0 e).verdict = some b)
    (pr pr' : Producers) (pr2 pr2' : Producers2) :
    ¬ ((routeExpr3 pr pr2 e).verdict = some true ∧ (routeExpr3 pr' pr2' e).verdict = some false) := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨p, s, c, hp, hk, hc, hs, hreg⟩ := g0_verdict_hmod hr hv
  obtain ⟨L, C, _, _, _, _, _, _, S, X, hconst, hC, hX, hgen, hdef⟩ :=
    routed_model_g0 hp hk s hc hs hreg
  exact verdict3_false_holds _ h₂ (routeExpr3_sound pr' pr2' e hconst hC S X hX hgen hdef)
    (routeExpr3_integral pr pr2 e hconst hC S X hX hgen hdef h₁)

end Risch.NonVac
