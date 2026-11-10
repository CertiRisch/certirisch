import Risch.Route.ModelSub

/-!
# ADR 0014, R2: no flip (K8)
-/

universe u

namespace Risch.Route

open Risch Risch.Build Risch.G0 Risch.G0.Sub Risch.Hyp
open scoped Differential

/-- A routed `notElementary` verdict, under its meaning, says `e` has no elementary integral. -/
theorem verdict_false_holds {L : Type u} [Field L] [Differential L] {C : Type u} [Field C]
    [CharZero C] [Algebra C L] {e : Expr} {S : ExpLog L} {X : L} (r : Routed e)
    (h : r.verdict = some false) (hH : r.Holds C S X) :
    ¬ HasElementaryIntegralAnyConstants L (e.eval S X) := by
  cases r with
  | direct r =>
    rcases r with ⟨c, o, ho, rr⟩ | _ | _
    · cases rr <;> simp [Routed.verdict] at h
      exact hH
    all_goals simp [Routed.verdict] at h
  | g0 p hp hk s r =>
    rcases r with ⟨c', hc', hs', rr⟩ | why
    · cases rr with
      | notElementary => exact hH
      | _ => simp [Routed.verdict] at h
    · simp [Routed.verdict] at h
  | sub p k hp hk s r =>
    rcases r with ⟨c', hc', hs', rr⟩ | why
    · cases rr with
      | notElementary => exact hH
      | _ => simp [Routed.verdict] at h
    · simp [Routed.verdict] at h
  | hyp p hp hk hn s r =>
    rcases r with ⟨c', hh, hb⟩ | ⟨c', hh, hl⟩ | why
    · simp [Routed.verdict] at h
    · exact hH
    · simp [Routed.verdict] at h

/-- **K8 (v2: no flip; included, on the routes K7 and K7-sub cover).** If a checked G0
certificate (K7's condition) or a checked G0.Sub certificate (K7-sub's) exists for `e`'s routed
input, no two producers' routed answers for `e` are `integral` and `notElementary`. -/
theorem routed_no_flip {e : Expr}
    (hmod : (∃ (p : XYProblem) (s : G0Stored) (c : ParamCert), toXY e = some p ∧
        p.kind = .g0 ∧ checkParam (p.toG0 s) c = true ∧ checkSrc (p.toG0 s) c = true ∧
        IsRegularTower s.T) ∨
      (∃ (p : XYProblem) (k : SubKind) (s : G0Stored) (c : ParamCert), toXY e = some p ∧
        p.kind = .sub k ∧ checkParamS (p.toSub k s) c = true ∧
        checkSrcS (p.toSub k s) c = true ∧ IsRegularTower s.T))
    (pr₁ pr₂ : Producers)
    (h₁ : (routeExpr pr₁ e).verdict = some true) (h₂ : (routeExpr pr₂ e).verdict = some false) :
    False := by
  obtain ⟨L, C, _, _, _, _, _, _, S, X, hconst, hC, hX, hgen, hdef⟩ :
      ∃ (L C : Type) (_ : Field L) (_ : Differential L) (_ : Field C) (_ : IsAlgClosed C)
        (_ : CharZero C) (_ : Algebra C L) (S : ExpLog L) (X : L),
        (∀ c : C, (algebraMap C L c)′ = 0) ∧ (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) ∧
        X′ = 1 ∧
        IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ ∧
        e.Defined S X := by
    rcases hmod with ⟨p, s, c, hp, hk, hc, hs, hreg⟩ | ⟨p, k, s, c, hp, hk, hc, hs, hreg⟩
    · exact routed_model_g0 hp hk s hc hs hreg
    · exact routed_model_sub hp hk s hc hs hreg
  have hI := routeExpr_integral pr₁ e hconst hC S X hX hgen hdef h₁
  have hN := verdict_false_holds _ h₂ (routeExpr_sound pr₂ e hconst hC S X hX hgen hdef)
  exact hN hI.anyConstants

end Risch.Route
