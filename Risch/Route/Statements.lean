import Risch.Route.Run

/-!
# ADR 0014, R2: the statements K2–K8 (stated; proofs in progress)
-/

universe u

namespace Risch.Route

open Risch Risch.Build Risch.G0 Risch.G0.Sub Risch.Hyp
open scoped Differential

section Statements

variable {L : Type u} [Field L] [Differential L]

variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]


/-- **K3 (the G0.Sub bridge).** As K2, for ADR 0010's checks and realizations. -/
theorem sub_bridge {e : Expr} {p : XYProblem} {k : SubKind} (hp : toXY e = some p)
    (hk : p.kind = .sub k) (s : G0Stored) {c : ParamCert}
    (hc : checkParamS (p.toSub k s) c = true) (hs : checkSrcS (p.toSub k s) c = true)
    (hreg : IsRegularTower s.T)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) :
    ∃ R : SubRealization (p.toSub k s) C L, R.srcVal (p.toSub k s).src.f = e.eval S X := by
  sorry


/-- **K4 (the Hyp bridge).** With Hyp's curve check on the routed input (`n = 2`), E2E's
hypotheses give a `D`-stable `K = C(x, y) ⊆ L`, a realization of the routed problem in `K`
whose source integrand is `e`'s value, and the transport of non-elementarity from `K` to `L`
(`L = K(log a)`, one log step over `K`). -/
theorem hyp_bridge {e : Expr} {p : XYProblem} (hp : toXY e = some p) (hk : p.kind = .g0)
    (hn : p.n = 2) (s : HypStored) {c : HypCert} (hc : checkCurve (p.toHyp s) c = true)
    (hsrc : checkSrcH (p.toHyp s) = true)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) :
    ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : HypRealization (p.toHyp s) C K, ((R.srcVal : K) : L) = e.eval S X ∧
        (HasElementaryIntegralAnyConstants L (e.eval S X) →
          HasElementaryIntegralAnyConstants K R.srcVal) := by
  sorry



/-- **K5 (the routed end-to-end statement).** Under `integrateExpr_sound`'s hypotheses, for
**every** producer, the routed answer holds. -/
theorem routeExpr_sound (pr : Producers) (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) : (routeExpr pr e).Holds C S X := by
  sorry

/-- **K5′ (v2, the corollary).** Under K5's hypotheses, a routed `integral` (any route, or ADR
0008's own) gives an elementary integral of `e`'s value: v1's meaning. -/
theorem routeExpr_integral (pr : Producers) (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (h : (routeExpr pr e).verdict = some true) :
    HasElementaryIntegral L (e.eval S X) := by
  sorry

end Statements

/-- **K7 (non-vacuity, route `g0`).** For a checked G0 certificate on the routed input and a
regular stored tower, E2E's hypotheses are satisfiable with `e` defined. -/
theorem routed_model_g0 {e : Expr} {p : XYProblem} (hp : toXY e = some p) (hk : p.kind = .g0)
    (s : G0Stored) {c : ParamCert} (hc : checkParam (p.toG0 s) c = true)
    (hs : checkSrc (p.toG0 s) c = true) (hreg : IsRegularTower s.T) :
    ∃ (L C : Type) (_ : Field L) (_ : Differential L) (_ : Field C) (_ : IsAlgClosed C)
      (_ : CharZero C) (_ : Algebra C L) (S : ExpLog L) (X : L),
      (∀ c : C, (algebraMap C L c)′ = 0) ∧ (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) ∧
      X′ = 1 ∧
      IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ ∧
      e.Defined S X := by
  sorry

/-- **K7-sub (v2, M-1: non-vacuity, route `sub`).** As K7, for ADR 0010's checks. -/
theorem routed_model_sub {e : Expr} {p : XYProblem} {k : SubKind} (hp : toXY e = some p)
    (hk : p.kind = .sub k) (s : G0Stored) {c : ParamCert}
    (hc : checkParamS (p.toSub k s) c = true) (hs : checkSrcS (p.toSub k s) c = true)
    (hreg : IsRegularTower s.T) :
    ∃ (L C : Type) (_ : Field L) (_ : Differential L) (_ : Field C) (_ : IsAlgClosed C)
      (_ : CharZero C) (_ : Algebra C L) (S : ExpLog L) (X : L),
      (∀ c : C, (algebraMap C L c)′ = 0) ∧ (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) ∧
      X′ = 1 ∧
      IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ ∧
      e.Defined S X := by
  sorry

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
  sorry

end Risch.Route
