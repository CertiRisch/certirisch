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

/-- **K2 (the G0 bridge).** With both of ADR 0009's checks on the routed input and a regular
stored tower, E2E's hypotheses give a realization of the routed problem in `L` itself whose
source integrand is `e`'s value. -/
theorem g0_bridge {e : Expr} {p : XYProblem} (hp : toXY e = some p) (hk : p.kind = .g0)
    (s : G0Stored) {c : ParamCert} (hc : checkParam (p.toG0 s) c = true)
    (hs : checkSrc (p.toG0 s) c = true) (hreg : IsRegularTower s.T)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) :
    ∃ R : OrigRealization (p.toG0 s) C L, R.srcVal (p.toG0 s).src.f = e.eval S X := by
  sorry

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

/-- **K4a (v2, H-1: Hyp's integral answer names its antiderivative).** A new statement about
ADR 0011's run, which is unchanged: for an `integral` answer with `c.lin = .sol b`, in **every**
realization the source integrand is `A + ((h + b)·y)′` (H8's proof derives it: `hBy`). -/
theorem rischHyp_integral_deriv (prod : HypInput → Option HypCert) (inp : HypInput)
    {c : HypCert} {h} {hb} (hr : rischHyp prod inp = .integral c h hb) {b : Lvl 0}
    (hcb : c.lin = .sol b) (R : HypRealization inp C L) :
    R.srcVal = R.ev inp.A + ((R.ev c.h + R.ev b) * R.y)′ := by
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

/-- **K6 (body equations; rule 9c).** A routed answer comes from a routable report of
`integrateExpr e`, on the problem `toXY` computed from `e`, with the producer's stored part and
certificate passed unchanged to the signed-off run, and (v2, L-1) never `invalidTower`. (One
statement per route.) -/
theorem routeExpr_g0 (pr : Producers) (e : Expr) (p : XYProblem) (hp : toXY e = some p)
    (hk : p.kind = .g0) (s : G0Stored) (r : G0Result (p.toG0 s))
    (h : routeExpr pr e = .g0 p hp hk s r) :
    routable (integrateExpr e) = true ∧
      (∃ c, pr.g0 p = some (s, c) ∧ r = rischG0With (fun _ => some c) (p.toG0 s)) ∧
      g0Invalid r = false := by
  sorry

theorem routeExpr_sub (pr : Producers) (e : Expr) (p : XYProblem) (k : SubKind)
    (hp : toXY e = some p) (hk : p.kind = .sub k) (s : G0Stored) (r : SubResult (p.toSub k s))
    (h : routeExpr pr e = .sub p k hp hk s r) :
    routable (integrateExpr e) = true ∧
      (∃ c, pr.sub p = some (s, c) ∧ r = rischSubWith (fun _ => some c) (p.toSub k s)) ∧
      subInvalid r = false := by
  sorry

theorem routeExpr_hyp (pr : Producers) (e : Expr) (p : XYProblem) (hp : toXY e = some p)
    (hk : p.kind = .g0) (hn : p.n = 2) (s : HypStored) (r : HypResult (p.toHyp s))
    (h : routeExpr pr e = .hyp p hp hk hn s r) :
    routable (integrateExpr e) = true ∧
      ∃ c, pr.hyp p = some (s, c) ∧ r = rischHyp (fun _ => some c) (p.toHyp s) := by
  sorry

/-- **K6b.** Otherwise the answer is ADR 0008's, unchanged. -/
theorem routeExpr_direct (pr : Producers) (e : Expr) (r : ExprResult e)
    (h : routeExpr pr e = .direct r) : r = integrateExpr e := by
  sorry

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
