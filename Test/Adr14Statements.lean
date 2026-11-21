import Risch.G0.NeUnknown
import Risch.Route.Run4

/-!
# ADR 0014's signed-off statements, machine-checked against the repository

The statements of ADR 0014 (signed off 2026-11-10, Appendix A): K1 (`toXY_sound`), K2
(`g0_bridge`), K3 (`sub_bridge`), K4a (`rischHyp_integral_deriv`), K4 (`hyp_bridge`, without
its unused hypothesis `hc`: signed off 2026-11-10), K5 (`routeExpr_sound`), K5′
(`routeExpr_integral`), K6 (`routeExpr_g0`, `routeExpr_sub`, `routeExpr_hyp`,
`routeExpr_direct`), K7 (`routed_model_g0`), K7-sub (`routed_model_sub`) and K8
(`routed_no_flip`). Each copy is the signed-off text, with the draft's section variables
(`{L : Type u} [Field L] [Differential L]`, then `{C : Type u} [Field C] [IsAlgClosed C]
[CharZero C] [Algebra C L]`), proved by the repository lemma of the same name, plus
`type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as ADRs 0006/0007's checks).
If a repository statement drifts from its signed-off text, this file stops compiling. Negative
control: `scripts/test_adr14_statements.py`. Docstrings are not compared.
-/

universe u

open Lean Elab Command in
/-- Fail unless two constants have the same leading binders: count, kinds, and names (instance
binders' names excepted). -/
elab "#same_binders " a:ident b:ident : command => do
  let sig (id : Ident) : CommandElabM (List String) := do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let ci ← getConstInfo n
    let rec go (e : Expr) (acc : List String) : List String :=
      match e with
      | .forallE nm _ body bi =>
        let k := match bi with
          | .default => s!"({nm})" | .implicit => "{" ++ toString nm ++ "}"
          | .strictImplicit => s!"⦃{nm}⦄" | .instImplicit => "[inst]"
        go body (acc ++ [k])
      | _ => acc
    return go ci.type []
  let sa ← sig a
  let sb ← sig b
  unless sa == sb do
    throwError "binders differ:\n  {a}: {sa}\n  {b}: {sb}"

open Risch Risch.Build Risch.G0 Risch.G0.Sub Risch.Hyp Risch.Route
open scoped Differential

namespace Risch.Test.Adr14Statements

section Statements

variable {L : Type u} [Field L] [Differential L]

-- toXY_sound: text of ADR 0014 Appendix A (signed off 2026-11-10)
theorem toXY_sound [CharZero L] (e : Expr) (p : XYProblem) (hp : toXY e = some p)
    (S : ExpLog L) (X : L) (hdef : e.Defined S X) :
    ∃ (y : L) (θ : ℕ → L),
      (∀ ev : Lvl 0 →+* L, ev (Lvl.x 0) = p.kind.uVal X θ → y ^ p.n = ev p.a) ∧ y ≠ 0 ∧
      (∀ (i : ℕ) (st : SrcStep), p.src.steps[i]? = some st →
        match st.kind with
        | .log => st.arg.eval X y θ ≠ 0 ∧ (θ i)′ = Differential.logDeriv (st.arg.eval X y θ)
        | .exp => θ i ≠ 0 ∧ (θ i)′ = (st.arg.eval X y θ)′ * θ i) ∧
      (∀ i, p.src.steps.length ≤ i → θ i = 0) ∧
      p.src.f.eval X y θ = e.eval S X ∧
      (∀ s ∈ e.subterms, s.eval S X ∈
        Subfield.closure (insert X (insert y (θ '' Set.Iio p.src.steps.length)))) ∧
      (insert y (θ '' Set.Iio p.src.steps.length) ⊆
        Subfield.closure (insert X {z | ∃ s ∈ e.subterms, z = s.eval S X})) := by
  apply _root_.Risch.Route.toXY_sound <;> assumption

example : type_of% @toXY_sound.{u} = type_of% @_root_.Risch.Route.toXY_sound.{u} := rfl
#same_binders toXY_sound _root_.Risch.Route.toXY_sound

variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]

-- g0_bridge: text of ADR 0014 Appendix A (signed off 2026-11-10)
theorem g0_bridge {e : Expr} {p : XYProblem} (hp : toXY e = some p) (hk : p.kind = .g0)
    (s : G0Stored) {c : ParamCert} (hc : checkParam (p.toG0 s) c = true)
    (hs : checkSrc (p.toG0 s) c = true) (hreg : IsRegularTower s.T)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) :
    ∃ R : OrigRealization (p.toG0 s) C L, R.srcVal (p.toG0 s).src.f = e.eval S X := by
  apply _root_.Risch.Route.g0_bridge <;> assumption

example : type_of% @g0_bridge.{u} = type_of% @_root_.Risch.Route.g0_bridge.{u} := rfl
#same_binders g0_bridge _root_.Risch.Route.g0_bridge

-- sub_bridge: text of ADR 0014 Appendix A (signed off 2026-11-10)
theorem sub_bridge {e : Expr} {p : XYProblem} {k : SubKind} (hp : toXY e = some p)
    (hk : p.kind = .sub k) (s : G0Stored) {c : ParamCert}
    (hc : checkParamS (p.toSub k s) c = true) (hs : checkSrcS (p.toSub k s) c = true)
    (hreg : IsRegularTower s.T)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) :
    ∃ R : SubRealization (p.toSub k s) C L, R.srcVal (p.toSub k s).src.f = e.eval S X := by
  apply _root_.Risch.Route.sub_bridge <;> assumption

example : type_of% @sub_bridge.{u} = type_of% @_root_.Risch.Route.sub_bridge.{u} := rfl
#same_binders sub_bridge _root_.Risch.Route.sub_bridge

-- rischHyp_integral_deriv: text of ADR 0014 Appendix A (signed off 2026-11-10)
theorem rischHyp_integral_deriv (prod : HypInput → Option HypCert) (inp : HypInput)
    {c : HypCert} {h} {hb} (hr : rischHyp prod inp = .integral c h hb) {b : Lvl 0}
    (hcb : c.lin = .sol b) (R : HypRealization inp C L) :
    R.srcVal = R.ev inp.A + ((R.ev c.h + R.ev b) * R.y)′ := by
  apply _root_.Risch.Route.rischHyp_integral_deriv <;> assumption

example : type_of% @rischHyp_integral_deriv.{u} = type_of% @_root_.Risch.Route.rischHyp_integral_deriv.{u} := rfl
#same_binders rischHyp_integral_deriv _root_.Risch.Route.rischHyp_integral_deriv

-- hyp_bridge: text of ADR 0014 Appendix A (signed off 2026-11-10) , without `hc` (signed off 2026-11-10)
theorem hyp_bridge {e : Expr} {p : XYProblem} (hp : toXY e = some p) (hk : p.kind = .g0)
    (hn : p.n = 2) (s : HypStored) (hsrc : checkSrcH (p.toHyp s) = true)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) :
    ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : HypRealization (p.toHyp s) C K, ((R.srcVal : K) : L) = e.eval S X ∧
        (HasElementaryIntegralAnyConstants L (e.eval S X) →
          HasElementaryIntegralAnyConstants K R.srcVal) := by
  apply _root_.Risch.Route.hyp_bridge <;> assumption

example : type_of% @hyp_bridge.{u} = type_of% @_root_.Risch.Route.hyp_bridge.{u} := rfl
#same_binders hyp_bridge _root_.Risch.Route.hyp_bridge

-- routeExpr_sound: text of ADR 0014 Appendix A (signed off 2026-11-10)
theorem routeExpr_sound (pr : Producers) (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) : (routeExpr pr e).Holds C S X := by
  apply _root_.Risch.Route.routeExpr_sound <;> assumption

example : type_of% @routeExpr_sound.{u} = type_of% @_root_.Risch.Route.routeExpr_sound.{u} := rfl
#same_binders routeExpr_sound _root_.Risch.Route.routeExpr_sound

-- routeExpr_integral: text of ADR 0014 Appendix A (signed off 2026-11-10)
theorem routeExpr_integral (pr : Producers) (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (h : (routeExpr pr e).verdict = some true) :
    HasElementaryIntegral L (e.eval S X) := by
  exact _root_.Risch.Route.routeExpr_integral (C := C) pr e hconst hC S X hX hgen hdef h

example : type_of% @routeExpr_integral.{u} = type_of% @_root_.Risch.Route.routeExpr_integral.{u} := rfl
#same_binders routeExpr_integral _root_.Risch.Route.routeExpr_integral

end Statements

-- routeExpr_g0: text of ADR 0014 Appendix A (signed off 2026-11-10)
theorem routeExpr_g0 (pr : Producers) (e : Expr) (p : XYProblem) (hp : toXY e = some p)
    (hk : p.kind = .g0) (s : G0Stored) (r : G0Result (p.toG0 s))
    (h : routeExpr pr e = .g0 p hp hk s r) :
    routable (integrateExpr e) = true ∧
      (∃ c, pr.g0 p = some (s, c) ∧ r = rischG0With (fun _ => some c) (p.toG0 s)) ∧
      g0Invalid r = false := by
  apply _root_.Risch.Route.routeExpr_g0 <;> assumption

example : type_of% @routeExpr_g0 = type_of% @_root_.Risch.Route.routeExpr_g0 := rfl
#same_binders routeExpr_g0 _root_.Risch.Route.routeExpr_g0

-- routeExpr_sub: text of ADR 0014 Appendix A (signed off 2026-11-10)
theorem routeExpr_sub (pr : Producers) (e : Expr) (p : XYProblem) (k : SubKind)
    (hp : toXY e = some p) (hk : p.kind = .sub k) (s : G0Stored) (r : SubResult (p.toSub k s))
    (h : routeExpr pr e = .sub p k hp hk s r) :
    routable (integrateExpr e) = true ∧
      (∃ c, pr.sub p = some (s, c) ∧ r = rischSubWith (fun _ => some c) (p.toSub k s)) ∧
      subInvalid r = false := by
  apply _root_.Risch.Route.routeExpr_sub <;> assumption

example : type_of% @routeExpr_sub = type_of% @_root_.Risch.Route.routeExpr_sub := rfl
#same_binders routeExpr_sub _root_.Risch.Route.routeExpr_sub

-- routeExpr_hyp: text of ADR 0014 Appendix A (signed off 2026-11-10)
theorem routeExpr_hyp (pr : Producers) (e : Expr) (p : XYProblem) (hp : toXY e = some p)
    (hk : p.kind = .g0) (hn : p.n = 2) (s : HypStored) (r : HypResult (p.toHyp s))
    (h : routeExpr pr e = .hyp p hp hk hn s r) :
    routable (integrateExpr e) = true ∧
      ∃ c, pr.hyp p = some (s, c) ∧ r = rischHyp (fun _ => some c) (p.toHyp s) := by
  apply _root_.Risch.Route.routeExpr_hyp <;> assumption

example : type_of% @routeExpr_hyp = type_of% @_root_.Risch.Route.routeExpr_hyp := rfl
#same_binders routeExpr_hyp _root_.Risch.Route.routeExpr_hyp

-- routeExpr_direct: text of ADR 0014 Appendix A (signed off 2026-11-10)
theorem routeExpr_direct (pr : Producers) (e : Expr) (r : ExprResult e)
    (h : routeExpr pr e = .direct r) : r = integrateExpr e := by
  apply _root_.Risch.Route.routeExpr_direct <;> assumption

example : type_of% @routeExpr_direct = type_of% @_root_.Risch.Route.routeExpr_direct := rfl
#same_binders routeExpr_direct _root_.Risch.Route.routeExpr_direct

-- routed_model_g0: text of ADR 0014 Appendix A (signed off 2026-11-10)
theorem routed_model_g0 {e : Expr} {p : XYProblem} (hp : toXY e = some p) (hk : p.kind = .g0)
    (s : G0Stored) {c : ParamCert} (hc : checkParam (p.toG0 s) c = true)
    (hs : checkSrc (p.toG0 s) c = true) (hreg : IsRegularTower s.T) :
    ∃ (L C : Type) (_ : Field L) (_ : Differential L) (_ : Field C) (_ : IsAlgClosed C)
      (_ : CharZero C) (_ : Algebra C L) (S : ExpLog L) (X : L),
      (∀ c : C, (algebraMap C L c)′ = 0) ∧ (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) ∧
      X′ = 1 ∧
      IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ ∧
      e.Defined S X := by
  apply _root_.Risch.Route.routed_model_g0 <;> assumption

example : type_of% @routed_model_g0 = type_of% @_root_.Risch.Route.routed_model_g0 := rfl
#same_binders routed_model_g0 _root_.Risch.Route.routed_model_g0

-- routed_model_sub: text of ADR 0014 Appendix A (signed off 2026-11-10)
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
  apply _root_.Risch.Route.routed_model_sub <;> assumption

example : type_of% @routed_model_sub = type_of% @_root_.Risch.Route.routed_model_sub := rfl
#same_binders routed_model_sub _root_.Risch.Route.routed_model_sub

-- routed_no_flip: text of ADR 0014 Appendix A (signed off 2026-11-10)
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
  apply _root_.Risch.Route.routed_no_flip <;> assumption

example : type_of% @routed_no_flip = type_of% @_root_.Risch.Route.routed_no_flip := rfl
#same_binders routed_no_flip _root_.Risch.Route.routed_no_flip

end Risch.Test.Adr14Statements
