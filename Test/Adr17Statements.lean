import Risch

/-!
# ADR 0017's signed-off statements, machine-checked against the repository

The statements of ADR 0017 (signed off 2026-11-10, draft v2, Appendix A) proved so far: N4 (`routeExpr2_base`), N6 (`routeExpr2_hypB`), N2 (`g0k_bridge`), N6 (`routeExpr2_g0k`), N7 (`routed_model_g0k`), N2′ (`hypK_bridge`), N6 (`routeExpr2_hypK`).
Each copy is the signed-off text, with the draft's section variables (`{L : Type u} [Field L]
[Differential L]`, then `{C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]`),
proved by the repository lemma of the same name, plus `type_of% copy = type_of% repo := rfl` and
`#same_binders copy repo` (as ADRs 0008/0014's checks). If a repository statement drifts from its
signed-off text, this file stops compiling. The file grows with each stage (lead, 2026-11-10).
Negative control: `scripts/test_adr17_statements.py`. Docstrings are not compared.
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

open Risch Risch.Run Risch.Build Risch.G0 Risch.G0K Risch.Hyp Risch.HypK Risch.Sqrt Risch.Route
open scoped Differential

namespace Risch.Test.Adr17Statements

section Statements

variable {L : Type u} [Field L] [Differential L]
variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]

-- routeExpr2_base: text of ADR 0017 Appendix A (signed off 2026-11-10)
theorem routeExpr2_base (pr : Producers) (pr2 : Producers2) (e : Expr)
    (h : ∀ r : ExprResult e, routeExpr pr e ≠ .direct r) :
    routeExpr2 pr pr2 e = .base (routeExpr pr e) := by
  exact _root_.Risch.Route.routeExpr2_base (pr := pr) (pr2 := pr2) (e := e) (h := h)

example : type_of% @routeExpr2_base = type_of% @_root_.Risch.Route.routeExpr2_base := rfl
#same_binders routeExpr2_base _root_.Risch.Route.routeExpr2_base

-- routeExpr2_hypB: text of ADR 0017 Appendix A (signed off 2026-11-10)
theorem routeExpr2_hypB (pr : Producers) (pr2 : Producers2) (e : Expr) (p : XYProblem)
    (hp : toXY e = some p) (hk : p.kind = .g0) (hn : p.n = 2) (s : HypStored)
    (r : HypBResult (p.toHyp s)) (h : routeExpr2 pr pr2 e = .hypB p hp hk hn s r) :
    (∃ r₀, routeExpr pr e = .direct r₀ ∧ routable r₀ = true) ∧
      (∃ ca cl, pr2.hypB p = some (s, ca, cl) ∧
        r = rischHypB (fun _ => ca) (fun _ => some cl) (p.toHyp s)) ∧
      ∀ w wl, r ≠ .refused w wl := by
  exact _root_.Risch.Route.routeExpr2_hypB (pr := pr) (pr2 := pr2) (e := e) (p := p) (hp := hp) (hk := hk) (hn := hn) (s := s) (r := r) (h := h)

example : type_of% @routeExpr2_hypB = type_of% @_root_.Risch.Route.routeExpr2_hypB := rfl
#same_binders routeExpr2_hypB _root_.Risch.Route.routeExpr2_hypB

-- g0k_bridge: text of ADR 0017 Appendix A (signed off 2026-11-10)
theorem g0k_bridge {e : Expr} {p : XYProblem} (hp : toXY e = some p) (hk : p.kind = .g0)
    (o : G0KOffer) (hc : checkParamK (p.toG0K o.s) o.w = true)
    (hsrc : checkSrcK (p.toG0K o.s) o.w = true)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) :
    ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : OrigRealizationK (p.toG0K o.s) C K,
        ((R.srcVal (p.toG0K o.s).src.f : K) : L) = e.eval S X := by
  exact _root_.Risch.Route.g0k_bridge (e := e) (p := p) (hp := hp) (hk := hk) (o := o) (hc := hc) (hsrc := hsrc) (hconst := hconst) (hC := hC) (S := S) (X := X) (hX := hX) (hgen := hgen) (hdef := hdef)

example : type_of% @g0k_bridge.{u} = type_of% @_root_.Risch.Route.g0k_bridge.{u} := rfl
#same_binders g0k_bridge _root_.Risch.Route.g0k_bridge

-- routeExpr2_g0k: text of ADR 0017 Appendix A (signed off 2026-11-10)
theorem routeExpr2_g0k (pr : Producers) (pr2 : Producers2) (e : Expr) (p : XYProblem)
    (hp : toXY e = some p) (hk : p.kind = .g0) (o : G0KOffer) (r : G0KResult (p.toG0K o.s))
    (h : routeExpr2 pr pr2 e = .g0k p hp hk o r) :
    (∃ r₀, routeExpr pr e = .direct r₀ ∧ routable r₀ = true) ∧ pr2.g0k p = some o ∧
      r = rischG0K (fun _ => some o.w) (p.toG0K o.s) ∧ ∀ why, r ≠ .refused why := by
  exact _root_.Risch.Route.routeExpr2_g0k (pr := pr) (pr2 := pr2) (e := e) (p := p) (hp := hp) (hk := hk) (o := o) (r := r) (h := h)

example : type_of% @routeExpr2_g0k = type_of% @_root_.Risch.Route.routeExpr2_g0k := rfl
#same_binders routeExpr2_g0k _root_.Risch.Route.routeExpr2_g0k

-- routed_model_g0k: text of ADR 0017 Appendix A (signed off 2026-11-10)
theorem routed_model_g0k {e : Expr} {p : XYProblem} (hp : toXY e = some p) (hk : p.kind = .g0)
    (o : G0KOffer) (hc : checkParamK (p.toG0K o.s) o.w = true)
    (hs : checkSrcK (p.toG0K o.s) o.w = true) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra (AlgebraicClosure ℚ) L)
      (S : ExpLog L) (X : L), X′ = 1 ∧
      (∀ c : AlgebraicClosure ℚ, (algebraMap (AlgebraicClosure ℚ) L c)′ = 0) ∧
      (∀ y : L, y′ = 0 → y ∈ (algebraMap (AlgebraicClosure ℚ) L).range) ∧
      IntermediateField.adjoin (AlgebraicClosure ℚ)
        (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ ∧ e.Defined S X := by
  exact _root_.Risch.Route.routed_model_g0k (e := e) (p := p) (hp := hp) (hk := hk) (o := o) (hc := hc) (hs := hs)

example : type_of% @routed_model_g0k = type_of% @_root_.Risch.Route.routed_model_g0k := rfl
#same_binders routed_model_g0k _root_.Risch.Route.routed_model_g0k

-- hypK_bridge: text of ADR 0017 Appendix A (signed off 2026-11-10)
theorem hypK_bridge {e : Expr} {p : XYProblem} (hp : toXY e = some p) (hk : p.kind = .g0)
    (hn : p.n = 2) (s : HypStored) (o : HypKOffer) (hsrc : checkSrcH (p.toHyp s) = true)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) :
    ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : HypRealizationK (QF o.d) (p.toHyp s) C K, ((R.srcVal : K) : L) = e.eval S X := by
  exact _root_.Risch.Route.hypK_bridge (e := e) (p := p) (hp := hp) (hk := hk) (hn := hn) (s := s) (o := o) (hsrc := hsrc) (hconst := hconst) (hC := hC) (S := S) (X := X) (hX := hX) (hgen := hgen) (hdef := hdef)

example : type_of% @hypK_bridge.{u} = type_of% @_root_.Risch.Route.hypK_bridge.{u} := rfl
#same_binders hypK_bridge _root_.Risch.Route.hypK_bridge

-- routeExpr2_hypK: text of ADR 0017 Appendix A (signed off 2026-11-10)
theorem routeExpr2_hypK (pr : Producers) (pr2 : Producers2) (e : Expr) (p : XYProblem)
    (hp : toXY e = some p) (hk : p.kind = .g0) (hn : p.n = 2) (s : HypStored) (o : HypKOffer)
    (r : HypKResult (QF o.d) (p.toHyp s)) (h : routeExpr2 pr pr2 e = .hypK p hp hk hn s o r) :
    (∃ r₀, routeExpr pr e = .direct r₀ ∧ routable r₀ = true) ∧ pr2.hypK p = some (s, o) ∧
      r = rischHypK (fun _ => none) (fun _ => none) (fun _ => some o.c) (p.toHyp s) ∧
      ∀ w wl wk, r ≠ .refused w wl wk := by
  exact _root_.Risch.Route.routeExpr2_hypK (pr := pr) (pr2 := pr2) (e := e) (p := p) (hp := hp) (hk := hk) (hn := hn) (s := s) (o := o) (r := r) (h := h)

example : type_of% @routeExpr2_hypK = type_of% @_root_.Risch.Route.routeExpr2_hypK := rfl
#same_binders routeExpr2_hypK _root_.Risch.Route.routeExpr2_hypK

end Statements

end Risch.Test.Adr17Statements
