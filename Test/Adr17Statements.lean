import Risch.Route.Run4

/-!
# ADR 0017's signed-off statements, machine-checked against the repository

The statements of ADR 0017 (signed off 2026-11-10, draft v2, Appendix A) proved so far: N1 (`toXYk_sound`), N2 (`g0k_bridge`), N2′ (`hypK_bridge`), N3 (`sq_bridge`), N4 (`routeExpr2_base`), N5 (`routeExpr2_sound`), N5′ (`routeExpr2_integral`), N6 (`routeExpr2_g0k`), N6 (`routeExpr2_hypB`), N6 (`routeExpr2_hypK`), N6 (`routeExpr2_sq`), N7 (`routed_model_g0k`), N7 (`routed_model_sq`), N8 (`routed2_no_flip`).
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

-- toXYk_sound: text of ADR 0017 Appendix A (signed off 2026-11-10)
theorem toXYk_sound [CharZero L] (e : Expr) (p : XYkProblem) (hp : toXYk e = some p)
    (S : ExpLog L) (X : L) (hdef : e.Defined S X) :
    ∃ (y ℓ : ℕ → L),
      (∀ i < p.P.length, ∀ ev : Lvl 0 →+* L, ev (Lvl.x 0) = X → y i ^ 2 = ev (p.P.getD i 1)) ∧
      (∀ i < p.P.length, y i ≠ 0) ∧
      (∀ i < p.P.length, ∀ ev : Lvl 0 →+* L, ev (Lvl.x 0) = X →
        ev (p.P.getD i 1) ≠ 0 ∧ (ℓ i)′ = Differential.logDeriv (ev (p.P.getD i 1))) ∧
      p.src.eval X y = e.eval S X ∧
      (∀ s ∈ e.subterms, s.eval S X ∈
        Subfield.closure (insert X (y '' Set.Iio p.P.length ∪ ℓ '' Set.Iio p.P.length))) ∧
      (y '' Set.Iio p.P.length ∪ ℓ '' Set.Iio p.P.length ⊆
        Subfield.closure (insert X {z | ∃ s ∈ e.subterms, z = s.eval S X})) := by
  exact _root_.Risch.Route.toXYk_sound (e := e) (p := p) (hp := hp) (S := S) (X := X) (hdef := hdef)

example : type_of% @toXYk_sound.{u} = type_of% @_root_.Risch.Route.toXYk_sound.{u} := rfl
#same_binders toXYk_sound _root_.Risch.Route.toXYk_sound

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

-- sq_bridge: text of ADR 0017 Appendix A (signed off 2026-11-10) , without `hsrc` (signed off 2026-11-10, T3)
theorem sq_bridge {e : Expr} {p : XYkProblem} (hp : toXYk e = some p) (s : SqStored)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) :
    ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : SqRealization (p.toSq s) C K, ((R.srcVal : K) : L) = e.eval S X ∧
        (HasElementaryIntegralAnyConstants L (e.eval S X) →
          HasElementaryIntegralAnyConstants K R.srcVal) := by
  exact _root_.Risch.Route.sq_bridge (e := e) (p := p) (hp := hp) (s := s) (hconst := hconst) (hC := hC) (S := S) (X := X) (hX := hX) (hgen := hgen) (hdef := hdef)

example : type_of% @sq_bridge.{u} = type_of% @_root_.Risch.Route.sq_bridge.{u} := rfl
#same_binders sq_bridge _root_.Risch.Route.sq_bridge

-- routeExpr2_base: text of ADR 0017 Appendix A (signed off 2026-11-10)
theorem routeExpr2_base (pr : Producers) (pr2 : Producers2) (e : Expr)
    (h : ∀ r : ExprResult e, routeExpr pr e ≠ .direct r) :
    routeExpr2 pr pr2 e = .base (routeExpr pr e) := by
  exact _root_.Risch.Route.routeExpr2_base (pr := pr) (pr2 := pr2) (e := e) (h := h)

example : type_of% @routeExpr2_base = type_of% @_root_.Risch.Route.routeExpr2_base := rfl
#same_binders routeExpr2_base _root_.Risch.Route.routeExpr2_base

-- routeExpr2_sound: text of ADR 0017 Appendix A (signed off 2026-11-10)
theorem routeExpr2_sound (pr : Producers) (pr2 : Producers2) (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) : (routeExpr2 pr pr2 e).Holds C S X := by
  exact _root_.Risch.Route.routeExpr2_sound (pr := pr) (pr2 := pr2) (e := e) (hconst := hconst) (hC := hC) (S := S) (X := X) (hX := hX) (hgen := hgen) (hdef := hdef)

example : type_of% @routeExpr2_sound.{u} = type_of% @_root_.Risch.Route.routeExpr2_sound.{u} := rfl
#same_binders routeExpr2_sound _root_.Risch.Route.routeExpr2_sound

-- routeExpr2_integral: text of ADR 0017 Appendix A (signed off 2026-11-10)
theorem routeExpr2_integral (pr : Producers) (pr2 : Producers2) (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (h : (routeExpr2 pr pr2 e).verdict = some true) :
    HasElementaryIntegralAnyConstants L (e.eval S X) := by
  exact _root_.Risch.Route.routeExpr2_integral (pr := pr) (pr2 := pr2) (e := e) (hconst := hconst) (hC := hC) (S := S) (X := X) (hX := hX) (hgen := hgen) (hdef := hdef) (h := h)

example : type_of% @routeExpr2_integral.{u} = type_of% @_root_.Risch.Route.routeExpr2_integral.{u} := rfl
#same_binders routeExpr2_integral _root_.Risch.Route.routeExpr2_integral

-- routeExpr2_g0k: text of ADR 0017 Appendix A (signed off 2026-11-10)
theorem routeExpr2_g0k (pr : Producers) (pr2 : Producers2) (e : Expr) (p : XYProblem)
    (hp : toXY e = some p) (hk : p.kind = .g0) (o : G0KOffer) (r : G0KResult (p.toG0K o.s))
    (h : routeExpr2 pr pr2 e = .g0k p hp hk o r) :
    (∃ r₀, routeExpr pr e = .direct r₀ ∧ routable r₀ = true) ∧ pr2.g0k p = some o ∧
      r = rischG0K (fun _ => some o.w) (p.toG0K o.s) ∧ ∀ why, r ≠ .refused why := by
  exact _root_.Risch.Route.routeExpr2_g0k (pr := pr) (pr2 := pr2) (e := e) (p := p) (hp := hp) (hk := hk) (o := o) (r := r) (h := h)

example : type_of% @routeExpr2_g0k = type_of% @_root_.Risch.Route.routeExpr2_g0k := rfl
#same_binders routeExpr2_g0k _root_.Risch.Route.routeExpr2_g0k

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

-- routeExpr2_sq: text of ADR 0017 Appendix A (signed off 2026-11-10)
theorem routeExpr2_sq (pr : Producers) (pr2 : Producers2) (e : Expr) (p : XYkProblem)
    (hp : toXYk e = some p) (s : SqStored) (r : SqResult (p.toSq s))
    (h : routeExpr2 pr pr2 e = .sq p hp s r) :
    (∃ r₀, routeExpr pr e = .direct r₀ ∧ routable r₀ = true) ∧ toXY e = none ∧
      (∃ c, pr2.sq p = some (s, c) ∧ r = rischSq (fun _ => some c) (p.toSq s)) ∧
      ∀ why, r ≠ .refused why := by
  exact _root_.Risch.Route.routeExpr2_sq (pr := pr) (pr2 := pr2) (e := e) (p := p) (hp := hp) (s := s) (r := r) (h := h)

example : type_of% @routeExpr2_sq = type_of% @_root_.Risch.Route.routeExpr2_sq := rfl
#same_binders routeExpr2_sq _root_.Risch.Route.routeExpr2_sq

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

-- routed_model_sq: text of ADR 0017 Appendix A (signed off 2026-11-10)
theorem routed_model_sq {e : Expr} {p : XYkProblem} (hp : toXYk e = some p) (s : SqStored)
    {c : SqCert} (hi : checkIndep p.P c.indep = true) (hs : checkSrcQ (p.toSq s) = true) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra (AlgebraicClosure ℚ) L)
      (S : ExpLog L) (X : L), X′ = 1 ∧
      (∀ c : AlgebraicClosure ℚ, (algebraMap (AlgebraicClosure ℚ) L c)′ = 0) ∧
      (∀ y : L, y′ = 0 → y ∈ (algebraMap (AlgebraicClosure ℚ) L).range) ∧
      IntermediateField.adjoin (AlgebraicClosure ℚ)
        (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ ∧ e.Defined S X := by
  exact _root_.Risch.Route.routed_model_sq (e := e) (p := p) (hp := hp) (s := s) (c := c) (hi := hi) (hs := hs)

example : type_of% @routed_model_sq = type_of% @_root_.Risch.Route.routed_model_sq := rfl
#same_binders routed_model_sq _root_.Risch.Route.routed_model_sq

-- routed2_no_flip: text of ADR 0017 Appendix A (signed off 2026-11-10)
theorem routed2_no_flip {e : Expr}
    (hmod : ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra (AlgebraicClosure ℚ) L)
      (S : ExpLog L) (X : L), X′ = 1 ∧
      (∀ c : AlgebraicClosure ℚ, (algebraMap (AlgebraicClosure ℚ) L c)′ = 0) ∧
      (∀ y : L, y′ = 0 → y ∈ (algebraMap (AlgebraicClosure ℚ) L).range) ∧
      IntermediateField.adjoin (AlgebraicClosure ℚ)
        (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ ∧ e.Defined S X)
    (pr pr' : Producers) (pr2 pr2' : Producers2) :
    ¬ ((routeExpr2 pr pr2 e).verdict = some true ∧ (routeExpr2 pr' pr2' e).verdict = some false) := by
  exact _root_.Risch.Route.routed2_no_flip (e := e) (hmod := hmod) (pr := pr) (pr' := pr') (pr2 := pr2) (pr2' := pr2')

example : type_of% @routed2_no_flip = type_of% @_root_.Risch.Route.routed2_no_flip := rfl
#same_binders routed2_no_flip _root_.Risch.Route.routed2_no_flip

end Statements

end Risch.Test.Adr17Statements
