import Risch.Route.Run4
import Risch.Trig.Run3

/-!
# ADR 0024's signed-off statements, machine-checked against the repository

The 31 statements of ADR 0024 (signed off 2026-11-14 as draft v2, Appendix A; W1–W10), each
restated verbatim (docstring and statement) and proved by the repository lemma of the same name,
plus `type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as ADRs 0020, 0022
and 0023). If a repository statement drifts from its signed-off text, this file stops
compiling. Negative control: `scripts/test_adr24_statements.py`. Docstrings are not compared.
Generated once from Appendix A by `~/scratch/adr24/stmt/gen.py`; edit by hand only with a
signed-off amendment.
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


namespace Risch.Route.Adr24Statements

open Risch Risch.Run Risch.Build Risch.G0 Risch.G0K Risch.Hyp Risch.HypK Risch.Sqrt
open CompPoly CPolynomial
open scoped Differential
section Meaning
variable {L : Type u} [Field L] [Differential L]
end Meaning
/-- **W1 (the run's check).** A normalized radicand satisfies the identity the transfer needs:
`a ≠ 0`, `g ≠ 0`, `g²·P = a`, `P` a polynomial, `g ≠ 1`. (No property of Yun's algorithm is
used: the identity is checked by multiplication in `radNormWith`; `g ≠ 0` follows from
`a ≠ 0`.) -/
theorem radNorm_spec {a : Lvl 0} {r : RadNorm} (h : radNorm a = some r) :
    a ≠ 0 ∧ r.g ≠ 0 ∧ r.g ^ 2 * r.P = a ∧ isPoly r.P = true ∧ r.g ≠ 1 :=
  _root_.Risch.Route.radNorm_spec (a := a) (r := r) (h := h)

example : type_of% @radNorm_spec = type_of% @_root_.Risch.Route.radNorm_spec := rfl
#same_binders radNorm_spec _root_.Risch.Route.radNorm_spec

/-- **W1′ (provenance of the problem).** The normalized problem is computed from `p`: route `g0`,
`n = 2`, `radNorm p.a`'s `P` and the source with `y := Y·g`. -/
theorem normXY_spec {p : XYProblem} {nq : NormProblem} (h : normXY p = some nq) :
    p.kind = .g0 ∧ p.n = 2 ∧ ∃ r, radNorm p.a = some r ∧ nq.g = r.g ∧
      nq.q = ⟨.g0, 2, r.P, srcSubst (lvlXY r.g) p.src⟩ :=
  _root_.Risch.Route.normXY_spec (p := p) (nq := nq) (h := h)

example : type_of% @normXY_spec = type_of% @_root_.Risch.Route.normXY_spec := rfl
#same_binders normXY_spec _root_.Risch.Route.normXY_spec

/-- **W2 (the algebraic transfer).** In the basis `{1, Y}` of `ℚ(x)[Y]/(Y² − P)` the normalized
source is the original's in `{1, y}` with the `y`-coordinate multiplied by `g` (`a + b·y =
a + (b·g)·Y`); in particular one is defined (no inverse of norm `0`) iff the other is. -/
theorem toH_norm {p : XYProblem} {nq : NormProblem} (hq : normXY p = some nq) :
    toH nq.q.a nq.q.src.f = (toH p.a p.src.f).map fun u => ⟨u.a, u.b * nq.g⟩ :=
  _root_.Risch.Route.toH_norm (p := p) (nq := nq) (hq := hq)

example : type_of% @toH_norm = type_of% @_root_.Risch.Route.toH_norm := rfl
#same_binders toH_norm _root_.Risch.Route.toH_norm

/-- **W2′.** Hyp's source check on the normalized input is the source check on the original
problem (rational radicand) with the stored `B` divided by `g`. -/
theorem checkSrcH_norm {p : XYProblem} {nq : NormProblem} (hq : normXY p = some nq)
    (s : HypStored) : checkSrcH (nq.q.toHyp s) = checkSrcH (p.toHyp ⟨s.A, s.B / nq.g⟩) :=
  _root_.Risch.Route.checkSrcH_norm (p := p) (nq := nq) (hq := hq) (s := s)

example : type_of% @checkSrcH_norm = type_of% @_root_.Risch.Route.checkSrcH_norm := rfl
#same_binders checkSrcH_norm _root_.Risch.Route.checkSrcH_norm

/-- **W3 (the value transfer).** Evaluating `y := Y·g`'s source at `Y` is evaluating the
original at `Y·ev(g)`, for any ring hom `ev : ℚ(x) →+* M` (`x ↦ ev x`) and generators. -/
theorem eval_ySubst {M : Type u} [Field M] (ev : Lvl 0 →+* M) (g : Lvl 0) (Y : M) (θ : ℕ → M)
    (f : XYExpr) :
    (ySubst (lvlXY g) f).eval (ev (Lvl.x 0)) Y θ = f.eval (ev (Lvl.x 0)) (Y * ev g) θ :=
  _root_.Risch.Route.eval_ySubst (M := M) (ev := ev) (g := g) (Y := Y) (θ := θ) (f := f)

example : type_of% @eval_ySubst.{u} = type_of% @_root_.Risch.Route.eval_ySubst.{u} := rfl
#same_binders eval_ySubst _root_.Risch.Route.eval_ySubst

section Transfer
variable {C M : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field M] [Differential M]
  [Algebra C M]
/-- **W4 (the transfer lemma).** A realization of the original curve `y² = a` (any stored
`A`, `B`) gives one of the normalized curve `Y² = P` (any stored `A'`, `B'`) with the same `ev`,
`Y = y/ev(g)`, the same field (`gen`) and the same source value. -/
theorem hypRealization_norm {p : XYProblem} {nq : NormProblem} (hq : normXY p = some nq)
    (A B A' B' : Lvl 0) (R : HypRealization ⟨p.a, p.src.f, A, B⟩ C M) :
    ∃ R' : HypRealization ⟨nq.q.a, nq.q.src.f, A', B'⟩ C M,
      R'.ev = R.ev ∧ R'.y = R.y / R.ev nq.g ∧ R'.srcVal = R.srcVal :=
  _root_.Risch.Route.hypRealization_norm (p := p) (nq := nq) (hq := hq) (A := A) (B := B) (A' := A') (B' := B') (R := R)

example : type_of% @hypRealization_norm.{u} = type_of% @_root_.Risch.Route.hypRealization_norm.{u} := rfl
#same_binders hypRealization_norm _root_.Risch.Route.hypRealization_norm

/-- **W4′ (the converse).** A realization of `Y² = P` gives one of `y² = a` with `y = Y·ev(g)`,
the same field and the same source value: `ℚ(x, y) = ℚ(x, Y)`. -/
theorem hypRealization_denorm {p : XYProblem} {nq : NormProblem} (hq : normXY p = some nq)
    (A B A' B' : Lvl 0) (R' : HypRealization ⟨nq.q.a, nq.q.src.f, A', B'⟩ C M) :
    ∃ R : HypRealization ⟨p.a, p.src.f, A, B⟩ C M,
      R.ev = R'.ev ∧ R.y = R'.y * R'.ev nq.g ∧ R.srcVal = R'.srcVal :=
  _root_.Risch.Route.hypRealization_denorm (p := p) (nq := nq) (hq := hq) (A := A) (B := B) (A' := A') (B' := B') (R' := R')

example : type_of% @hypRealization_denorm.{u} = type_of% @_root_.Risch.Route.hypRealization_denorm.{u} := rfl
#same_binders hypRealization_denorm _root_.Risch.Route.hypRealization_denorm

/-- **W4″ (over `ℚ(√d)`).** W4 for ADR 0015's realizations (the same `evK`). -/
theorem hypRealizationK_norm {F : Type} [Field F] [DecidableEq F] [CharZero F] {p : XYProblem}
    {nq : NormProblem} (hq : normXY p = some nq) (A B A' B' : Lvl 0)
    (R : HypRealizationK F ⟨p.a, p.src.f, A, B⟩ C M) :
    ∃ R' : HypRealizationK F ⟨nq.q.a, nq.q.src.f, A', B'⟩ C M,
      R'.ev = R.ev ∧ R'.evK = R.evK ∧ R'.y = R.y / R.ev nq.g ∧ R'.srcVal = R.srcVal :=
  _root_.Risch.Route.hypRealizationK_norm (F := F) (p := p) (nq := nq) (hq := hq) (A := A) (B := B) (A' := A') (B' := B') (R := R)

example : type_of% @hypRealizationK_norm.{u} = type_of% @_root_.Risch.Route.hypRealizationK_norm.{u} := rfl
#same_binders hypRealizationK_norm _root_.Risch.Route.hypRealizationK_norm

/-- **W5 (Hyp's answers read on the original curve).** For any realization of `y² = a`, Hyp's
answer on the normalized input holds there: `integral` with the antiderivative's `y`-part
`(h + b)/g · y` (the certificate's `(h + b)·Y`), `notElementary` as stated. -/
theorem rischHyp_norm_orig {p : XYProblem} {nq : NormProblem} (hq : normXY p = some nq)
    (prod : HypInput → Option HypCert) (s s₀ : HypStored) (R : HypRealization (p.toHyp s₀) C M) :
    match rischHyp prod (nq.q.toHyp s) with
    | .integral c .. => p.src.f.hasGen = false ∧
        R.srcVal = R.ev s.A + (((R.ev c.h + R.ev c.lin.solVal) / R.ev nq.g) * R.y)′
    | .notElementary .. => p.src.f.hasGen = false ∧ ¬ HasElementaryIntegralAnyConstants M R.srcVal
    | .refused _ => True :=
  _root_.Risch.Route.rischHyp_norm_orig (p := p) (nq := nq) (hq := hq) (prod := prod) (s := s) (s₀ := s₀) (R := R)

example : type_of% @rischHyp_norm_orig.{u} = type_of% @_root_.Risch.Route.rischHyp_norm_orig.{u} := rfl
#same_binders rischHyp_norm_orig _root_.Risch.Route.rischHyp_norm_orig

/-- **W5′ (HypB's answers on the original curve).** Through W4's realization. -/
theorem rischHypB_norm_orig {p : XYProblem} {nq : NormProblem} (hq : normXY p = some nq)
    (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (s s₀ : HypStored) (R : HypRealization (p.toHyp s₀) C M) :
    ∃ R' : HypRealization (nq.q.toHyp s) C M, R'.ev = R.ev ∧ R'.y = R.y / R.ev nq.g ∧
      R'.srcVal = R.srcVal ∧ (rischHypB prodA prodL (nq.q.toHyp s)).Holds R' :=
  _root_.Risch.Route.rischHypB_norm_orig (p := p) (nq := nq) (hq := hq) (prodA := prodA) (prodL := prodL) (s := s) (s₀ := s₀) (R := R)

example : type_of% @rischHypB_norm_orig.{u} = type_of% @_root_.Risch.Route.rischHypB_norm_orig.{u} := rfl
#same_binders rischHypB_norm_orig _root_.Risch.Route.rischHypB_norm_orig

/-- **W5″ (HypK's answers on the original curve).** Through W4″'s realization. -/
theorem rischHypK_norm_orig {F : Type} [Field F] [DecidableEq F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] {p : XYProblem} {nq : NormProblem} (hq : normXY p = some nq)
    (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (prodK : HypInput → Option (HypLogCertK F)) (s s₀ : HypStored)
    (R : HypRealizationK F (p.toHyp s₀) C M) :
    ∃ R' : HypRealizationK F (nq.q.toHyp s) C M, R'.ev = R.ev ∧ R'.y = R.y / R.ev nq.g ∧
      R'.srcVal = R.srcVal ∧ (rischHypK prodA prodL prodK (nq.q.toHyp s)).Holds R' :=
  _root_.Risch.Route.rischHypK_norm_orig (F := F) (p := p) (nq := nq) (hq := hq) (prodA := prodA) (prodL := prodL) (prodK := prodK) (s := s) (s₀ := s₀) (R := R)

example : type_of% @rischHypK_norm_orig.{u} = type_of% @_root_.Risch.Route.rischHypK_norm_orig.{u} := rfl
#same_binders rischHypK_norm_orig _root_.Risch.Route.rischHypK_norm_orig

end Transfer
section Bridges
variable {L : Type u} [Field L] [Differential L]
variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]
/-- **W6 (K4 on the normalized problem).** With Hyp's source check on the normalized input,
E2E's hypotheses give a `D`-stable `K = C(X, y) = C(X, Y) ⊆ L`, a realization of `Y² = P` in `K`
whose source value is `e`'s, and the transport of non-elementarity from `L` to `K`. *Plan: K4
(`hyp_bridge`) on `p` with the stored part `⟨s.A, s.B/g⟩` (W2′), then W4 in `K`.* -/
theorem hyp_bridge_norm {e : Expr} {p : XYProblem} (hp : toXY e = some p) {nq : NormProblem}
    (hq : normXY p = some nq) (s : HypStored) (hsrc : checkSrcH (nq.q.toHyp s) = true)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) :
    ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : HypRealization (nq.q.toHyp s) C K, ((R.srcVal : K) : L) = e.eval S X ∧
        (HasElementaryIntegralAnyConstants L (e.eval S X) →
          HasElementaryIntegralAnyConstants K R.srcVal) :=
  _root_.Risch.Route.hyp_bridge_norm (e := e) (p := p) (hp := hp) (nq := nq) (hq := hq) (s := s) (hsrc := hsrc) (hconst := hconst) (hC := hC) (S := S) (X := X) (hX := hX) (hgen := hgen) (hdef := hdef)

example : type_of% @hyp_bridge_norm.{u} = type_of% @_root_.Risch.Route.hyp_bridge_norm.{u} := rfl
#same_binders hyp_bridge_norm _root_.Risch.Route.hyp_bridge_norm

/-- **W6′ (N2′ on the normalized problem).** As W6, over `ℚ(√d)` (`evK` as N2′). -/
theorem hypK_bridge_norm {e : Expr} {p : XYProblem} (hp : toXY e = some p) {nq : NormProblem}
    (hq : normXY p = some nq) (s : HypStored) (o : HypKOffer)
    (hsrc : checkSrcH (nq.q.toHyp s) = true)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) :
    ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : HypRealizationK (QF o.d) (nq.q.toHyp s) C K, ((R.srcVal : K) : L) = e.eval S X :=
  _root_.Risch.Route.hypK_bridge_norm (e := e) (p := p) (hp := hp) (nq := nq) (hq := hq) (s := s) (o := o) (hsrc := hsrc) (hconst := hconst) (hC := hC) (S := S) (X := X) (hX := hX) (hgen := hgen) (hdef := hdef)

example : type_of% @hypK_bridge_norm.{u} = type_of% @_root_.Risch.Route.hypK_bridge_norm.{u} := rfl
#same_binders hypK_bridge_norm _root_.Risch.Route.hypK_bridge_norm

end Bridges
/-- **W7a.** Every `.base` answer of the extended run is `routeExpr2`'s. -/
theorem routeExpr3_base_eq (pr : Producers) (pr2 : Producers2) (e : Expr) (r : Routed2 e)
    (h : routeExpr3 pr pr2 e = .base r) : r = routeExpr2 pr pr2 e :=
  _root_.Risch.Route.routeExpr3_base_eq (pr := pr) (pr2 := pr2) (e := e) (r := r) (h := h)

example : type_of% @routeExpr3_base_eq = type_of% @_root_.Risch.Route.routeExpr3_base_eq := rfl
#same_binders routeExpr3_base_eq _root_.Risch.Route.routeExpr3_base_eq

/-- **W7b (conservativity).** Where `routeExpr2` does not give a routable report back, the
extended run is `routeExpr2`'s answer. -/
theorem routeExpr3_base (pr : Producers) (pr2 : Producers2) (e : Expr)
    (h : ∀ r : ExprResult e, routeExpr2 pr pr2 e = .base (.direct r) → routable r = false) :
    routeExpr3 pr pr2 e = .base (routeExpr2 pr pr2 e) :=
  _root_.Risch.Route.routeExpr3_base (pr := pr) (pr2 := pr2) (e := e) (h := h)

example : type_of% @routeExpr3_base = type_of% @_root_.Risch.Route.routeExpr3_base := rfl
#same_binders routeExpr3_base _root_.Risch.Route.routeExpr3_base

/-- **W7c (no answer lost).** A definite verdict of `routeExpr2` is `routeExpr3`'s. -/
theorem routeExpr3_verdict_of (pr : Producers) (pr2 : Producers2) (e : Expr) (b : Bool)
    (h : (routeExpr2 pr pr2 e).verdict = some b) : (routeExpr3 pr pr2 e).verdict = some b :=
  _root_.Risch.Route.routeExpr3_verdict_of (pr := pr) (pr2 := pr2) (e := e) (b := b) (h := h)

example : type_of% @routeExpr3_verdict_of = type_of% @_root_.Risch.Route.routeExpr3_verdict_of := rfl
#same_binders routeExpr3_verdict_of _root_.Risch.Route.routeExpr3_verdict_of

/-- **W7d (provenance, Hyp).** A normalized Hyp answer is `rischHyp` on the normalized problem of
`toXY e`'s problem with ADR 0014's Hyp producer's offer for it, after `routeExpr2` gave the
routable report back; never a refusal. -/
theorem routeExpr3_hyp (pr : Producers) (pr2 : Producers2) (e : Expr) (p : XYProblem)
    (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (r : HypResult (nq.q.toHyp s)) (h : routeExpr3 pr pr2 e = .hyp p hp nq hq s r) :
    (∃ r₀, routeExpr2 pr pr2 e = .base (.direct r₀) ∧ routable r₀ = true) ∧
      (∃ c, pr.hyp nq.q = some (s, c) ∧ r = rischHyp (fun _ => some c) (nq.q.toHyp s)) ∧
      ∀ w, r ≠ .refused w :=
  _root_.Risch.Route.routeExpr3_hyp (pr := pr) (pr2 := pr2) (e := e) (p := p) (hp := hp) (nq := nq) (hq := hq) (s := s) (r := r) (h := h)

example : type_of% @routeExpr3_hyp = type_of% @_root_.Risch.Route.routeExpr3_hyp := rfl
#same_binders routeExpr3_hyp _root_.Risch.Route.routeExpr3_hyp

/-- **W7d (provenance, HypB).** -/
theorem routeExpr3_hypB (pr : Producers) (pr2 : Producers2) (e : Expr) (p : XYProblem)
    (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (r : HypBResult (nq.q.toHyp s)) (h : routeExpr3 pr pr2 e = .hypB p hp nq hq s r) :
    (∃ r₀, routeExpr2 pr pr2 e = .base (.direct r₀) ∧ routable r₀ = true) ∧
      (∃ ca cl, pr2.hypB nq.q = some (s, ca, cl) ∧
        r = rischHypB (fun _ => ca) (fun _ => some cl) (nq.q.toHyp s)) ∧
      ∀ w wl, r ≠ .refused w wl :=
  _root_.Risch.Route.routeExpr3_hypB (pr := pr) (pr2 := pr2) (e := e) (p := p) (hp := hp) (nq := nq) (hq := hq) (s := s) (r := r) (h := h)

example : type_of% @routeExpr3_hypB = type_of% @_root_.Risch.Route.routeExpr3_hypB := rfl
#same_binders routeExpr3_hypB _root_.Risch.Route.routeExpr3_hypB

/-- **W7d (provenance, HypK).** -/
theorem routeExpr3_hypK (pr : Producers) (pr2 : Producers2) (e : Expr) (p : XYProblem)
    (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (o : HypKOffer) (r : HypKResult (QF o.d) (nq.q.toHyp s))
    (h : routeExpr3 pr pr2 e = .hypK p hp nq hq s o r) :
    (∃ r₀, routeExpr2 pr pr2 e = .base (.direct r₀) ∧ routable r₀ = true) ∧
      pr2.hypK nq.q = some (s, o) ∧
      r = rischHypK (fun _ => none) (fun _ => none) (fun _ => some o.c) (nq.q.toHyp s) ∧
      ∀ w wl wk, r ≠ .refused w wl wk :=
  _root_.Risch.Route.routeExpr3_hypK (pr := pr) (pr2 := pr2) (e := e) (p := p) (hp := hp) (nq := nq) (hq := hq) (s := s) (o := o) (r := r) (h := h)

example : type_of% @routeExpr3_hypK = type_of% @_root_.Risch.Route.routeExpr3_hypK := rfl
#same_binders routeExpr3_hypK _root_.Risch.Route.routeExpr3_hypK

section Sound
variable {L : Type u} [Field L] [Differential L]
variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]
/-- **W8a (soundness).** Under E2E's hypotheses every answer of the extended run holds (Q6).
*Plan: N5 on `base` (`routeExpr2_sound` via W7a); on the normalized routes W6/W6′ (the
realization exists, and non-elementarity transports) and the entry points' per-realization
soundness (`rischHyp_sound`, `rischHypB_sound`, `rischHypK_sound`) on `nq.q.toHyp s`.* -/
theorem routeExpr3_sound (pr : Producers) (pr2 : Producers2) (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) : (routeExpr3 pr pr2 e).Holds C S X :=
  _root_.Risch.Route.routeExpr3_sound (pr := pr) (pr2 := pr2) (e := e) (hconst := hconst) (hC := hC) (S := S) (X := X) (hX := hX) (hgen := hgen) (hdef := hdef)

example : type_of% @routeExpr3_sound.{u} = type_of% @_root_.Risch.Route.routeExpr3_sound.{u} := rfl
#same_binders routeExpr3_sound _root_.Risch.Route.routeExpr3_sound

/-- **W8b.** A `true` verdict gives an elementary integral over `L` (as N5′). -/
theorem routeExpr3_integral (pr : Producers) (pr2 : Producers2) (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (h : (routeExpr3 pr pr2 e).verdict = some true) :
    HasElementaryIntegralAnyConstants L (e.eval S X) :=
  _root_.Risch.Route.routeExpr3_integral (pr := pr) (pr2 := pr2) (e := e) (hconst := hconst) (hC := hC) (S := S) (X := X) (hX := hX) (hgen := hgen) (hdef := hdef) (h := h)

example : type_of% @routeExpr3_integral.{u} = type_of% @_root_.Risch.Route.routeExpr3_integral.{u} := rfl
#same_binders routeExpr3_integral _root_.Risch.Route.routeExpr3_integral

/-- **W8c.** A `false` verdict's meaning is the `L`-level claim. -/
theorem verdict3_false_holds {e : Expr} {S : ExpLog L} {X : L} (r : Routed3 e)
    (h : r.verdict = some false) (hH : r.Holds C S X) :
    ¬ HasElementaryIntegralAnyConstants L (e.eval S X) :=
  _root_.Risch.Route.verdict3_false_holds (e := e) (S := S) (X := X) (r := r) (h := h) (hH := hH)

example : type_of% @verdict3_false_holds.{u} = type_of% @_root_.Risch.Route.verdict3_false_holds.{u} := rfl
#same_binders verdict3_false_holds _root_.Risch.Route.verdict3_false_holds

end Sound
/-- **W8d (no flip).** No `true`/`false` pair from two runs (any producers) on one `e` with a
model of E2E's hypotheses. With W7c, this covers pairs of a `routeExpr2` and a `routeExpr3` run. -/
theorem routed3_no_flip {e : Expr}
    (hmod : ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra (AlgebraicClosure ℚ) L)
      (S : ExpLog L) (X : L), X′ = 1 ∧
      (∀ c : AlgebraicClosure ℚ, (algebraMap (AlgebraicClosure ℚ) L c)′ = 0) ∧
      (∀ y : L, y′ = 0 → y ∈ (algebraMap (AlgebraicClosure ℚ) L).range) ∧
      IntermediateField.adjoin (AlgebraicClosure ℚ)
        (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ ∧ e.Defined S X)
    (pr pr' : Producers) (pr2 pr2' : Producers2) :
    ¬ ((routeExpr3 pr pr2 e).verdict = some true ∧ (routeExpr3 pr' pr2' e).verdict = some false) :=
  _root_.Risch.Route.routed3_no_flip (e := e) (hmod := hmod) (pr := pr) (pr' := pr') (pr2 := pr2) (pr2' := pr2')

example : type_of% @routed3_no_flip = type_of% @_root_.Risch.Route.routed3_no_flip := rfl
#same_binders routed3_no_flip _root_.Risch.Route.routed3_no_flip

end Risch.Route.Adr24Statements

namespace Risch.Trig.Adr24Statements

open Risch Risch.Build Risch.M2I Risch.G0 Risch.G0K Risch.Route
open scoped Differential
variable {L : Type u} [Field L] [Differential L]
/-- **W9 (`routeExpr3` in a model without `hgen`).** As ADR 0022's S3 (`routeExpr2_trueReads`):
in any `M` with an `ExpLog` structure where `e_t` is defined at `t′ = 1`, a `true` verdict of
`routeExpr3` holds in the reading `trueReads3`, and `e_t`'s value has an elementary integral over
`M`. *Plan: the values field is a model (`valField_model`); W8a there; W6/W6′'s realization
carried to `M` (`Risch/Trig/Lift.lean`), as S3.* -/
theorem routeExpr3_trueReads {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    (pr : Producers) (pr2 : Producers2) (et : Expr)
    {M : Type u} [Field M] [Differential M] [Algebra C M]
    (hconst : ∀ c : C, (algebraMap C M c)′ = 0)
    (hC : ∀ y : M, y′ = 0 → y ∈ (algebraMap C M).range) (S' : ExpLog M) (t' : M)
    (ht : t'′ = 1) (hdef : et.Defined S' t') (h : (routeExpr3 pr pr2 et).verdict = some true) :
    trueReads3 C S' t' (routeExpr3 pr pr2 et) ∧ HasElementaryIntegral M (et.eval S' t') :=
  _root_.Risch.Trig.routeExpr3_trueReads (C := C) (pr := pr) (pr2 := pr2) (et := et) (M := M) (hconst := hconst) (hC := hC) (S' := S') (t' := t') (ht := ht) (hdef := hdef) (h := h)

example : type_of% @routeExpr3_trueReads.{u} = type_of% @_root_.Risch.Trig.routeExpr3_trueReads.{u} := rfl
#same_binders routeExpr3_trueReads _root_.Risch.Trig.routeExpr3_trueReads

/-- **W10a (provenance).** `routeTrig3`'s verdict is `routeExpr3`'s on the computed `e_t`. -/
theorem routeTrig3_eq (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) :
    (routeTrig3 pr pr2 e).verdict = (routeExpr3 pr pr2 p.et).verdict :=
  _root_.Risch.Trig.routeTrig3_eq (pr := pr) (pr2 := pr2) (e := e) (p := p) (hp := hp)

example : type_of% @routeTrig3_eq = type_of% @_root_.Risch.Trig.routeTrig3_eq := rfl
#same_binders routeTrig3_eq _root_.Risch.Trig.routeTrig3_eq

/-- **W10b (no answer lost).** A definite verdict of ADR 0022's `routeTrig` is `routeTrig3`'s. -/
theorem routeTrig3_verdict_of (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (b : Bool)
    (h : (routeTrig pr pr2 e).verdict = some b) : (routeTrig3 pr pr2 e).verdict = some b :=
  _root_.Risch.Trig.routeTrig3_verdict_of (pr := pr) (pr2 := pr2) (e := e) (b := b) (h := h)

example : type_of% @routeTrig3_verdict_of = type_of% @_root_.Risch.Trig.routeTrig3_verdict_of := rfl
#same_binders routeTrig3_verdict_of _root_.Risch.Trig.routeTrig3_verdict_of

section TrigSound
variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]
/-- **W10c (`notElementary` transfers).** As ADR 0022's S4, with `routeExpr3`. Proved from W8a,
W8c and W10a: S4's model construction, then the shared change-of-generator library's
`Risch.ChangeGen.not_changeGen_tower` with S4's tower `towerOverValField` (instead of a copy of S4's
tail). -/
theorem routeTrig3_notElementary (pr : Producers) (pr2 : Producers2) (e : ExprK QI)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (σ : QI →+* L)
    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X}) = ⊤)
    (hdef : e.Defined σ S X) (h : (routeTrig3 pr pr2 e).verdict = some false) :
    ¬ HasElementaryIntegralAnyConstants L (e.eval σ S X) :=
  _root_.Risch.Trig.routeTrig3_notElementary (pr := pr) (pr2 := pr2) (e := e) (hconst := hconst) (hC := hC) (σ := σ) (hσ := hσ) (S := S) (X := X) (hX := hX) (hgen := hgen) (hdef := hdef) (h := h)

example : type_of% @routeTrig3_notElementary.{u} = type_of% @_root_.Risch.Trig.routeTrig3_notElementary.{u} := rfl
#same_binders routeTrig3_notElementary _root_.Risch.Trig.routeTrig3_notElementary

/-- **W10d (`integral` transfers).** As ADR 0022's S5, with `routeExpr3` and `trueReads3`. -/
theorem routeTrig3_integral (pr : Producers) (pr2 : Producers2) (e : ExprK QI)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (σ : QI →+* L)
    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X}) = ⊤)
    (hdef : e.Defined σ S X) (p : TrigProblem) (hp : toTrig e = some p)
    (h : (routeExpr3 pr pr2 p.et).verdict = some true) :
    trueReads3 C (S.scale (wOf σ S X p.q)) (Scaled.of (tOf σ (uOf σ S X p.q)))
      (routeExpr3 pr pr2 p.et) :=
  _root_.Risch.Trig.routeTrig3_integral (pr := pr) (pr2 := pr2) (e := e) (hconst := hconst) (hC := hC) (σ := σ) (hσ := hσ) (S := S) (X := X) (hX := hX) (hgen := hgen) (hdef := hdef) (p := p) (hp := hp) (h := h)

example : type_of% @routeTrig3_integral.{u} = type_of% @_root_.Risch.Trig.routeTrig3_integral.{u} := rfl
#same_binders routeTrig3_integral _root_.Risch.Trig.routeTrig3_integral

/-- **W10e (the corollary).** As ADR 0022's S5′. -/
theorem routeTrig3_hasElementaryIntegral (pr : Producers) (pr2 : Producers2)
    (e : ExprK QI) (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (σ : QI →+* L)
    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X}) = ⊤)
    (hdef : e.Defined σ S X) (h : (routeTrig3 pr pr2 e).verdict = some true) :
    HasElementaryIntegralAnyConstants L (e.eval σ S X) :=
  _root_.Risch.Trig.routeTrig3_hasElementaryIntegral (pr := pr) (pr2 := pr2) (e := e) (hconst := hconst) (hC := hC) (σ := σ) (hσ := hσ) (S := S) (X := X) (hX := hX) (hgen := hgen) (hdef := hdef) (h := h)

example : type_of% @routeTrig3_hasElementaryIntegral.{u} = type_of% @_root_.Risch.Trig.routeTrig3_hasElementaryIntegral.{u} := rfl
#same_binders routeTrig3_hasElementaryIntegral _root_.Risch.Trig.routeTrig3_hasElementaryIntegral

/-- **W10f (soundness).** As ADR 0022's S3: every answer holds (Q9). -/
theorem routeTrig3_sound (pr : Producers) (pr2 : Producers2) (e : ExprK QI)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (σ : QI →+* L)
    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X}) = ⊤)
    (hdef : e.Defined σ S X) : (routeTrig3 pr pr2 e).Holds C σ S X :=
  _root_.Risch.Trig.routeTrig3_sound (pr := pr) (pr2 := pr2) (e := e) (hconst := hconst) (hC := hC) (σ := σ) (hσ := hσ) (S := S) (X := X) (hX := hX) (hgen := hgen) (hdef := hdef)

example : type_of% @routeTrig3_sound.{u} = type_of% @_root_.Risch.Trig.routeTrig3_sound.{u} := rfl
#same_binders routeTrig3_sound _root_.Risch.Trig.routeTrig3_sound

end TrigSound
/-- **W10g (no flip).** As ADR 0022's S6. -/
theorem routeTrig3_no_flip {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    (pr pr' : Producers) (pr2 pr2' : Producers2) (e : ExprK QI)
    (hmod : ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L)
      (σ : QI →+* L) (S : ExpLog L) (X : L),
      (∀ c : C, (algebraMap C L c)′ = 0) ∧ (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) ∧
      (∀ c : QI, (σ c)′ = 0) ∧ X′ = 1 ∧
      IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X}) = ⊤ ∧
      e.Defined σ S X) :
    ¬ ((routeTrig3 pr pr2 e).verdict = some true ∧ (routeTrig3 pr' pr2' e).verdict = some false) :=
  _root_.Risch.Trig.routeTrig3_no_flip (C := C) (pr := pr) (pr' := pr') (pr2 := pr2) (pr2' := pr2') (e := e) (hmod := hmod)

example : type_of% @routeTrig3_no_flip.{u} = type_of% @_root_.Risch.Trig.routeTrig3_no_flip.{u} := rfl
#same_binders routeTrig3_no_flip _root_.Risch.Trig.routeTrig3_no_flip

end Risch.Trig.Adr24Statements

