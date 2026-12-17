import Risch.Analytic.Tau
import Risch.Analytic.SqAlong
import Risch.Analytic.G0KAlong

/-!
# ADR 0069's signed-off statements, stages from §28 on (the τ step, sq, and later stages)

Split from `Test/Adr69Statements.lean` (lead, 2026-12-17, §29.13: that file's script reached its 900 s step limit).
The blocks below moved unchanged: each statement copied in `∀`-form and proved by the repository theorem of the same
name, with `type_of% copy = type_of% repo := rfl` and `#same_binders copy repo`; definitions pinned by their bodies.
Negative controls, and the path-test statement check: `scripts/test_adr69b_statements.py`. Docstrings are not
compared.
-/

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

/-! ## ADR 0069 §28: the τ step (signed off §28.8; τ-N′ `rootFn_rational'`, `comp_hnz'`, `rootFn_rational_den` signed off §28.10)

Copies of the signed-off statements of §28.3 (from the signed draft, `ae4300d5`), less `rootFn_rational`, which is
false (`Test/Adr69Tau.lean`, `ctl_rootFn_rational_false`), with τ-N′ in its place (§28.10); pins of D-τN and D-τT. -/

namespace Adr69CheckTau

open Polynomial Filter Topology
open scoped Differential
open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6e Risch.Analytic.Tau Risch.G0

-- D-τN, D-τT (pinned by their bodies)
example (s : ℂ) (τ : ℂ → ℂ) : NonConstAt s τ = ∀ c : ℂ, ∃ᶠ w in 𝓝[≠] s, τ w ≠ c := rfl
example (T : LTerms) (τ : ℂ → ℂ) : termsComp T τ = T.map fun cu => (cu.1, fun w => cu.2 (τ w)) := rfl

-- lvlFn_comp_mero (§28.3)
theorem lvlFn_comp_mero :
    ∀ (a : Lvl 0) {τ : ℂ → ℂ} {s : ℂ} (hτ : MeromorphicAt τ s),
      MeromorphicAt (fun w => lvlFn a (τ w)) s :=
  @_root_.Risch.Analytic.Tau.lvlFn_comp_mero
example : type_of% @lvlFn_comp_mero = type_of% @_root_.Risch.Analytic.Tau.lvlFn_comp_mero := rfl
#same_binders lvlFn_comp_mero _root_.Risch.Analytic.Tau.lvlFn_comp_mero

-- rootFn_comp_mero (§28.3)
theorem rootFn_comp_mero :
    ∀ (rs : RootSumX 0) (α : ℂ) {τ : ℂ → ℂ} {s : ℂ} (hτ : MeromorphicAt τ s),
      MeromorphicAt (fun w => rootFn rs α (τ w)) s :=
  @_root_.Risch.Analytic.Tau.rootFn_comp_mero
example : type_of% @rootFn_comp_mero = type_of% @_root_.Risch.Analytic.Tau.rootFn_comp_mero := rfl
#same_binders rootFn_comp_mero _root_.Risch.Analytic.Tau.rootFn_comp_mero

-- lvlKFn_comp_mero (§28.3)
theorem lvlKFn_comp_mero :
    ∀ {k : Type} [Field k] [DecidableEq k] [CharZero k] (σ : k →+* ℂ) (a : LvlK k 0) {τ : ℂ → ℂ} {s : ℂ} (hτ : MeromorphicAt τ s),
      MeromorphicAt (fun w => lvlKFn σ a (τ w)) s :=
  @_root_.Risch.Analytic.Tau.lvlKFn_comp_mero
example : type_of% @lvlKFn_comp_mero = type_of% @_root_.Risch.Analytic.Tau.lvlKFn_comp_mero := rfl
#same_binders lvlKFn_comp_mero _root_.Risch.Analytic.Tau.lvlKFn_comp_mero

-- baseTerms_comp_mero (§28.3)
theorem baseTerms_comp_mero :
    ∀ {g : Lvl 0} (c : TowerIntegralCert Tower.base g) {τ : ℂ → ℂ} {s : ℂ} (hτ : MeromorphicAt τ s),
      ∀ cu ∈ termsComp (baseTerms c) τ, MeromorphicAt cu.2 s :=
  @_root_.Risch.Analytic.Tau.baseTerms_comp_mero
example : type_of% @baseTerms_comp_mero = type_of% @_root_.Risch.Analytic.Tau.baseTerms_comp_mero := rfl
#same_binders baseTerms_comp_mero _root_.Risch.Analytic.Tau.baseTerms_comp_mero

-- germ_lvlFn_comp (§28.3)
theorem germ_lvlFn_comp :
    ∀ {s : ℂ} {τ : ℂ → ℂ} (φ : Lvl 0 →+* M s) (hτ : GermOf s τ (φ (Lvl.x 0))) (a : Lvl 0),
      GermOf s (fun w => lvlFn a (τ w)) (φ a) :=
  @_root_.Risch.Analytic.Tau.germ_lvlFn_comp
example : type_of% @germ_lvlFn_comp = type_of% @_root_.Risch.Analytic.Tau.germ_lvlFn_comp := rfl
#same_binders germ_lvlFn_comp _root_.Risch.Analytic.Tau.germ_lvlFn_comp

-- germ_rootFn_comp (§28.3)
theorem germ_rootFn_comp :
    ∀ {s : ℂ} {τ : ℂ → ℂ} (φ : Lvl 0 →+* M s) (hτ : GermOf s τ (φ (Lvl.x 0))) (rs : RootSumX 0) (α : ℂ),
      GermOf s (fun w => rootFn rs α (τ w)) (rootArg s φ rs α) :=
  @_root_.Risch.Analytic.Tau.germ_rootFn_comp
example : type_of% @germ_rootFn_comp = type_of% @_root_.Risch.Analytic.Tau.germ_rootFn_comp := rfl
#same_binders germ_rootFn_comp _root_.Risch.Analytic.Tau.germ_rootFn_comp

-- germ_lvlKFn_comp (§28.3)
theorem germ_lvlKFn_comp :
    ∀ {k : Type} [Field k] [DecidableEq k] [CharZero k] (σ : k →+* ℂ) {s : ℂ} {τ : ℂ → ℂ} (ψ : LvlK k 0 →+* M s) (hc : ∀ c : k, ψ (LvlK.const c) = algebraMap ℂ (M s) (σ c)) (hτ : GermOf s τ (ψ (LvlK.x 0))) (a : LvlK k 0),
      GermOf s (fun w => lvlKFn σ a (τ w)) (ψ a) :=
  @_root_.Risch.Analytic.Tau.germ_lvlKFn_comp
example : type_of% @germ_lvlKFn_comp = type_of% @_root_.Risch.Analytic.Tau.germ_lvlKFn_comp := rfl
#same_binders germ_lvlKFn_comp _root_.Risch.Analytic.Tau.germ_lvlKFn_comp

-- evalAt_eq_hom (§28.3)
theorem evalAt_eq_hom :
    ∀ {s : ℂ} {t : M s} (ht : t ∉ (algebraMap ℂ (M s)).range),
      ∃ φ : Lvl 0 →+* M s, φ (Lvl.x 0) = t ∧ ∀ g : Lvl 0, Risch.Sqrt.evalAt ℂ t g = φ g :=
  @_root_.Risch.Analytic.Tau.evalAt_eq_hom
example : type_of% @evalAt_eq_hom = type_of% @_root_.Risch.Analytic.Tau.evalAt_eq_hom := rfl
#same_binders evalAt_eq_hom _root_.Risch.Analytic.Tau.evalAt_eq_hom

-- not_const_of_param (§28.3)
theorem not_const_of_param :
    ∀ {s : ℂ} {t : M s} (X : Lvl 0) (h : Risch.Sqrt.evalAt ℂ t X = Analytic.X s),
      t ∉ (algebraMap ℂ (M s)).range :=
  @_root_.Risch.Analytic.Tau.not_const_of_param
example : type_of% @not_const_of_param = type_of% @_root_.Risch.Analytic.Tau.not_const_of_param := rfl
#same_binders not_const_of_param _root_.Risch.Analytic.Tau.not_const_of_param

-- nonConst_of_germ (§28.3)
theorem nonConst_of_germ :
    ∀ {s : ℂ} {τ : ℂ → ℂ} {t : M s} (h : GermOf s τ t) (ht : t ∉ (algebraMap ℂ (M s)).range),
      NonConstAt s τ :=
  @_root_.Risch.Analytic.Tau.nonConst_of_germ
example : type_of% @nonConst_of_germ = type_of% @_root_.Risch.Analytic.Tau.nonConst_of_germ := rfl
#same_binders nonConst_of_germ _root_.Risch.Analytic.Tau.nonConst_of_germ

-- germ_certValAt_comp (§28.3)
theorem germ_certValAt_comp :
    ∀ {s : ℂ} {τ : ℂ → ℂ} {t : M s} (hτ : GermOf s τ t) (ht : t ∉ (algebraMap ℂ (M s)).range) (v : Lvl 0) (logs : List (ℚ × Lvl 0)) (roots : List (RootSumX 0)),
      GermOf s (fun w => deriv (fun u => lvlFn v (τ u)) w +
        ((termsComp (baseTerms (g := 0) ⟨v, logs, roots⟩) τ).map fun cu => cu.1 * logDeriv cu.2 w).sum)
      (Risch.Sqrt.certValAt ℂ t v logs roots) :=
  @_root_.Risch.Analytic.Tau.germ_certValAt_comp
example : type_of% @germ_certValAt_comp = type_of% @_root_.Risch.Analytic.Tau.germ_certValAt_comp := rfl
#same_binders germ_certValAt_comp _root_.Risch.Analytic.Tau.germ_certValAt_comp

-- comp_eventually_ne (§28.3)
theorem comp_eventually_ne :
    ∀ {τ : ℂ → ℂ} {s : ℂ} (hτ : MeromorphicAt τ s) (hnc : NonConstAt s τ) {p q : ℂ[X]} (hp : p ≠ 0) (hq : q ≠ 0),
      ∀ᶠ w in 𝓝[≠] s, p.eval (τ w) / q.eval (τ w) ≠ 0 :=
  @_root_.Risch.Analytic.Tau.comp_eventually_ne
example : type_of% @comp_eventually_ne = type_of% @_root_.Risch.Analytic.Tau.comp_eventually_ne := rfl
#same_binders comp_eventually_ne _root_.Risch.Analytic.Tau.comp_eventually_ne

-- comp_hnz (§28.3)
theorem comp_hnz :
    ∀ {τ : ℂ → ℂ} {s : ℂ} (hτ : MeromorphicAt τ s) (hnc : NonConstAt s τ) {U : ℂ → ℂ} (hU : ∃ p q : ℂ[X], q ≠ 0 ∧ ∀ z, U z = p.eval z / q.eval z) (h0 : ∃ z₀, ∃ᶠ w in 𝓝[≠] z₀, U w ≠ 0),
      ∀ᶠ w in 𝓝[≠] s, U (τ w) ≠ 0 :=
  @_root_.Risch.Analytic.Tau.comp_hnz
example : type_of% @comp_hnz = type_of% @_root_.Risch.Analytic.Tau.comp_hnz := rfl
#same_binders comp_hnz _root_.Risch.Analytic.Tau.comp_hnz

-- lvlFn_rational (§28.3)
theorem lvlFn_rational :
    ∀ (a : Lvl 0),
      ∃ p q : ℂ[X], q ≠ 0 ∧ ∀ z, lvlFn a z = p.eval z / q.eval z :=
  @_root_.Risch.Analytic.Tau.lvlFn_rational
example : type_of% @lvlFn_rational = type_of% @_root_.Risch.Analytic.Tau.lvlFn_rational := rfl
#same_binders lvlFn_rational _root_.Risch.Analytic.Tau.lvlFn_rational

-- rootFn_rational' (τ-N′, signed off §28.10)
theorem rootFn_rational' :
    ∀ (rs : RootSumX 0) (α : ℂ),
      ∃ p q : ℂ[X], q ≠ 0 ∧ ∀ z, q.eval z ≠ 0 → rootFn rs α z = p.eval z / q.eval z :=
  @_root_.Risch.Analytic.Tau.rootFn_rational'
example : type_of% @rootFn_rational' = type_of% @_root_.Risch.Analytic.Tau.rootFn_rational' := rfl
#same_binders rootFn_rational' _root_.Risch.Analytic.Tau.rootFn_rational'

-- comp_hnz' (τ-N′, signed off §28.10)
theorem comp_hnz' :
    ∀ {τ : ℂ → ℂ} {s : ℂ} (hτ : MeromorphicAt τ s) (hnc : NonConstAt s τ) {U : ℂ → ℂ} (hU : ∃ p q : ℂ[X], q ≠ 0 ∧ ∀ z, q.eval z ≠ 0 → U z = p.eval z / q.eval z) (h0 : ∃ z₀, ∃ᶠ w in 𝓝[≠] z₀, U w ≠ 0),
      ∀ᶠ w in 𝓝[≠] s, U (τ w) ≠ 0 :=
  @_root_.Risch.Analytic.Tau.comp_hnz'
example : type_of% @comp_hnz' = type_of% @_root_.Risch.Analytic.Tau.comp_hnz' := rfl
#same_binders comp_hnz' _root_.Risch.Analytic.Tau.comp_hnz'

-- rootFn_rational_den (τ-N′, which `q`; signed off §28.10)
theorem rootFn_rational_den :
    ∀ (rs : RootSumX 0) (α : ℂ),
    let N := (CompPoly.CPolynomial.toPoly rs.S).natDegree
    let D := fun k => ((eRF ((CompPoly.CPolynomial.toPoly rs.S).coeff k)).denom.map (algebraMap ℚ ℂ))
    (∏ k ∈ Finset.range (N + 1), D k) ≠ 0 ∧ ∃ p : ℂ[X], ∀ z, (∏ k ∈ Finset.range (N + 1), D k).eval z ≠ 0 →
      rootFn rs α z = p.eval z / (∏ k ∈ Finset.range (N + 1), D k).eval z :=
  @_root_.Risch.Analytic.Tau.rootFn_rational_den
example : type_of% @rootFn_rational_den = type_of% @_root_.Risch.Analytic.Tau.rootFn_rational_den := rfl
#same_binders rootFn_rational_den _root_.Risch.Analytic.Tau.rootFn_rational_den

end Adr69CheckTau

/-! ## ADR 0069 §29: the sq stage (signed off §29.11) -/

namespace Adr69CheckSq

open Polynomial Filter Topology
open scoped Differential
open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route
  Risch.G0 Risch.Sqrt Risch.Interval Risch.Analytic.Tau Risch.HypK Risch.G0K Risch.Trig Risch.Analytic.A6e
  Risch.G0F.Route Risch.GCRoute

-- D-SA … D-SX (§29.2, pinned by their bodies)
example (P : List (Lvl 0)) (J : Set ℝ) (Y : ℕ → ℂ → ℂ) :
    SqAlong P J Y = ∀ i < P.length, HypAlong (P.getD i 1) J (Y i) := rfl
example (inp : SqInput) (Y : ℕ → ℂ → ℂ) (z : ℂ) : sqSrcFn inp Y z = inp.src.eval z (fun i => Y i z) := rfl
example (P : List (Lvl 0)) (Y : ℕ → ℂ → ℂ) (n : ℕ) (z : ℂ) :
    ySFn P Y n z = ((List.range P.length).map fun i => if n.testBit i then Y i z else 1).prod := rfl
example (P : List (Lvl 0)) (Y : ℕ → ℂ → ℂ) (n : ℕ) (coord : List (Lvl 0)) (z : ℂ) :
    tauFn P Y n coord z = (coord.zipIdx.map fun p => lvlFn p.1 z * ySFn P Y n z ^ p.2).sum := rfl
example (P : List (Lvl 0)) (Y : ℕ → ℂ → ℂ) (n : ℕ) : compV P Y n .zero = fun _ => 0 := rfl
example (P : List (Lvl 0)) (Y : ℕ → ℂ → ℂ) (n : ℕ) v logs roots : compV P Y n (.rat v logs roots) = lvlFn v := rfl
example (P : List (Lvl 0)) (Y : ℕ → ℂ → ℂ) (n : ℕ) w logs :
    compV P Y n (.log w logs) = fun z => lvlFn w z * ySFn P Y n z := rfl
example (P : List (Lvl 0)) (Y : ℕ → ℂ → ℂ) (n : ℕ) X Y' coord v logs roots :
    compV P Y n (.g0 X Y' coord v logs roots) = fun z => lvlFn v (tauFn P Y n coord z) := rfl
example (P : List (Lvl 0)) (Y : ℕ → ℂ → ℂ) (n : ℕ) : compT P Y n .zero = [] := rfl
example (P : List (Lvl 0)) (Y : ℕ → ℂ → ℂ) (n : ℕ) v logs roots :
    compT P Y n (.rat v logs roots) = baseTerms (g := 0) ⟨v, logs, roots⟩ := rfl
example (P : List (Lvl 0)) (Y : ℕ → ℂ → ℂ) (n : ℕ) w logs :
    compT P Y n (.log w logs) = (nzB logs).flatMap fun l =>
      [(((l.c : ℚ) : ℂ), fun z => lvlFn l.a z + lvlFn l.b z * ySFn P Y n z),
       (-((l.c : ℚ) : ℂ), fun z => lvlFn l.a z - lvlFn l.b z * ySFn P Y n z)] := rfl
example (P : List (Lvl 0)) (Y : ℕ → ℂ → ℂ) (n : ℕ) X Y' coord v logs roots :
    compT P Y n (.g0 X Y' coord v logs roots) = termsComp (baseTerms (g := 0) ⟨v, logs, roots⟩) (tauFn P Y n coord) :=
  rfl
example (inp : SqInput) (c : SqCert) (Y : ℕ → ℂ → ℂ) (z : ℂ) :
    sqV inp c Y z = (c.comps.zipIdx.map fun p => compV inp.P Y p.2 p.1 z).sum := rfl
example (inp : SqInput) (c : SqCert) (Y : ℕ → ℂ → ℂ) :
    sqTerms inp c Y = c.comps.zipIdx.flatMap fun p => compT inp.P Y p.2 p.1 := rfl
example (J : Set ℝ) (G : ℝ → ℝ) (V : ℂ → ℂ) (T : LTerms) : FormRe J G V T = (
  let Z := exclLF V T J
  (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
  ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (G t) t) ∧
    ∀ ℓ, ContLogLF T J Z ℓ →
      (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, F y - (antiLF V T ℓ y).re = F t - (antiLF V T ℓ t).re) ∧
      ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z, ∃ j ∈ jumpLF T,
        (F t₂ - (antiLF V T ℓ t₂).re) - (F t₁ - (antiLF V T ℓ t₁).re) = j.re) := rfl
example (inp : SqInput) (e : Expr) (J : Set ℝ) : SqEAlong inp e J = (
  ∃ Y : ℕ → ℂ → ℂ, SqAlong inp.P J Y ∧ ∀ t ∈ J, AnalyticAt ℂ (cval (toK e)) t ∧
    sqSrcFn inp Y =ᶠ[𝓝[≠] (t : ℂ)] cval (toK e) ∧ cval (toK e) t = (realValAt t e : ℂ)) := rfl
example (inp : SqInput) (e : Expr) (J : Set ℝ) (c : SqCert) : SqRAlong inp e J c = (
  ∃ Y : ℕ → ℂ → ℂ, SqAlong inp.P J Y ∧ (∀ t ∈ J, cval (toK e) t = (realValAt t e : ℂ)) ∧
    FormB J (cval (toK e)) (sqV inp c Y) (sqTerms inp c Y)) := rfl
example (inp : HypInput) (e : Expr) (J : Set ℝ) (VT : (ℂ → ℂ) → (ℂ → ℂ) × LTerms) : RAlongRe inp e J VT = (
  ∃ Y : ℂ → ℂ, HypAlong inp.P J Y ∧ FormRe J (fun t => realValAt t e) (VT Y).1 (VT Y).2) := rfl
example (inp : SqInput) (e : Expr) : SibSq inp e = (
  ∀ {L : Type} [Field L] [Differential L] [Algebra ℂ L], (∀ c : ℂ, (algebraMap ℂ L c)′ = 0) →
    (∀ y : L, y′ = 0 → y ∈ (algebraMap ℂ L).range) → ∀ (S : ExpLog L) (X : L), X′ = 1 →
    IntermediateField.adjoin ℂ (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ → e.Defined S X →
    ∃ (K : IntermediateField ℂ L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : SqRealization inp ℂ K, ((R.ev (Lvl.x 0) : K) : L) = X ∧ ((R.srcVal : K) : L) = e.eval S X) := rfl

-- sq_hnz (§29.3)
theorem sq_hnz :
    ∀ {inp : SqInput} {c : SqCert}
    (h : checkIndep inp.P c.indep && checkSrcQ inp && checkAllComps inp c = true) {t : ℂ} {Y : ℕ → ℂ → ℂ}
    (hY : ∀ i < inp.P.length, AnalyticAt ℂ (Y i) t ∧ ∀ᶠ z in 𝓝 t, Y i z ^ 2 = lvlFn (inp.P.getD i 1) z),
      ∀ cu ∈ sqTerms inp c Y, MeromorphicAt cu.2 t ∧ ∃ᶠ w in 𝓝[≠] t, cu.2 w ≠ 0 :=
  @_root_.Risch.Analytic.A6e.sq_hnz
example : type_of% @sq_hnz = type_of% @_root_.Risch.Analytic.A6e.sq_hnz := rfl
#same_binders sq_hnz _root_.Risch.Analytic.A6e.sq_hnz

-- sq_along (§29.3)
theorem sq_along :
    ∀ {inp : SqInput} {c : SqCert}
    (h : checkIndep inp.P c.indep && checkSrcQ inp && checkAllComps inp c = true) {J : Set ℝ} (hJo : IsOpen J)
    (hJc : IsPreconnected J) {Y : ℕ → ℂ → ℂ} (hY : SqAlong inp.P J Y)
    (hsrc : ∀ t ∈ J, AnalyticAt ℂ (sqSrcFn inp Y) t),
      FormB J (sqSrcFn inp Y) (sqV inp c Y) (sqTerms inp c Y) :=
  @_root_.Risch.Analytic.A6e.sq_along
example : type_of% @sq_along = type_of% @_root_.Risch.Analytic.A6e.sq_along := rfl
#same_binders sq_along _root_.Risch.Analytic.A6e.sq_along

-- sq_bridge_evX (§29.3)
theorem sq_bridge_evX :
    ∀ {e : Expr} {p : XYkProblem} (hp : toXYk e = some p) (s : SqStored),
      SibSq (p.toSq s) e :=
  @_root_.Risch.Analytic.A6e.sq_bridge_evX
example : type_of% @sq_bridge_evX = type_of% @_root_.Risch.Analytic.A6e.sq_bridge_evX := rfl
#same_binders sq_bridge_evX _root_.Risch.Analytic.A6e.sq_bridge_evX

-- sq_e_along (§29.3)
theorem sq_e_along :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYkProblem) (hp : toXYk e = some p) (s : SqStored) (r : SqResult (p.toSq s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.sq p hp s r)))))
    {J : Set ℝ} (hJc : IsPreconnected J) (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ i < p.P.length, ∀ t ∈ J, AnalyticAt ℂ (lvlFn (p.P.getD i 1)) t ∧ lvlFn (p.P.getD i 1) t ≠ 0),
      SqEAlong (p.toSq s) e J :=
  @_root_.Risch.Analytic.A6e.sq_e_along
example : type_of% @sq_e_along = type_of% @_root_.Risch.Analytic.A6e.sq_e_along := rfl
#same_binders sq_e_along _root_.Risch.Analytic.A6e.sq_e_along

-- sq_e_formB (§29.3)
theorem sq_e_formB :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYkProblem) (hp : toXYk e = some p) (s : SqStored) (c : SqCert)
    (hc : checkIndep (p.toSq s).P c.indep && checkSrcQ (p.toSq s) && checkAllComps (p.toSq s) c = true)
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.sq p hp s (.integral c hc))))))
    {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J) (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ i < p.P.length, ∀ t ∈ J, AnalyticAt ℂ (lvlFn (p.P.getD i 1)) t ∧ lvlFn (p.P.getD i 1) t ≠ 0),
      SqRAlong (p.toSq s) e J c :=
  @_root_.Risch.Analytic.A6e.sq_e_formB
example : type_of% @sq_e_formB = type_of% @_root_.Risch.Analytic.A6e.sq_e_formB := rfl
#same_binders sq_e_formB _root_.Risch.Analytic.A6e.sq_e_formB

-- formRe_of_formB (§29.3)
theorem formRe_of_formB :
    ∀ {J : Set ℝ} {g V : ℂ → ℂ} {T : LTerms} {G : ℝ → ℝ} (hB : FormB J g V T)
    (hg : ∀ t ∈ J, g t = (G t : ℂ)),
      FormRe J G V T :=
  @_root_.Risch.Analytic.A6e.formRe_of_formB
example : type_of% @formRe_of_formB = type_of% @_root_.Risch.Analytic.A6e.formRe_of_formB := rfl
#same_binders formRe_of_formB _root_.Risch.Analytic.A6e.formRe_of_formB

-- sq_e_formRe (§29.3)
theorem sq_e_formRe :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYkProblem) (hp : toXYk e = some p) (s : SqStored) (c : SqCert)
    (hc : checkIndep (p.toSq s).P c.indep && checkSrcQ (p.toSq s) && checkAllComps (p.toSq s) c = true)
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.sq p hp s (.integral c hc))))))
    {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J) (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ i < p.P.length, ∀ t ∈ J, AnalyticAt ℂ (lvlFn (p.P.getD i 1)) t ∧ lvlFn (p.P.getD i 1) t ≠ 0),
      ∃ Y : ℕ → ℂ → ℂ, SqAlong (p.toSq s).P J Y ∧
      FormRe J (fun t => realValAt t e) (sqV (p.toSq s) c Y) (sqTerms (p.toSq s) c Y) :=
  @_root_.Risch.Analytic.A6e.sq_e_formRe
example : type_of% @sq_e_formRe = type_of% @_root_.Risch.Analytic.A6e.sq_e_formRe := rfl
#same_binders sq_e_formRe _root_.Risch.Analytic.A6e.sq_e_formRe

-- rAlong_re (§29.3)
theorem rAlong_re :
    ∀ {inp : HypInput} {e : Expr} {J : Set ℝ} {VT : (ℂ → ℂ) → (ℂ → ℂ) × LTerms}
    (h : RAlong inp e J VT),
      RAlongRe inp e J VT :=
  @_root_.Risch.Analytic.A6e.rAlong_re
example : type_of% @rAlong_re = type_of% @_root_.Risch.Analytic.A6e.rAlong_re := rfl
#same_binders rAlong_re _root_.Risch.Analytic.A6e.rAlong_re

-- hyp_e_formRe (§29.3)
theorem hyp_e_formRe :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (r : HypResult (nq.q.toHyp s)) (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hyp p hp nq hq s r))))
    {f : HypFull (nq.q.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (nq.q.toHyp s).P) t ∧ lvlFn (nq.q.toHyp s).P t ≠ 0),
      RAlongRe (nq.q.toHyp s) e J fun Y => (hypV f Y, hypTerms f) :=
  @_root_.Risch.Analytic.A6e.hyp_e_formRe
example : type_of% @hyp_e_formRe = type_of% @_root_.Risch.Analytic.A6e.hyp_e_formRe := rfl
#same_binders hyp_e_formRe _root_.Risch.Analytic.A6e.hyp_e_formRe

-- hypB_e_formRe (§29.3, by shape (A6e-RE's hypotheses))
theorem hypB_e_formRe :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (r : HypBResult (nq.q.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hypB p hp nq hq s r))))
    {f : HypBFull (nq.q.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (nq.q.toHyp s).P) t ∧ lvlFn (nq.q.toHyp s).P t ≠ 0),
      RAlongRe (nq.q.toHyp s) e J fun Y => (hypBV f Y, hypBTerms f Y) :=
  @_root_.Risch.Analytic.A6e.hypB_e_formRe
example : type_of% @hypB_e_formRe = type_of% @_root_.Risch.Analytic.A6e.hypB_e_formRe := rfl
#same_binders hypB_e_formRe _root_.Risch.Analytic.A6e.hypB_e_formRe

-- hypK_e_formRe (§29.3, by shape (A6e-RE's hypotheses))
theorem hypK_e_formRe :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (o : HypKOffer) (r : HypKResult (QF o.d) (nq.q.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hypK p hp nq hq s o r))))
    {f : HypKFull (QF o.d) (nq.q.toHyp s)} (hf : r.fullCert = some f) (σ : QF o.d →+* ℂ) {J : Set ℝ}
    (hJo : IsOpen J) (hJc : IsPreconnected J) (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (nq.q.toHyp s).P) t ∧ lvlFn (nq.q.toHyp s).P t ≠ 0),
      RAlongRe (nq.q.toHyp s) e J fun Y => (hypKV σ f Y, hypKTerms σ f Y) :=
  @_root_.Risch.Analytic.A6e.hypK_e_formRe
example : type_of% @hypK_e_formRe = type_of% @_root_.Risch.Analytic.A6e.hypK_e_formRe := rfl
#same_binders hypK_e_formRe _root_.Risch.Analytic.A6e.hypK_e_formRe

-- hyp_e_formRe_base (§29.3, by shape (A6e-RE's hypotheses))
theorem hyp_e_formRe_base :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored)
    (r : HypResult (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.base (.hyp p hp hk' hn s r))))))
    {f : HypFull (p.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (p.toHyp s).P) t ∧ lvlFn (p.toHyp s).P t ≠ 0),
      RAlongRe (p.toHyp s) e J fun Y => (hypV f Y, hypTerms f) :=
  @_root_.Risch.Analytic.A6e.hyp_e_formRe_base
example : type_of% @hyp_e_formRe_base = type_of% @_root_.Risch.Analytic.A6e.hyp_e_formRe_base := rfl
#same_binders hyp_e_formRe_base _root_.Risch.Analytic.A6e.hyp_e_formRe_base

-- hypB_e_formRe_base (§29.3, by shape (A6e-RE's hypotheses))
theorem hypB_e_formRe_base :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored)
    (r : HypBResult (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.hypB p hp hk' hn s r)))))
    {f : HypBFull (p.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (p.toHyp s).P) t ∧ lvlFn (p.toHyp s).P t ≠ 0),
      RAlongRe (p.toHyp s) e J fun Y => (hypBV f Y, hypBTerms f Y) :=
  @_root_.Risch.Analytic.A6e.hypB_e_formRe_base
example : type_of% @hypB_e_formRe_base = type_of% @_root_.Risch.Analytic.A6e.hypB_e_formRe_base := rfl
#same_binders hypB_e_formRe_base _root_.Risch.Analytic.A6e.hypB_e_formRe_base

-- hypK_e_formRe_base (§29.3, by shape (A6e-RE's hypotheses))
theorem hypK_e_formRe_base :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored) (o : HypKOffer)
    (r : HypKResult (QF o.d) (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.hypK p hp hk' hn s o r)))))
    {f : HypKFull (QF o.d) (p.toHyp s)} (hf : r.fullCert = some f) (σ : QF o.d →+* ℂ) {J : Set ℝ}
    (hJo : IsOpen J) (hJc : IsPreconnected J) (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (p.toHyp s).P) t ∧ lvlFn (p.toHyp s).P t ≠ 0),
      RAlongRe (p.toHyp s) e J fun Y => (hypKV σ f Y, hypKTerms σ f Y) :=
  @_root_.Risch.Analytic.A6e.hypK_e_formRe_base
example : type_of% @hypK_e_formRe_base = type_of% @_root_.Risch.Analytic.A6e.hypK_e_formRe_base := rfl
#same_binders hypK_e_formRe_base _root_.Risch.Analytic.A6e.hypK_e_formRe_base

end Adr69CheckSq

/-! ## ADR 0069 §31: g0k (signed off §31.10; G0K-X amended with `checkSrcK`, §31.11) -/

namespace Adr69CheckG0K

open Polynomial Filter Topology
open scoped Differential
open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route
  Risch.G0 Risch.Sqrt Risch.Interval Risch.Analytic.Tau Risch.HypK Risch.G0K Risch.Trig Risch.Analytic.A6e
  Risch.G0F.Route Risch.GCRoute

-- D-GA … D-GE (§31.2, pinned by their bodies)
example (n : ℕ) (P : Lvl 0) (J : Set ℝ) (Y : ℂ → ℂ) :
    PowAlong n P J Y = ∀ t ∈ J, AnalyticAt ℂ Y t ∧ ∀ᶠ z in 𝓝 (t : ℂ), Y z ^ n = lvlFn P z := rfl
example {k : Type} [Field k] [DecidableEq k] [CharZero k] (inp : G0KInput k) (Y : ℂ → ℂ) (z : ℂ) :
    g0kSrcFn inp Y z = inp.src.f.eval z (Y z) (fun _ => 0) := rfl
example {k : Type} [Field k] [DecidableEq k] [CharZero k] (σ : k →+* ℂ) (inp : G0KInput k) (Y : ℂ → ℂ) (z : ℂ) :
    g0kTau σ inp Y z = (inp.coord.zipIdx.map fun p => lvlKFn σ p.1 z * Y z ^ p.2).sum := rfl
example {k : Type} [Field k] [DecidableEq k] [CharZero k] (σ : k →+* ℂ) (inp : G0KInput k) (ic : IntegralCert k)
    (Y : ℂ → ℂ) (z : ℂ) : g0kV σ inp ic Y z = lvlKFn σ (ofRatFnK ic.v) (g0kTau σ inp Y z) := rfl
example {k : Type} [Field k] [DecidableEq k] [CharZero k] (σ : k →+* ℂ) (inp : G0KInput k) (ic : IntegralCert k)
    (Y : ℂ → ℂ) : g0kTerms σ inp ic Y = ic.logs.map fun cG => (σ cG.1, fun z => lvlKFn σ (ofPolyK cG.2) (g0kTau σ inp Y z)) :=
  rfl
example {k : Type} [Field k] [DecidableEq k] [CharZero k] (σ : k →+* ℂ) (inp : G0KInput k) (e : Expr) : SibG0K σ inp e = (
  ∀ {L : Type} [Field L] [Differential L] [Algebra ℂ L], (∀ c : ℂ, (algebraMap ℂ L c)′ = 0) →
    (∀ y : L, y′ = 0 → y ∈ (algebraMap ℂ L).range) → ∀ (S : ExpLog L) (X : L), X′ = 1 →
    IntermediateField.adjoin ℂ (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ → e.Defined S X →
    ∃ (K : IntermediateField ℂ L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : OrigRealizationK inp ℂ K, ((R.ev (LvlK.x 0) : K) : L) = X ∧
        ((R.srcVal inp.src.f : K) : L) = e.eval S X ∧ ∀ c : k, ((R.ρ (LvlK.const c) : K) : L) = algebraMap ℂ L (σ c)) :=
  rfl
example {k : Type} [Field k] [DecidableEq k] [CharZero k] (inp : G0KInput k) (e : Expr) (J : Set ℝ) :
    G0KEAlong inp e J = (∃ Y : ℂ → ℂ, PowAlong inp.n inp.a J Y ∧ ∀ t ∈ J, AnalyticAt ℂ (cval (toK e)) t ∧
      g0kSrcFn inp Y =ᶠ[𝓝[≠] (t : ℂ)] cval (toK e) ∧ cval (toK e) t = (realValAt t e : ℂ)) := rfl

-- g0k_hnz (§31.3)
theorem g0k_hnz :
    ∀ {k : Type} [Field k] [DecidableEq k] [CharZero k] [Algebra.IsAlgebraic ℚ k] {inp : G0KInput k}
    {w : G0KWitness k} (hc : checkParamK inp w = true) {ic : IntegralCert k}
    (hi : checkIntegral (show Frac k from gOfK inp w).1 ic = true) (σ : k →+* ℂ) {t : ℂ} {Y : ℂ → ℂ}
    (hY : AnalyticAt ℂ Y t ∧ ∀ᶠ z in 𝓝 t, Y z ^ inp.n = lvlFn inp.a z),
      ∀ cu ∈ g0kTerms σ inp ic Y, MeromorphicAt cu.2 t ∧ ∃ᶠ w in 𝓝[≠] t, cu.2 w ≠ 0 :=
  @_root_.Risch.Analytic.A6e.g0k_hnz
example : type_of% @g0k_hnz = type_of% @_root_.Risch.Analytic.A6e.g0k_hnz := rfl
#same_binders g0k_hnz _root_.Risch.Analytic.A6e.g0k_hnz

-- g0k_along (§31.3)
theorem g0k_along :
    ∀ {k : Type} [Field k] [DecidableEq k] [CharZero k] [Algebra.IsAlgebraic ℚ k] {inp : G0KInput k}
    {w : G0KWitness k} (hc : checkParamK inp w = true) (hs : checkSrcK inp w = true) {ic : IntegralCert k}
    (hi : checkIntegral (show Frac k from gOfK inp w).1 ic = true) (σ : k →+* ℂ) {J : Set ℝ} (hJo : IsOpen J)
    (hJc : IsPreconnected J) {Y : ℂ → ℂ} (hY : PowAlong inp.n inp.a J Y)
    (hsrc : ∀ t ∈ J, AnalyticAt ℂ (g0kSrcFn inp Y) t),
      FormB J (g0kSrcFn inp Y) (g0kV σ inp ic Y) (g0kTerms σ inp ic Y) :=
  @_root_.Risch.Analytic.A6e.g0k_along
example : type_of% @g0k_along = type_of% @_root_.Risch.Analytic.A6e.g0k_along := rfl
#same_binders g0k_along _root_.Risch.Analytic.A6e.g0k_along

-- g0k_bridge_evX (§31.3, amended §31.11)
theorem g0k_bridge_evX :
    ∀ {e : Expr} {p : XYProblem} (hp : toXY e = some p) (hk : p.kind = .g0) (o : G0KOffer)
    {w : G0KWitness (QF o.d)} (hc : checkParamK (p.toG0K o.s) w = true) (hs : checkSrcK (p.toG0K o.s) w = true)
    (σ : QF o.d →+* ℂ), SibG0K σ (p.toG0K o.s) e :=
  @_root_.Risch.Analytic.A6e.g0k_bridge_evX
example : type_of% @g0k_bridge_evX = type_of% @_root_.Risch.Analytic.A6e.g0k_bridge_evX := rfl
#same_binders g0k_bridge_evX _root_.Risch.Analytic.A6e.g0k_bridge_evX

-- g0k_e_along (§31.3)
theorem g0k_e_along :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk : p.kind = .g0) (o : G0KOffer)
    (w : G0KWitness (QF o.d)) (hc : checkParamK (p.toG0K o.s) w = true) (hs : checkSrcK (p.toG0K o.s) w = true)
    (ic : IntegralCert (QF o.d)) (hi : checkIntegral (show Frac (QF o.d) from gOfK (p.toG0K o.s) w).1 ic = true)
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.g0k p hp hk o (.integral w hc hs ic hi))))))
    {J : Set ℝ} (hJc : IsPreconnected J) (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn p.a) t ∧ lvlFn p.a t ≠ 0),
      G0KEAlong (p.toG0K o.s) e J :=
  @_root_.Risch.Analytic.A6e.g0k_e_along
example : type_of% @g0k_e_along = type_of% @_root_.Risch.Analytic.A6e.g0k_e_along := rfl
#same_binders g0k_e_along _root_.Risch.Analytic.A6e.g0k_e_along

-- g0k_e_real_pos (§31.3)
theorem g0k_e_real_pos :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk : p.kind = .g0) (o : G0KOffer)
    (w : G0KWitness (QF o.d)) (hc : checkParamK (p.toG0K o.s) w = true) (hs : checkSrcK (p.toG0K o.s) w = true)
    (ic : IntegralCert (QF o.d)) (hi : checkIntegral (show Frac (QF o.d) from gOfK (p.toG0K o.s) w).1 ic = true)
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.g0k p hp hk o (.integral w hc hs ic hi))))))
    (hd : 0 < o.d) (σ : QF o.d →+* ℂ) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn p.a) t ∧ lvlFn p.a t ≠ 0),
    ∃ Y : ℂ → ℂ, PowAlong p.n p.a J Y ∧ (∀ t ∈ J, cval (toK e) t = (realValAt t e : ℂ)) ∧
      FormB J (cval (toK e)) (g0kV σ (p.toG0K o.s) ic Y) (g0kTerms σ (p.toG0K o.s) ic Y) ∧
      ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (realValAt t e) t) ∧ ∃ C : ℝ,
        ∀ t ∈ J \ exclLF (g0kV σ (p.toG0K o.s) ic Y) (g0kTerms σ (p.toG0K o.s) ic Y) J,
          F t = (g0kV σ (p.toG0K o.s) ic Y t).re +
            ((g0kTerms σ (p.toG0K o.s) ic Y).map fun cu => cu.1.re * Real.log ‖cu.2 t‖).sum + C :=
  @_root_.Risch.Analytic.A6e.g0k_e_real_pos
example : type_of% @g0k_e_real_pos = type_of% @_root_.Risch.Analytic.A6e.g0k_e_real_pos := rfl
#same_binders g0k_e_real_pos _root_.Risch.Analytic.A6e.g0k_e_real_pos

-- g0k_e_formRe_neg (§31.3)
theorem g0k_e_formRe_neg :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk : p.kind = .g0) (o : G0KOffer)
    (w : G0KWitness (QF o.d)) (hc : checkParamK (p.toG0K o.s) w = true) (hs : checkSrcK (p.toG0K o.s) w = true)
    (ic : IntegralCert (QF o.d)) (hi : checkIntegral (show Frac (QF o.d) from gOfK (p.toG0K o.s) w).1 ic = true)
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.g0k p hp hk o (.integral w hc hs ic hi))))))
    (hd : o.d < 0) (σ : QF o.d →+* ℂ) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn p.a) t ∧ lvlFn p.a t ≠ 0),
    ∃ Y : ℂ → ℂ, PowAlong p.n p.a J Y ∧ (∀ t ∈ J, cval (toK e) t = (realValAt t e : ℂ)) ∧
      FormB J (cval (toK e)) (g0kV σ (p.toG0K o.s) ic Y) (g0kTerms σ (p.toG0K o.s) ic Y) ∧
      FormRe J (fun t => realValAt t e) (g0kV σ (p.toG0K o.s) ic Y) (g0kTerms σ (p.toG0K o.s) ic Y) :=
  @_root_.Risch.Analytic.A6e.g0k_e_formRe_neg
example : type_of% @g0k_e_formRe_neg = type_of% @_root_.Risch.Analytic.A6e.g0k_e_formRe_neg := rfl
#same_binders g0k_e_formRe_neg _root_.Risch.Analytic.A6e.g0k_e_formRe_neg

end Adr69CheckG0K
