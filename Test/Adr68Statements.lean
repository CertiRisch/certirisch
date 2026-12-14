import Risch.Analytic.Coverage

/-!
# ADR 0068's signed-off statements (stage AC-1), machine-checked against the repository

The statements of ADR 0068 stage AC-1 (signed off by the lead 2026-12-14, with D-RF `ratFnC` and D-EO
`ElementaryOn`, on the condition of positive controls for D-EO, pinned here: `elementaryOn_inv`,
`elementaryOn_arctan`, `elementaryOn_sqrt`; the negative control `gaussian_not_elementaryOn`). **Body pins** for D-EO `ElementaryOn`, D-RF `ratFnC` and its helper
`polyQ`. Each statement copy is the library text in `∀`-form, proved by the repository theorem of the same name,
plus `type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as ADR 0050's check; the binder kinds
of a `∀`-type are those of the signature). Negative controls, and the check that the path tests' statements are in
`Test/Adr68.lean`: `scripts/test_adr68_statements.py`. Docstrings are not compared. Generated from the library by
`~/scratch/adr68/gen/gen_stmts.py` (copied in `notes/research/analytic-model/adr68/`).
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

set_option linter.unusedVariables false

noncomputable section

namespace Adr68Check

open Risch Risch.Analytic Risch.Build Risch.Route Risch.G0F.Route Risch.GCRoute Risch.Trig Risch.Interval
  Risch.M2I Risch.AlgC Risch.AlgC.M2 Risch.Analytic.A8 Risch.Analytic.A5b Risch.Analytic.AC1 Polynomial
  Filter Topology
open scoped Differential Risch

-- D-EO: `ElementaryOn`
example (J : Set ℝ) (F : ℂ → ℂ) :
    ElementaryOn J F = ∀ s ∈ J, ∃ h : AnalyticAt ℂ F s, IsElementaryGerm (s : ℂ) (mk (s : ℂ) F h.meromorphicAt) := rfl
-- D-RF: `ratFnC`, `polyQ`
example (p : RatFn ℚ) (z : ℂ) : ratFnC p z = polyQ p.toRatFunc.num z / polyQ p.toRatFunc.denom z := rfl
example (p : ℚ[X]) (z : ℂ) : polyQ p z = (p.map (algebraMap ℚ ℂ)).eval z := rfl

-- not_elementaryOn_of_germ
theorem not_elementaryOn_of_germ :
    ∀ {J : Set ℝ} {f : ℂ → ℂ} {s : ℝ} (hs : s ∈ J) (hf : AnalyticAt ℂ f s)
    (hno : ¬ ∃ g : M (s : ℂ), IsElementaryGerm (s : ℂ) g ∧ g′ = mk (s : ℂ) f hf.meromorphicAt),
    ¬ ∃ F : ℂ → ℂ, ElementaryOn J F ∧ ∀ t ∈ J, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = f z :=
  @_root_.Risch.Analytic.AC1.not_elementaryOn_of_germ
example : type_of% @not_elementaryOn_of_germ = type_of% @_root_.Risch.Analytic.AC1.not_elementaryOn_of_germ := rfl
#same_binders not_elementaryOn_of_germ _root_.Risch.Analytic.AC1.not_elementaryOn_of_germ

-- elementaryOn_inv
theorem elementaryOn_inv :
    ∃ F : ℂ → ℂ, ElementaryOn (Set.Ioo 0 1) F ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = z⁻¹ :=
  @_root_.Risch.Analytic.AC1.elementaryOn_inv
example : type_of% @elementaryOn_inv = type_of% @_root_.Risch.Analytic.AC1.elementaryOn_inv := rfl
#same_binders elementaryOn_inv _root_.Risch.Analytic.AC1.elementaryOn_inv

-- elementaryOn_arctan
theorem elementaryOn_arctan :
    ∃ F : ℂ → ℂ, ElementaryOn Set.univ F ∧
      ∀ t ∈ (Set.univ : Set ℝ), ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = 1 / (1 + z ^ 2) :=
  @_root_.Risch.Analytic.AC1.elementaryOn_arctan
example : type_of% @elementaryOn_arctan = type_of% @_root_.Risch.Analytic.AC1.elementaryOn_arctan := rfl
#same_binders elementaryOn_arctan _root_.Risch.Analytic.AC1.elementaryOn_arctan

-- elementaryOn_sqrt
theorem elementaryOn_sqrt :
    ∃ F : ℂ → ℂ, ElementaryOn Set.univ F ∧
      ∀ t ∈ (Set.univ : Set ℝ), ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = z / sqrtF z :=
  @_root_.Risch.Analytic.AC1.elementaryOn_sqrt
example : type_of% @elementaryOn_sqrt = type_of% @_root_.Risch.Analytic.AC1.elementaryOn_sqrt := rfl
#same_binders elementaryOn_sqrt _root_.Risch.Analytic.AC1.elementaryOn_sqrt

-- notElementary_germ_of_generated
theorem notElementary_germ_of_generated :
    ∀ (e : Expr)
    (hall : ∀ (L C : Type) [Field L] [Differential L] [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]
      [CharZero L] (S : ExpLog L) (X : L), (∀ c : C, (algebraMap C L c)′ = 0) →
      (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) → X′ = 1 →
      IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ →
      e.Defined S X → ¬ HasElementaryIntegralAnyConstants L (e.eval S X))
    (z₀ : ℂ) (S : ExpLog (M z₀)) (hdef : e.Defined S (X z₀)),
    ¬ ∃ g : M z₀, IsElementaryGerm z₀ g ∧ g′ = e.eval S (X z₀) :=
  @_root_.Risch.Analytic.AC1.notElementary_germ_of_generated
example : type_of% @notElementary_germ_of_generated = type_of% @_root_.Risch.Analytic.AC1.notElementary_germ_of_generated := rfl
#same_binders notElementary_germ_of_generated _root_.Risch.Analytic.AC1.notElementary_germ_of_generated

-- notElementary_real_of_generated
theorem notElementary_real_of_generated :
    ∀ (e : Expr)
    (hall : ∀ (L C : Type) [Field L] [Differential L] [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]
      [CharZero L] (S : ExpLog L) (X : L), (∀ c : C, (algebraMap C L c)′ = 0) →
      (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) → X′ = 1 →
      IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ →
      e.Defined S X → ¬ HasElementaryIntegralAnyConstants L (e.eval S X))
    (r : ℝ) (hcond : ∀ cd ∈ e.conditions, cd.RealHoldsAt r),
    (∃ F : ℂ → ℂ, AnalyticAt ℂ F r ∧ ∀ᶠ t : ℝ in 𝓝 r, F t = (realValAt t e : ℂ)) ∧
    ∀ (F : ℂ → ℂ) (hF : AnalyticAt ℂ F r), (∀ᶠ t : ℝ in 𝓝 r, F t = (realValAt t e : ℂ)) →
      ¬ ∃ g : M (r : ℂ), IsElementaryGerm (r : ℂ) g ∧ g′ = mk (r : ℂ) F hF.meromorphicAt :=
  @_root_.Risch.Analytic.AC1.notElementary_real_of_generated
example : type_of% @notElementary_real_of_generated = type_of% @_root_.Risch.Analytic.AC1.notElementary_real_of_generated := rfl
#same_binders notElementary_real_of_generated _root_.Risch.Analytic.AC1.notElementary_real_of_generated

-- routeExpr6_notElementary_germ
theorem routeExpr6_notElementary_germ :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC)
    (e : Expr) (hv : (routeExpr6 pr pr2 prF prG e).verdict = some false)
    (z₀ : ℂ) (S : ExpLog (M z₀)) (hdef : e.Defined S (X z₀)),
    ¬ ∃ g : M z₀, IsElementaryGerm z₀ g ∧ g′ = e.eval S (X z₀) :=
  @_root_.Risch.Analytic.AC1.routeExpr6_notElementary_germ
example : type_of% @routeExpr6_notElementary_germ = type_of% @_root_.Risch.Analytic.AC1.routeExpr6_notElementary_germ := rfl
#same_binders routeExpr6_notElementary_germ _root_.Risch.Analytic.AC1.routeExpr6_notElementary_germ

-- routeExpr6_notElementary_real
theorem routeExpr6_notElementary_real :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC)
    (e : Expr) (hv : (routeExpr6 pr pr2 prF prG e).verdict = some false) (r : ℝ)
    (hcond : ∀ cd ∈ e.conditions, cd.RealHoldsAt r),
    (∃ F : ℂ → ℂ, AnalyticAt ℂ F r ∧ ∀ᶠ t : ℝ in 𝓝 r, F t = (realValAt t e : ℂ)) ∧
    ∀ (F : ℂ → ℂ) (hF : AnalyticAt ℂ F r), (∀ᶠ t : ℝ in 𝓝 r, F t = (realValAt t e : ℂ)) →
      ¬ ∃ g : M (r : ℂ), IsElementaryGerm (r : ℂ) g ∧ g′ = mk (r : ℂ) F hF.meromorphicAt :=
  @_root_.Risch.Analytic.AC1.routeExpr6_notElementary_real
example : type_of% @routeExpr6_notElementary_real = type_of% @_root_.Risch.Analytic.AC1.routeExpr6_notElementary_real := rfl
#same_binders routeExpr6_notElementary_real _root_.Risch.Analytic.AC1.routeExpr6_notElementary_real

-- routeExpr5_notElementary_germ
theorem routeExpr5_notElementary_germ :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF)
    (e : Expr) (hv : (routeExpr5 pr pr2 prF e).verdict = some false)
    (z₀ : ℂ) (S : ExpLog (M z₀)) (hdef : e.Defined S (X z₀)),
    ¬ ∃ g : M z₀, IsElementaryGerm z₀ g ∧ g′ = e.eval S (X z₀) :=
  @_root_.Risch.Analytic.AC1.routeExpr5_notElementary_germ
example : type_of% @routeExpr5_notElementary_germ = type_of% @_root_.Risch.Analytic.AC1.routeExpr5_notElementary_germ := rfl
#same_binders routeExpr5_notElementary_germ _root_.Risch.Analytic.AC1.routeExpr5_notElementary_germ

-- routeExpr4_notElementary_germ
theorem routeExpr4_notElementary_germ :
    ∀ (pr : Producers) (pr2 : Producers2)
    (e : Expr) (hv : (routeExpr4 pr pr2 e).verdict = some false)
    (z₀ : ℂ) (S : ExpLog (M z₀)) (hdef : e.Defined S (X z₀)),
    ¬ ∃ g : M z₀, IsElementaryGerm z₀ g ∧ g′ = e.eval S (X z₀) :=
  @_root_.Risch.Analytic.AC1.routeExpr4_notElementary_germ
example : type_of% @routeExpr4_notElementary_germ = type_of% @_root_.Risch.Analytic.AC1.routeExpr4_notElementary_germ := rfl
#same_binders routeExpr4_notElementary_germ _root_.Risch.Analytic.AC1.routeExpr4_notElementary_germ

-- routeExpr3_notElementary_germ
theorem routeExpr3_notElementary_germ :
    ∀ (pr : Producers) (pr2 : Producers2)
    (e : Expr) (hv : (routeExpr3 pr pr2 e).verdict = some false)
    (z₀ : ℂ) (S : ExpLog (M z₀)) (hdef : e.Defined S (X z₀)),
    ¬ ∃ g : M z₀, IsElementaryGerm z₀ g ∧ g′ = e.eval S (X z₀) :=
  @_root_.Risch.Analytic.AC1.routeExpr3_notElementary_germ
example : type_of% @routeExpr3_notElementary_germ = type_of% @_root_.Risch.Analytic.AC1.routeExpr3_notElementary_germ := rfl
#same_binders routeExpr3_notElementary_germ _root_.Risch.Analytic.AC1.routeExpr3_notElementary_germ

-- routeExpr2_notElementary_germ
theorem routeExpr2_notElementary_germ :
    ∀ (pr : Producers) (pr2 : Producers2)
    (e : Expr) (hv : (routeExpr2 pr pr2 e).verdict = some false)
    (z₀ : ℂ) (S : ExpLog (M z₀)) (hdef : e.Defined S (X z₀)),
    ¬ ∃ g : M z₀, IsElementaryGerm z₀ g ∧ g′ = e.eval S (X z₀) :=
  @_root_.Risch.Analytic.AC1.routeExpr2_notElementary_germ
example : type_of% @routeExpr2_notElementary_germ = type_of% @_root_.Risch.Analytic.AC1.routeExpr2_notElementary_germ := rfl
#same_binders routeExpr2_notElementary_germ _root_.Risch.Analytic.AC1.routeExpr2_notElementary_germ

-- routeExpr_notElementary_germ
theorem routeExpr_notElementary_germ :
    ∀ (pr : Producers)
    (e : Expr) (hv : (routeExpr pr e).verdict = some false)
    (z₀ : ℂ) (S : ExpLog (M z₀)) (hdef : e.Defined S (X z₀)),
    ¬ ∃ g : M z₀, IsElementaryGerm z₀ g ∧ g′ = e.eval S (X z₀) :=
  @_root_.Risch.Analytic.AC1.routeExpr_notElementary_germ
example : type_of% @routeExpr_notElementary_germ = type_of% @_root_.Risch.Analytic.AC1.routeExpr_notElementary_germ := rfl
#same_binders routeExpr_notElementary_germ _root_.Risch.Analytic.AC1.routeExpr_notElementary_germ

-- risch_integral_germ
theorem risch_integral_germ :
    ∀ {n : ℕ} (T : Tower n) (f : Lvl n) (c : TowerIntegralCert T f)
    (hc : checkTowerIntegral T f c = true) (hr : risch T f = .integral c hc)
    (z₀ : ℂ) (ρ : Lvl n →+* M z₀) (hρ : ∀ a, ρ (T.D a) = (ρ a)′)
    (ℓ : Lvl n → M z₀) (ρr : RootSumX n → ℂ → M z₀)
    (hℓ : LogBranches z₀ ρ c ℓ) (hρr : RootBranches z₀ ρ c ρr),
    (antiGerm z₀ ρ c ℓ ρr)′ = ρ f :=
  @_root_.Risch.Analytic.AC1.risch_integral_germ
example : type_of% @risch_integral_germ = type_of% @_root_.Risch.Analytic.AC1.risch_integral_germ := rfl
#same_binders risch_integral_germ _root_.Risch.Analytic.AC1.risch_integral_germ

-- integrateK_germ
theorem integrateK_germ :
    ∀ (e G : ExprK QI) (c : RepCertK) (o : RepOutK QI)
    (hrep : repOfK (ExprK.add e G) c = .ok o)
    (hid : ∃ ve vG, o.get ((ExprK.add e G).subterms.idxOf e) = some ve ∧
      o.get ((ExprK.add e G).subterms.idxOf G) = some vG ∧ o.T.D vG = ve)
    (h : integrateK e G = .integral c o hrep hid) (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀)
    (hk : KHypsK (ExprK.add e G) z₀ L D),
    ∃ (he : AnalyticAt ℂ (cvalL L e) z₀) (hG : AnalyticAt ℂ (cvalL L G) z₀),
      (mk z₀ (cvalL L G) hG.meromorphicAt)′ = mk z₀ (cvalL L e) he.meromorphicAt :=
  @_root_.Risch.Analytic.AC1.integrateK_germ
example : type_of% @integrateK_germ = type_of% @_root_.Risch.Analytic.AC1.integrateK_germ := rfl
#same_binders integrateK_germ _root_.Risch.Analytic.AC1.integrateK_germ

-- integrateRational_germ
theorem integrateRational_germ :
    ∀ (z₀ : ℂ) (f : RatFn ℚ) (c : IntegralCert ℚ) (h : integrateRational f = .integral c)
    (hpole : (f.toRatFunc.denom.map (algebraMap ℚ ℂ)).eval z₀ ≠ 0)
    (ℓ : Polynomial ℚ → M z₀)
    (hℓ : ∀ aG ∈ c.logs, ℓ aG.2.toPoly ∈ AnG z₀ ∧
      expAn z₀ (ℓ aG.2.toPoly) = (aG.2.toPoly.map (algebraMap ℚ ℂ)).eval₂ (algebraMap ℂ (M z₀)) (X z₀)),
    ∃ hf : AnalyticAt ℂ (ratFnC f) z₀,
      (mk z₀ (ratFnC c.v) (ratFnC_mero c.v z₀) + (c.logs.map fun aG => (aG.1 : M z₀) * ℓ aG.2.toPoly).sum)′ =
        mk z₀ (ratFnC f) hf.meromorphicAt :=
  @_root_.Risch.Analytic.AC1.integrateRational_germ
example : type_of% @integrateRational_germ = type_of% @_root_.Risch.Analytic.AC1.integrateRational_germ := rfl
#same_binders integrateRational_germ _root_.Risch.Analytic.AC1.integrateRational_germ

-- integrateRational_real
theorem integrateRational_real :
    ∀ (f : RatFn ℚ) (c : IntegralCert ℚ) (h : integrateRational f = .integral c)
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hpole : ∀ t ∈ J, (f.toRatFunc.denom.map (algebraMap ℚ ℝ)).eval t ≠ 0),
    let Z := {t ∈ J | ∃ aG ∈ c.logs, (aG.2.toPoly.map (algebraMap ℚ ℝ)).eval t = 0}
    Z.Finite ∧ ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (ratFnC f t).re t) ∧ ∃ C : ℝ, ∀ t ∈ J \ Z,
      F t = (ratFnC c.v t).re +
        (c.logs.map fun aG => (aG.1 : ℝ) * Real.log |(aG.2.toPoly.map (algebraMap ℚ ℝ)).eval t|).sum + C :=
  @_root_.Risch.Analytic.AC1.integrateRational_real
example : type_of% @integrateRational_real = type_of% @_root_.Risch.Analytic.AC1.integrateRational_real := rfl
#same_binders integrateRational_real _root_.Risch.Analytic.AC1.integrateRational_real

-- integrateExpr_notElementary_on
theorem integrateExpr_notElementary_on :
    ∀ (e : Expr) (c : RepCert) (o : RepOut) (h : repOf e c = .ok o)
    (hr : integrateExpr e = .ran c o h .notElementary) {J : Set ℝ} {s : ℝ} (hs : s ∈ J)
    (hcond : ∀ cd ∈ e.conditions, cd.RealHoldsAt s) (f : ℂ → ℂ) (hf : AnalyticAt ℂ f s)
    (hfe : ∀ᶠ t : ℝ in 𝓝 s, f t = (realValAt t e : ℂ)),
    ¬ ∃ F : ℂ → ℂ, ElementaryOn J F ∧ ∀ t ∈ J, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = f z :=
  @_root_.Risch.Analytic.AC1.integrateExpr_notElementary_on
example : type_of% @integrateExpr_notElementary_on = type_of% @_root_.Risch.Analytic.AC1.integrateExpr_notElementary_on := rfl
#same_binders integrateExpr_notElementary_on _root_.Risch.Analytic.AC1.integrateExpr_notElementary_on

-- routeTrig3_notElementary_on
theorem routeTrig3_notElementary_on :
    ∀ (pr : Producers) (pr2 : Producers2) (e : ExprK QI)
    (hv : (routeTrig3 pr pr2 e).verdict = some false) {J : Set ℝ} {s : ℝ} (hs : s ∈ J)
    (hlog : ∀ a, ExprK.log a ∈ e.subterms → (∀ᶠ t : ℝ in 𝓝 s, (cval a t).im = 0) ∧ 0 < (cval a s).re)
    (hnz : ∀ a, ExprK.Cond.nonzero a ∈ e.conditions → cval a s ≠ 0),
    ¬ ∃ F : ℂ → ℂ, ElementaryOn J F ∧ ∀ t ∈ J, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = cval e z :=
  @_root_.Risch.Analytic.AC1.routeTrig3_notElementary_on
example : type_of% @routeTrig3_notElementary_on = type_of% @_root_.Risch.Analytic.AC1.routeTrig3_notElementary_on := rfl
#same_binders routeTrig3_notElementary_on _root_.Risch.Analytic.AC1.routeTrig3_notElementary_on

-- routeExpr6_notElementary_on
theorem routeExpr6_notElementary_on :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC)
    (e : Expr) (hv : (routeExpr6 pr pr2 prF prG e).verdict = some false) {J : Set ℝ} {s : ℝ} (hs : s ∈ J)
    (hcond : ∀ cd ∈ e.conditions, cd.RealHoldsAt s) (f : ℂ → ℂ) (hf : AnalyticAt ℂ f s)
    (hfe : ∀ᶠ t : ℝ in 𝓝 s, f t = (realValAt t e : ℂ)),
    ¬ ∃ F : ℂ → ℂ, ElementaryOn J F ∧ ∀ t ∈ J, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = f z :=
  @_root_.Risch.Analytic.AC1.routeExpr6_notElementary_on
example : type_of% @routeExpr6_notElementary_on = type_of% @_root_.Risch.Analytic.AC1.routeExpr6_notElementary_on := rfl
#same_binders routeExpr6_notElementary_on _root_.Risch.Analytic.AC1.routeExpr6_notElementary_on

-- risch_notElementary_on
theorem risch_notElementary_on :
    ∀ {n : ℕ} (T : Tower n) (f : Lvl n) (hr : risch T f = .notElementary)
    {J : Set ℝ} {s : ℝ} (hs : s ∈ J) (ρ : Lvl n →+* M (s : ℂ)) (hρ : ∀ a, ρ (T.D a) = (ρ a)′)
    (fC : ℂ → ℂ) (hf : AnalyticAt ℂ fC s) (hρf : ρ f = mk (s : ℂ) fC hf.meromorphicAt),
    ¬ ∃ F : ℂ → ℂ, ElementaryOn J F ∧ ∀ t ∈ J, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = fC z :=
  @_root_.Risch.Analytic.AC1.risch_notElementary_on
example : type_of% @risch_notElementary_on = type_of% @_root_.Risch.Analytic.AC1.risch_notElementary_on := rfl
#same_binders risch_notElementary_on _root_.Risch.Analytic.AC1.risch_notElementary_on

-- algC_notElementary_on
theorem algC_notElementary_on :
    ∀ {inp : AlgInput} {J : Set ℝ} {s : ℝ} (hs : s ∈ J) {Y : M (s : ℂ)}
    (hY : CurveBranch (s : ℂ) inp Y) (hG : GermHolds hY (.notElementary : AlgResult2 inp))
    (fC : ℂ → ℂ) (hf : AnalyticAt ℂ fC s) (hgf : gGerm hY = mk (s : ℂ) fC hf.meromorphicAt),
    ¬ ∃ F : ℂ → ℂ, ElementaryOn J F ∧ ∀ t ∈ J, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = fC z :=
  @_root_.Risch.Analytic.AC1.algC_notElementary_on
example : type_of% @algC_notElementary_on = type_of% @_root_.Risch.Analytic.AC1.algC_notElementary_on := rfl
#same_binders algC_notElementary_on _root_.Risch.Analytic.AC1.algC_notElementary_on

-- gaussian_not_elementaryOn
theorem gaussian_not_elementaryOn :
    ∀ (hg : risch Tg37 (Lvl.t 0) = .notElementary),
    ¬ ∃ F : ℂ → ℂ, ElementaryOn Set.univ F ∧
      ∀ t ∈ (Set.univ : Set ℝ), ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = Complex.exp (-z ^ 2) :=
  @_root_.Risch.Analytic.AC1.gaussian_not_elementaryOn
example : type_of% @gaussian_not_elementaryOn = type_of% @_root_.Risch.Analytic.AC1.gaussian_not_elementaryOn := rfl
#same_binders gaussian_not_elementaryOn _root_.Risch.Analytic.AC1.gaussian_not_elementaryOn


end Adr68Check
