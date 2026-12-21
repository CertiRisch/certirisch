import Risch.Analytic.Coverage2b
import Risch.Analytic.Coverage2P
import Risch.Analytic.Coverage4
import Risch.Analytic.Coverage4b
import Risch.Analytic.Coverage4c
import Risch.Analytic.Coverage4d
import Risch.Analytic.Coverage3c
import Risch.Analytic.Endpoint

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

**Stage AC-2** (signed off 2026-12-14, §10.7; namespace `Adr68Check2`): body pins for D-YJ `branchFn`, D-EF
`kxFn`/`evalFn`/`gFn`, D-CL `ContLogAlg`, D-AF `algAntiFn`, D-ZA `exclAlg`, D-ΛA `algJumpLattice`, D-LF `logFormGerm`
(with `LogBranchesK`, `logFormVal`) and the route fills (`certTerms`, `g0xValue`, `g0xTerms`, `gcTerms`, `g0kTerms`
with `g0kCoef`'s specification, `sqValue`, `sqTerms`, two `compTerms` cases); copies of AC-2c
`integrateRational_real_all`, AC-2a-S `algAnti_interval`, AC-2a-E `algLogs_exist`, AC-2a-M `interval_M1`..
`interval_M4_S3`, AC-2b-L `logFormGerm_deriv` and the eight AC-2b-k route statements.

**Stage AC-3** (signed off 2026-12-14, §13.6; namespace `Adr68Check3`): body pins for D-US `UnitScales`, D-RC
`ResultE.certs` (with `AnsUnitScales`), D-NE `ResultE.isNotEl`, D-AGK `antiGermK` (with `rootsCK`, `rootArgK`,
`LogBrK`, `RootBrK`), `RealizesK`, `CertGerm`, D-IG `ResultE.IntGerm` (its `ranGen` case) and D-GK `realFormK`;
copies of AC-3a-S/C/U/I/N1, AC-3b-S/U/I and AC-3c-S.

**Stage AC-2a-P** (signed off 2026-12-15, §15; namespace `Adr68Check2P`; no new definitions): copies of AC-2a-P-S
`algAnti_along`, AC-2a-P-E `algLogs_exist_along`, AC-2a-P-M `interval_M4_along` and AC-2a-P-C `interval_M4_sep`.

**Stage AC-4 part 1** (signed off 2026-12-19, §17.3; namespace `Adr68CheckAC4`): body pins of D-B (`bAdd`, `bScale`,
`bMul`, `bDer`, `curveList`), D-SW (`SepWit`, `sepRes`, `checkSep`), D-GAP (`cellRoot`, `Gap`, `gapsOf`, `cellUpper`,
`cellLower`, `Gap.sample`, `Gap.set`) and D-IV `ac4Gaps`; copies of AC4-W, -G, -S, -E, -N, -M (four), -R, -RX, -P.
Part 2 (signed off 2026-12-19, §17.6): body pins of D-CA `ContArgAlg`, D-RA `realAlgFn`, D-RJ `realJumpLattice`;
copies of AC4-RF, -RA, -RM.
P3 (signed off 2026-12-19, §17.10; namespace `Adr68CheckAC4P3`): body pins of D-P3a `aAt`, D-P3q `qAt`, D-P3f
`evalXY`, D-P3r `realExpLog`; copies of P3-3, P3-3N, P3-12, P3-12N (§17.12).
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

/-! ## Stage AC-2 -/

namespace Adr68Check2

open Risch Risch.Analytic Risch.Build Risch.Route Risch.G0 Risch.G0.Sub Risch.G0F Risch.G0F.Route Risch.GCRoute
  Risch.GC Risch.GCInt Risch.G0K Risch.Sqrt Risch.Hyp Risch.NLM Risch.Trig Risch.AlgC Risch.AlgC.M2 Risch.Analytic.A6
  Risch.Analytic.A8 Risch.Analytic.AC1 Risch.Analytic.AC2 Polynomial Filter Topology
open scoped Differential Risch

-- D-YJ: `branchFn`
example (T : PQ) (n : ℕ) (a : ℝ) (c : ℂ) (z : ℂ) :
    branchFn T n a c z = c * Complex.exp (Complex.log (polyFn T z / polyFn T a) / n) := rfl
-- D-EF: `kxFn`, `evalFn`, `gFn`
example (ρ : ℂ) (a : List PQ) (t : ℂ) :
    kxFn ρ a t = ∑ j ∈ Finset.range a.length, Risch.AlgC.cval ρ (a.getD j 0) * t ^ j := rfl
example (ρ : ℂ) (e : AElt) (Y : ℂ → ℂ) (t : ℂ) :
    evalFn ρ e Y t = (∑ i ∈ Finset.range e.num.length, kxFn ρ (e.num.getD i []) t * Y t ^ i) / kxFn ρ e.den t := rfl
example (inp : AlgInput) (Y : ℂ → ℂ) (t : ℂ) :
    gFn inp Y t = (∑ i ∈ Finset.range inp.num.length, polyFn (inp.num.getD i 0) t * Y t ^ i) / polyFn inp.den t :=
  rfl
-- D-CL: `ContLogAlg`
example (a : AlgAntider2) (Y : ℂ → ℂ) (J Z : Set ℝ) (ℓ : PQ × List (PQ × AElt) → ℂ → PQ × AElt → ℝ → ℂ) :
    ContLogAlg a Y J Z ℓ = ∀ b ∈ a.blocks, ∀ ρ ∈ rootsZ ℂ b.1, ∀ cu ∈ b.2,
      ContinuousOn (ℓ b ρ cu) (J \ Z) ∧ ∀ t ∈ J \ Z, Complex.exp (ℓ b ρ cu t) = evalFn ρ cu.2 Y t := rfl
-- D-AF: `algAntiFn`
example (a : AlgAntider2) (Y : ℂ → ℂ) (ℓ : PQ × List (PQ × AElt) → ℂ → PQ × AElt → ℝ → ℂ) (t : ℝ) :
    algAntiFn a Y ℓ t = evalFn 0 a.v Y t + (a.blocks.map fun b => ∑ ρ ∈ rootsZ ℂ b.1,
      (b.2.map fun cu => Risch.AlgC.cval ρ cu.1 * ℓ b ρ cu t).sum).sum := rfl
-- D-ZA: `exclAlg`
example (a : AlgAntider2) (Y : ℂ → ℂ) (J : Set ℝ) :
    exclAlg a Y J = {t ∈ J | kxFn 0 a.v.den t = 0 ∨ ∃ b ∈ a.blocks, ∃ ρ ∈ rootsZ ℂ b.1, ∃ cu ∈ b.2,
      kxFn ρ cu.2.den t = 0 ∨ evalFn ρ cu.2 Y t = 0} := rfl
-- D-ΛA: `algJumpLattice`
example (a : AlgAntider2) :
    algJumpLattice a = AddSubgroup.closure {w | ∃ b ∈ a.blocks, ∃ ρ ∈ rootsZ ℂ b.1, ∃ cu ∈ b.2,
      w = 2 * Real.pi * Complex.I * Risch.AlgC.cval ρ cu.1} := rfl
-- D-LF: `logFormGerm`, and `LogBranchesK`, `logFormVal`
example (z₀ : ℂ) (V : M z₀) (terms : List (ℂ × M z₀)) (ℓ : M z₀ → M z₀) :
    logFormGerm V terms ℓ = V + (terms.map fun cu => algebraMap ℂ (M z₀) cu.1 * ℓ cu.2).sum := rfl
example (z₀ : ℂ) (terms : List (ℂ × M z₀)) (ℓ : M z₀ → M z₀) :
    LogBranchesK terms ℓ = ∀ cu ∈ terms, ℓ cu.2 ∈ AnG z₀ ∧ expAn z₀ (ℓ cu.2) = cu.2 := rfl
example (z₀ : ℂ) (V : M z₀) (terms : List (ℂ × M z₀)) :
    logFormVal V terms = V′ + (terms.map fun cu => algebraMap ℂ (M z₀) cu.1 * Differential.logDeriv cu.2).sum :=
  rfl
-- the route fills: `certTerms`, `g0xValue`, `g0xTerms`, `gcTerms`, `g0kTerms`, `sqValue`, `sqTerms`
example (z₀ : ℂ) {n : ℕ} {T : Tower n} {g : Lvl n} (ψ : Lvl n →+* M z₀) (ic : TowerIntegralCert T g) :
    certTerms ψ ic = ic.logs.map (fun cu => (((cu.1 : ℚ) : ℂ), ψ cu.2)) ++
      ic.roots.flatMap fun rs => (rootsC rs).toList.map fun α => (α, rootArg z₀ ψ rs α) := rfl
example (z₀ : ℂ) (ψ : Lvl 1 →+* M z₀) (f : G0XFull) : g0xValue ψ f = ψ f.v + ψ (Lvl.up f.base.v) := rfl
example (z₀ : ℂ) (ψ : Lvl 1 →+* M z₀) (f : G0XFull) :
    g0xTerms ψ f = [(((f.c₀ : ℚ) : ℂ), ψ (Lvl.t 0))] ++ certTerms (ψ.comp Lvl.up) f.base := rfl
example (z₀ : ℂ) {inp : GInput} {K : Type} [Field K] [Differential K] [Algebra ℂ K] [CharZero K]
    (ι : K →ₐ[ℂ] M z₀) (R : GReal inp ℂ K) (c : GCert) (ts : List (ℚ × PCert)) (rts : List RootTerm) :
    gcTerms ι R c ts rts = ts.map (fun t => (((t.1 : ℚ) : ℂ), ι (R.uVal c.B c.s t.2))) ++
      rts.flatMap fun rt => (rootsZ ℂ rt.R).toList.map fun α =>
        (((rt.e : ℚ) : ℂ)⁻¹ * α, ι (R.uValZ c.B c.s rt α)) := rfl
example (z₀ : ℂ) {k : Type} [Field k] [DecidableEq k] [CharZero k] [Algebra.IsAlgebraic ℚ k] {inp : G0KInput k}
    {K : Type} [Field K] [Differential K] [Algebra ℂ K] [CharZero K] (ι : K →ₐ[ℂ] M z₀)
    (R : OrigRealizationK inp ℂ K) (ic : IntegralCert k) :
    g0kTerms ι R ic = ic.logs.map fun cG => (g0kCoef R cG.1, ι (R.ρ (ofPolyK cG.2))) := rfl
example {k : Type} [Field k] [DecidableEq k] [CharZero k] [Algebra.IsAlgebraic ℚ k] {inp : G0KInput k}
    {K : Type} [Field K] [Differential K] [Algebra ℂ K] [CharZero K] (R : OrigRealizationK inp ℂ K) (c : k) :
    algebraMap ℂ K (g0kCoef R c) = R.ρ (LvlK.const c) := g0kCoef_spec R c
example (z₀ : ℂ) {inp : SqInput} {K : Type} [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀)
    (R : SqRealization inp ℂ K) (c : SqCert) :
    sqValue ι R c = (c.comps.zipIdx.map fun p => compValue ι R p.2 p.1).sum := rfl
example (z₀ : ℂ) {inp : SqInput} {K : Type} [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀)
    (R : SqRealization inp ℂ K) (c : SqCert) :
    sqTerms ι R c = c.comps.zipIdx.flatMap fun p => compTerms ι R p.2 p.1 := rfl
example (z₀ : ℂ) {inp : SqInput} {K : Type} [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀)
    (R : SqRealization inp ℂ K) (n : ℕ) (w : Lvl 0) (logs : List Hyp.LogTerm) :
    compTerms ι R n (.log w logs) = logs.flatMap fun l =>
      [(((l.c : ℚ) : ℂ), ι (R.ev l.a + R.ev l.b * R.yS n)),
        (-((l.c : ℚ) : ℂ), ι (R.ev l.a - R.ev l.b * R.yS n))] := rfl
example (z₀ : ℂ) {inp : SqInput} {K : Type} [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀)
    (R : SqRealization inp ℂ K) (n : ℕ) (v : Lvl 0) (logs : List (ℚ × Lvl 0)) (roots : List (RootSumX 0)) :
    compTerms ι R n (.rat v logs roots) =
      certTerms (ι.toRingHom.comp R.ev) (⟨v, logs, roots⟩ : TowerIntegralCert Tower.base 0) := rfl

-- integrateRational_real_all
theorem integrateRational_real_all :
    ∀ (f : RatFn ℚ) (c : IntegralCert ℚ) (h : integrateRational f = .integral c)
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hpole : ∀ t ∈ J, (f.toRatFunc.denom.map (algebraMap ℚ ℝ)).eval t ≠ 0),
    (∀ t ∈ J, ∀ aG ∈ c.logs, (aG.2.toPoly.map (algebraMap ℚ ℝ)).eval t ≠ 0) ∧
    ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (ratFnC f t).re t) ∧ ∃ C : ℝ, ∀ t ∈ J,
      F t = (ratFnC c.v t).re +
        (c.logs.map fun aG => (aG.1 : ℝ) * Real.log |(aG.2.toPoly.map (algebraMap ℚ ℝ)).eval t|).sum + C :=
  @_root_.Risch.Analytic.AC2.integrateRational_real_all
example : type_of% @integrateRational_real_all = type_of% @_root_.Risch.Analytic.AC2.integrateRational_real_all := rfl
#same_binders integrateRational_real_all _root_.Risch.Analytic.AC2.integrateRational_real_all

-- algAnti_interval
theorem algAnti_interval :
    ∀ {inp : AlgInput} {T : PQ} (hT : Risch.G5.superF inp.C = some T)
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J) (hTJ : ∀ t ∈ J, polyFn T t ≠ 0)
    (hdenJ : ∀ t ∈ J, polyFn inp.den t ≠ 0) (a : AlgAntider2)
    (h : ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
      [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L), (AlgResult2.integral a).Holds R)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) (c : ℂ) (hc : c ^ inp.C.n = polyFn T t₀),
    let Y := branchFn T inp.C.n t₀ c
    let Z := exclAlg a Y J
    (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
    ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (gFn inp Y t) t) ∧
      ∀ ℓ, ContLogAlg a Y J Z ℓ →
        (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, F y - algAntiFn a Y ℓ y = F t - algAntiFn a Y ℓ t) ∧
        ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
          (F t₂ - algAntiFn a Y ℓ t₂) - (F t₁ - algAntiFn a Y ℓ t₁) ∈ algJumpLattice a :=
  @_root_.Risch.Analytic.AC2.algAnti_interval
example : type_of% @algAnti_interval = type_of% @_root_.Risch.Analytic.AC2.algAnti_interval := rfl
#same_binders algAnti_interval _root_.Risch.Analytic.AC2.algAnti_interval

-- algLogs_exist
theorem algLogs_exist :
    ∀ {inp : AlgInput} {T : PQ} (hT : Risch.G5.superF inp.C = some T)
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J) (hTJ : ∀ t ∈ J, polyFn T t ≠ 0)
    (a : AlgAntider2) {t₀ : ℝ} (ht₀ : t₀ ∈ J) (c : ℂ) (hc : c ^ inp.C.n = polyFn T t₀),
    ∃ ℓ, ContLogAlg a (branchFn T inp.C.n t₀ c) J (exclAlg a (branchFn T inp.C.n t₀ c) J) ℓ :=
  @_root_.Risch.Analytic.AC2.algLogs_exist
example : type_of% @algLogs_exist = type_of% @_root_.Risch.Analytic.AC2.algLogs_exist := rfl
#same_binders algLogs_exist _root_.Risch.Analytic.AC2.algLogs_exist

-- interval_M1
theorem interval_M1 :
    ∀ {inp : AlgInput} {T : PQ} (hT : Risch.G5.superF inp.C = some T) (a : AlgAntider2)
    (h1 : toR2 (Risch.AlgC.M1.integrateM1 inp) = .integral a)
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J) (hTJ : ∀ t ∈ J, polyFn T t ≠ 0)
    (hdenJ : ∀ t ∈ J, polyFn inp.den t ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ J) (c : ℂ) (hc : c ^ inp.C.n = polyFn T t₀),
    let Y := branchFn T inp.C.n t₀ c
    let Z := exclAlg a Y J
    (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
    ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (gFn inp Y t) t) ∧
      ∀ ℓ, ContLogAlg a Y J Z ℓ →
        ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
          (F t₂ - algAntiFn a Y ℓ t₂) - (F t₁ - algAntiFn a Y ℓ t₁) ∈ algJumpLattice a :=
  @_root_.Risch.Analytic.AC2.interval_M1
example : type_of% @interval_M1 = type_of% @_root_.Risch.Analytic.AC2.interval_M1 := rfl
#same_binders interval_M1 _root_.Risch.Analytic.AC2.interval_M1

-- interval_M2
theorem interval_M2 :
    ∀ {inp : AlgInput} {T : PQ} (hT : Risch.G5.superF inp.C = some T) (a : AlgAntider2)
    (h2 : integrateM2 inp = .integral a)
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J) (hTJ : ∀ t ∈ J, polyFn T t ≠ 0)
    (hdenJ : ∀ t ∈ J, polyFn inp.den t ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ J) (c : ℂ) (hc : c ^ inp.C.n = polyFn T t₀),
    let Y := branchFn T inp.C.n t₀ c
    let Z := exclAlg a Y J
    (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
    ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (gFn inp Y t) t) ∧
      ∀ ℓ, ContLogAlg a Y J Z ℓ →
        ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
          (F t₂ - algAntiFn a Y ℓ t₂) - (F t₁ - algAntiFn a Y ℓ t₁) ∈ algJumpLattice a :=
  @_root_.Risch.Analytic.AC2.interval_M2
example : type_of% @interval_M2 = type_of% @_root_.Risch.Analytic.AC2.interval_M2 := rfl
#same_binders interval_M2 _root_.Risch.Analytic.AC2.interval_M2

-- interval_M3
theorem interval_M3 :
    ∀ {inp : AlgInput} {T : PQ} (hT : Risch.G5.superF inp.C = some T) (a : AlgAntider2)
    (h3 : Risch.AlgC.M3.integrateM3 inp = .integral a)
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J) (hTJ : ∀ t ∈ J, polyFn T t ≠ 0)
    (hdenJ : ∀ t ∈ J, polyFn inp.den t ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ J) (c : ℂ) (hc : c ^ inp.C.n = polyFn T t₀),
    let Y := branchFn T inp.C.n t₀ c
    let Z := exclAlg a Y J
    (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
    ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (gFn inp Y t) t) ∧
      ∀ ℓ, ContLogAlg a Y J Z ℓ →
        ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
          (F t₂ - algAntiFn a Y ℓ t₂) - (F t₁ - algAntiFn a Y ℓ t₁) ∈ algJumpLattice a :=
  @_root_.Risch.Analytic.AC2.interval_M3
example : type_of% @interval_M3 = type_of% @_root_.Risch.Analytic.AC2.interval_M3 := rfl
#same_binders interval_M3 _root_.Risch.Analytic.AC2.interval_M3

-- interval_M4_S3
theorem interval_M4_S3 :
    ∀ {inp : AlgInput} {T : PQ} (hT : Risch.G5.superF inp.C = some T) (a : AlgAntider2)
    (h4 : Risch.AlgC.M4.P8.integrateM4 inp = .integral a)
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J) (hTJ : ∀ t ∈ J, polyFn T t ≠ 0)
    (hdenJ : ∀ t ∈ J, polyFn inp.den t ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ J) (c : ℂ) (hc : c ^ inp.C.n = polyFn T t₀),
    let Y := branchFn T inp.C.n t₀ c
    let Z := exclAlg a Y J
    (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
    ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (gFn inp Y t) t) ∧
      ∀ ℓ, ContLogAlg a Y J Z ℓ →
        ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
          (F t₂ - algAntiFn a Y ℓ t₂) - (F t₁ - algAntiFn a Y ℓ t₁) ∈ algJumpLattice a :=
  @_root_.Risch.Analytic.AC2.interval_M4_S3
example : type_of% @interval_M4_S3 = type_of% @_root_.Risch.Analytic.AC2.interval_M4_S3 := rfl
#same_binders interval_M4_S3 _root_.Risch.Analytic.AC2.interval_M4_S3

-- logFormGerm_deriv
theorem logFormGerm_deriv :
    ∀ {z₀ : ℂ} (V : M z₀) (terms : List (ℂ × M z₀)) (ℓ : M z₀ → M z₀) (hℓ : LogBranchesK terms ℓ),
    (logFormGerm V terms ℓ)′ = logFormVal V terms :=
  @_root_.Risch.Analytic.AC2.logFormGerm_deriv
example : type_of% @logFormGerm_deriv = type_of% @_root_.Risch.Analytic.AC2.logFormGerm_deriv := rfl
#same_binders logFormGerm_deriv _root_.Risch.Analytic.AC2.logFormGerm_deriv

-- g0_germ6
theorem g0_germ6 :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk : p.kind = .g0) (s : G0Stored) (c : ParamCert)
    (hc : checkParam (p.toG0 s) c = true) (hs : checkSrc (p.toG0 s) c = true)
    (ic : TowerIntegralCert (p.toG0 s).T (gOf (p.toG0 s) c))
    (hic : checkTowerIntegral (p.toG0 s).T (gOf (p.toG0 s) c) ic = true)
    (hr : routeExpr6 pr pr2 prF prG e =
      .base (.base (.base (.base (.base (.g0 p hp hk s (.answer c hc hs (.integral ic hic))))))))
    (z₀ : ℂ) (S : ExpLog (M z₀)) (hdef : e.Defined S (X z₀)),
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) ∧ ∃ R : OrigRealization (p.toG0 s) ℂ K,
        ι (R.srcVal (p.toG0 s).src.f) = e.eval S (X z₀) ∧
        ∀ ℓ, LogBranchesK (certTerms (ι.toRingHom.comp R.ρ) ic) ℓ →
          (logFormGerm (ι (R.ρ ic.v)) (certTerms (ι.toRingHom.comp R.ρ) ic) ℓ)′ = e.eval S (X z₀) :=
  @_root_.Risch.Analytic.AC2.g0_germ6
example : type_of% @g0_germ6 = type_of% @_root_.Risch.Analytic.AC2.g0_germ6 := rfl
#same_binders g0_germ6 _root_.Risch.Analytic.AC2.g0_germ6

-- sub_germ6
theorem sub_germ6 :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (k : SubKind) (hp : toXY e = some p) (hk : p.kind = .sub k) (s : G0Stored) (c : ParamCert)
    (hc : checkParamS (p.toSub k s) c = true) (hs : checkSrcS (p.toSub k s) c = true)
    (ic : TowerIntegralCert (p.toSub k s).T (gOfS (p.toSub k s) c))
    (hic : checkTowerIntegral (p.toSub k s).T (gOfS (p.toSub k s) c) ic = true)
    (hr : routeExpr6 pr pr2 prF prG e =
      .base (.base (.base (.base (.base (.sub p k hp hk s (.answer c hc hs (.integral ic hic))))))))
    (z₀ : ℂ) (S : ExpLog (M z₀)) (hdef : e.Defined S (X z₀)),
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) ∧ ∃ R : SubRealization (p.toSub k s) ℂ K,
        ι (R.srcVal (p.toSub k s).src.f) = e.eval S (X z₀) ∧
        ∀ ℓ, LogBranchesK (certTerms (ι.toRingHom.comp R.ρ) ic) ℓ →
          (logFormGerm (ι (R.ρ ic.v)) (certTerms (ι.toRingHom.comp R.ρ) ic) ℓ)′ = e.eval S (X z₀) :=
  @_root_.Risch.Analytic.AC2.sub_germ6
example : type_of% @sub_germ6 = type_of% @_root_.Risch.Analytic.AC2.sub_germ6 := rfl
#same_binders sub_germ6 _root_.Risch.Analytic.AC2.sub_germ6

-- g0f_germ6
theorem g0f_germ6 :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (inp : G0FInput) (c : G0FCert) (hc : checkG0F inp c = true) (ics : List (Σ fa : Factor, CheckedIC fa))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.g0f inp (.integral c hc ics)))
    (z₀ : ℂ) (S : ExpLog (M z₀)) (hdef : e.Defined S (X z₀)),
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) ∧ ∃ R : G0FRealization inp ℂ K,
        ι R.srcVal = e.eval S (X z₀) ∧ ι (R.ev (Lvl.x 0)) = X z₀ ∧
        ∃ q ∈ ics, ∃ ρ : Lvl 0 →+* K, ρ q.1.W = R.srcVal ∧
          ∀ ℓ, LogBranchesK (certTerms (ι.toRingHom.comp ρ) q.2.1) ℓ →
            (logFormGerm (ι (ρ q.2.1.v)) (certTerms (ι.toRingHom.comp ρ) q.2.1) ℓ)′ = e.eval S (X z₀) :=
  @_root_.Risch.Analytic.AC2.g0f_germ6
example : type_of% @g0f_germ6 = type_of% @_root_.Risch.Analytic.AC2.g0f_germ6 := rfl
#same_binders g0f_germ6 _root_.Risch.Analytic.AC2.g0f_germ6

-- g0k_germ6
theorem g0k_germ6 :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk : p.kind = .g0) (o : G0KOffer)
    (w : G0KWitness (QF o.d)) (hc : checkParamK (p.toG0K o.s) w = true) (hs : checkSrcK (p.toG0K o.s) w = true)
    (ic : IntegralCert (QF o.d)) (hi : checkIntegral (show Frac (QF o.d) from gOfK (p.toG0K o.s) w).1 ic = true)
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.g0k p hp hk o (.integral w hc hs ic hi))))))
    (z₀ : ℂ) (S : ExpLog (M z₀)) (hdef : e.Defined S (X z₀)),
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (_ : CharZero K) (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) ∧ ∃ R : OrigRealizationK (p.toG0K o.s) ℂ K,
        ι (R.srcVal (p.toG0K o.s).src.f) = e.eval S (X z₀) ∧
        ∀ ℓ, LogBranchesK (g0kTerms ι R ic) ℓ →
          (logFormGerm (ι (R.ρ (ofRatFnK ic.v))) (g0kTerms ι R ic) ℓ)′ = e.eval S (X z₀) :=
  @_root_.Risch.Analytic.AC2.g0k_germ6
example : type_of% @g0k_germ6 = type_of% @_root_.Risch.Analytic.AC2.g0k_germ6 := rfl
#same_binders g0k_germ6 _root_.Risch.Analytic.AC2.g0k_germ6

-- sq_germ6
theorem sq_germ6 :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYkProblem) (hp : toXYk e = some p) (s : SqStored) (c : SqCert)
    (hc : checkIndep (p.toSq s).P c.indep && checkSrcQ (p.toSq s) && checkAllComps (p.toSq s) c = true)
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.sq p hp s (.integral c hc))))))
    (z₀ : ℂ) (S : ExpLog (M z₀)) (hdef : e.Defined S (X z₀)),
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) ∧ ∃ R : SqRealization (p.toSq s) ℂ K,
        ι R.srcVal = e.eval S (X z₀) ∧
        ∀ ℓ, LogBranchesK (sqTerms ι R c) ℓ →
          (logFormGerm (sqValue ι R c) (sqTerms ι R c) ℓ)′ = e.eval S (X z₀) :=
  @_root_.Risch.Analytic.AC2.sq_germ6
example : type_of% @sq_germ6 = type_of% @_root_.Risch.Analytic.AC2.sq_germ6 := rfl
#same_binders sq_germ6 _root_.Risch.Analytic.AC2.sq_germ6

-- g0x_germ6
theorem g0x_germ6 :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (P : G0XProblem) (hP : toG0X e = some P) (v : Lvl 1) (c₀ : ℚ) (w : Lvl 0)
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.g0x (.integral P hP v c₀ w))))
    (z₀ : ℂ) (S : ExpLog (M z₀)) (hdef : e.Defined S (X z₀)),
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) ∧ ∃ ρ : Lvl 1 →+* K,
        ι (ρ P.F) = e.eval S (X z₀) ∧ ι (ρ (Lvl.x 1)) = X z₀ ∧
        ∀ ℓ, LogBranchesK (g0xTerms (ι.toRingHom.comp ρ) ⟨v, c₀, w, Risch.Hyp.EvenPart.baseInt w⟩) ℓ →
          (logFormGerm (g0xValue (ι.toRingHom.comp ρ) ⟨v, c₀, w, Risch.Hyp.EvenPart.baseInt w⟩)
            (g0xTerms (ι.toRingHom.comp ρ) ⟨v, c₀, w, Risch.Hyp.EvenPart.baseInt w⟩) ℓ)′ = e.eval S (X z₀) :=
  @_root_.Risch.Analytic.AC2.g0x_germ6
example : type_of% @g0x_germ6 = type_of% @_root_.Risch.Analytic.AC2.g0x_germ6 := rfl
#same_binders g0x_germ6 _root_.Risch.Analytic.AC2.g0x_germ6

-- gc_germ6
theorem gc_germ6 :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (st : GCStored) (c : GCert) (ts : List (ℚ × PCert))
    (rts : List RootTerm) (hr : routeExpr6 pr pr2 prF prG e = .gc p hp st (.integral c ts rts))
    (z₀ : ℂ) (S : ExpLog (M z₀)) (hdef : e.Defined S (X z₀)),
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (_ : CharZero K) (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) ∧ ∃ R : GReal (inpOf p st) ℂ K,
        ι R.gVal = e.eval S (X z₀) ∧
        ∀ ℓ, LogBranchesK (gcTerms ι R c ts rts) ℓ →
          (logFormGerm (ι (R.antider c)) (gcTerms ι R c ts rts) ℓ)′ = e.eval S (X z₀) :=
  @_root_.Risch.Analytic.AC2.gc_germ6
example : type_of% @gc_germ6 = type_of% @_root_.Risch.Analytic.AC2.gc_germ6 := rfl
#same_binders gc_germ6 _root_.Risch.Analytic.AC2.gc_germ6

-- gc5a_germ6
theorem gc5a_germ6 :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (st : GCStored) (c : GCert) (ts : List (ℚ × PCert))
    (hr : routeExpr6 pr pr2 prF prG e = .gc p hp st (.gi5a (.integral c ts)))
    (z₀ : ℂ) (S : ExpLog (M z₀)) (hdef : e.Defined S (X z₀)),
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (_ : CharZero K) (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) ∧ ∃ R : GReal (inpOf p st) ℂ K,
        ι R.gVal = e.eval S (X z₀) ∧
        ∀ ℓ, LogBranchesK (gcTerms ι R c ts []) ℓ →
          (logFormGerm (ι (R.antider c)) (gcTerms ι R c ts []) ℓ)′ = e.eval S (X z₀) :=
  @_root_.Risch.Analytic.AC2.gc5a_germ6
example : type_of% @gc5a_germ6 = type_of% @_root_.Risch.Analytic.AC2.gc5a_germ6 := rfl
#same_binders gc5a_germ6 _root_.Risch.Analytic.AC2.gc5a_germ6

end Adr68Check2

/-! ## Stage AC-2a-P (ADR 0068 §15) -/

namespace Adr68Check2P

open Risch Risch.Analytic Risch.Analytic.A8 Risch.Analytic.AC2 Risch.AlgC Risch.GC Risch.AlgC.M2 Polynomial Filter
  Topology
open scoped Differential

-- algAnti_along
theorem algAnti_along :
    ∀ {inp : AlgInput} (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hdenJ : ∀ t ∈ J, polyFn inp.den t ≠ 0) (a : AlgAntider2)
    (h : ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
      [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L), (AlgResult2.integral a).Holds R)
    {Y : ℂ → ℂ} (hY : BranchAlong inp.C J Y),
    let Z := exclAlg a Y J
    (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
    ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (gFn inp Y t) t) ∧
      ∀ ℓ, ContLogAlg a Y J Z ℓ →
        (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, F y - algAntiFn a Y ℓ y = F t - algAntiFn a Y ℓ t) ∧
        ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
          (F t₂ - algAntiFn a Y ℓ t₂) - (F t₁ - algAntiFn a Y ℓ t₁) ∈ algJumpLattice a :=
  @_root_.Risch.Analytic.AC2.algAnti_along
example : type_of% @algAnti_along = type_of% @_root_.Risch.Analytic.AC2.algAnti_along := rfl
#same_binders algAnti_along _root_.Risch.Analytic.AC2.algAnti_along

-- algLogs_exist_along
theorem algLogs_exist_along :
    ∀ {inp : AlgInput} (J : Set ℝ) (hJo : IsOpen J) (a : AlgAntider2) {Y : ℂ → ℂ}
    (hY : BranchAlong inp.C J Y),
    ∃ ℓ, ContLogAlg a Y J (exclAlg a Y J) ℓ :=
  @_root_.Risch.Analytic.AC2.algLogs_exist_along
example : type_of% @algLogs_exist_along = type_of% @_root_.Risch.Analytic.AC2.algLogs_exist_along := rfl
#same_binders algLogs_exist_along _root_.Risch.Analytic.AC2.algLogs_exist_along

-- interval_M4_along
theorem interval_M4_along :
    ∀ {inp : AlgInput} (a : AlgAntider2) (h4 : Risch.AlgC.M4.P8.integrateM4 inp = .integral a)
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J) (hdenJ : ∀ t ∈ J, polyFn inp.den t ≠ 0)
    {Y : ℂ → ℂ} (hY : BranchAlong inp.C J Y),
    let Z := exclAlg a Y J
    (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
    ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (gFn inp Y t) t) ∧
      ∀ ℓ, ContLogAlg a Y J Z ℓ →
        ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
          (F t₂ - algAntiFn a Y ℓ t₂) - (F t₁ - algAntiFn a Y ℓ t₁) ∈ algJumpLattice a :=
  @_root_.Risch.Analytic.AC2.interval_M4_along
example : type_of% @interval_M4_along = type_of% @_root_.Risch.Analytic.AC2.interval_M4_along := rfl
#same_binders interval_M4_along _root_.Risch.Analytic.AC2.interval_M4_along

-- interval_M4_sep
theorem interval_M4_sep :
    ∀ {inp : AlgInput} (hv : inp.C.Valid = true) (a : AlgAntider2)
    (h4 : Risch.AlgC.M4.P8.integrateM4 inp = .integral a)
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J) (hsep : ∀ t ∈ J, (fibreC inp.C t).Separable)
    (hdenJ : ∀ t ∈ J, polyFn inp.den t ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ J) {c : ℂ} (hc : (fibreC inp.C t₀).IsRoot c),
    ∃ Y : ℂ → ℂ, BranchAlong inp.C J Y ∧ Y t₀ = c ∧
      let Z := exclAlg a Y J
      (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
      ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (gFn inp Y t) t) ∧
        ∀ ℓ, ContLogAlg a Y J Z ℓ →
          ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
            (F t₂ - algAntiFn a Y ℓ t₂) - (F t₁ - algAntiFn a Y ℓ t₁) ∈ algJumpLattice a :=
  @_root_.Risch.Analytic.AC2.interval_M4_sep
example : type_of% @interval_M4_sep = type_of% @_root_.Risch.Analytic.AC2.interval_M4_sep := rfl
#same_binders interval_M4_sep _root_.Risch.Analytic.AC2.interval_M4_sep

end Adr68Check2P

/-! ## Stage AC-3 -/

namespace Adr68Check3

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I Risch.Analytic Risch.S2b Risch.Roots
  Risch.Analytic.A6 Risch.Analytic.AC3 Filter Topology
open Risch.Build (ExpLog)
open scoped Differential

-- D-US: `UnitScales`
example {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] (c : RepCertC K₀ K) :
    UnitScales c = ∀ pa ∈ c.visit, ∀ d cv q m, pa.2 = AnnC.genE d cv q m → d = 1 := rfl
-- D-RC: `ResultE.certs` (the five run kinds carry their certificate; the others none)
example {k : ℕ} {rep : FQRep} {e₀ : ExprK (FQ k)} (c : RepCertC (FQ k) (FQ (k + nEL e₀)))
    (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o) (hd : o.descent = none)
    (r : RischResultK o.T o.top) :
    (ResultE.ranGen c o h hd r).certs = [c] := rfl
example {k : ℕ} {rep : FQRep} {e₀ : ExprK (FQ k)} (w : RefuseE) :
    (ResultE.refused (rep := rep) (e₀ := e₀) w).certs = [] := rfl
example {k : ℕ} {rep : FQRep} {e₀ : ExprK (FQ k)} (res : ResultE rep e₀) :
    res.AnsUnitScales = ∀ c ∈ res.certs, UnitScales c := rfl
-- D-NE: `ResultE.isNotEl` (`ranRel`: some part)
example {k : ℕ} {rep : FQRep} {e₀ : ExprK (FQ k)} (c : RepCertC (FQ k) (FQ (k + nEL e₀)))
    (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o) (hd : o.descent = none) (rc : RadCert)
    (sc : SplitCertR (k + nEL e₀) o.n) (parts : List (Σ f : LvlK (FQ (k + nEL e₀)) o.n, RischResultK o.T f)) :
    (ResultE.ranRel c o h hd rc sc parts).isNotEl =
      parts.any fun pr => match pr.2 with | .notElementary => true | _ => false := rfl
example {k : ℕ} {rep : FQRep} {e₀ : ExprK (FQ k)} (c : RepCertC (FQ k) (FQ (k + nEL e₀)))
    (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o) (hd : o.descent = none) :
    (ResultE.ranGen c o h hd .notElementary).isNotEl = true := rfl
-- D-AGK: `antiGermK` (with `rootsCK`, `rootArgK`, `LogBrK`, `RootBrK`)
example (z₀ : ℂ) {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n}
    {f : LvlK K₀ n} (κ' : K₀ →+* ℂ) (φ : LvlK K₀ n →+* M z₀) (c : TowerIntegralCertK T f)
    (ℓ : LvlK K₀ n → M z₀) (ρ : RootSumC K₀ (LvlK K₀ n) → ℂ → M z₀) :
    antiGermK z₀ κ' φ c ℓ ρ = φ c.v + (c.logs.map fun cu => algebraMap ℂ (M z₀) (κ' cu.1) * ℓ cu.2).sum +
      (c.roots.map fun rs => ∑ α ∈ rootsCK κ' rs, algebraMap ℂ (M z₀) α * ρ rs α).sum := rfl
example {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} (κ' : K₀ →+* ℂ)
    (rs : RootSumC K₀ (LvlK K₀ n)) :
    rootsCK κ' rs = open Classical in ((CompPoly.CPolynomial.toPoly rs.R).map κ').roots.toFinset := rfl
example (z₀ : ℂ) {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} (φ : LvlK K₀ n →+* M z₀)
    (rs : RootSumC K₀ (LvlK K₀ n)) (α : ℂ) :
    rootArgK z₀ φ rs α = ((CompPoly.CPolynomial.toPoly rs.S).map φ).eval (algebraMap ℂ (M z₀) α) := rfl
example (z₀ : ℂ) {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n}
    {f : LvlK K₀ n} (φ : LvlK K₀ n →+* M z₀) (c : TowerIntegralCertK T f) (ℓ : LvlK K₀ n → M z₀) :
    LogBrK z₀ φ c ℓ = ∀ cu ∈ c.logs, ℓ cu.2 ∈ AnG z₀ ∧ expAn z₀ (ℓ cu.2) = φ cu.2 := rfl
example (z₀ : ℂ) {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n}
    {f : LvlK K₀ n} (κ' : K₀ →+* ℂ) (φ : LvlK K₀ n →+* M z₀) (c : TowerIntegralCertK T f)
    (ρ : RootSumC K₀ (LvlK K₀ n) → ℂ → M z₀) :
    RootBrK z₀ κ' φ c ρ = ∀ rs ∈ c.roots, ∀ α ∈ rootsCK κ' rs,
      ρ rs α ∈ AnG z₀ ∧ expAn z₀ (ρ rs α) = rootArgK z₀ φ rs α := rfl
-- `RealizesK`, `CertGerm`
example (z₀ : ℂ) {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} (κ' : K₀ →+* ℂ)
    (T : TowerK K₀ n) (top : LvlK K₀ n) (g : M z₀) (φ : LvlK K₀ n →+* M z₀) :
    RealizesK z₀ κ' T top g φ = ((∀ a, φ (T.D a) = (φ a)′) ∧
      (∀ c, φ (LvlK.cst n c) = algebraMap ℂ (M z₀) (κ' c)) ∧ φ top = g) := rfl
example (z₀ : ℂ) {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} (κ' : K₀ →+* ℂ)
    (T : TowerK K₀ n) (top : LvlK K₀ n) (c : TowerIntegralCertK T top) (g : M z₀) :
    CertGerm z₀ κ' T top c g = ∃ φ : LvlK K₀ n →+* M z₀, RealizesK z₀ κ' T top g φ ∧
      ∀ ℓ ρ, LogBrK z₀ φ c ℓ → RootBrK z₀ κ' φ c ρ → (antiGermK z₀ κ' φ c ℓ ρ)′ = g := rfl
-- D-IG: `ResultE.IntGerm` (`ranGen`: some `κ'` extending `κ`)
example {k : ℕ} {rep : FQRep} {e₀ : ExprK (FQ k)} (κ : FQ k →+* ℂ) (z₀ : ℂ) (S : ExpLog (M z₀))
    (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o) (hd : o.descent = none)
    (ct : TowerIntegralCertK o.T o.top) (hc : checkTowerIntegralK o.T o.top ct = true) :
    (ResultE.ranGen c o h hd (.integral ct hc)).IntGerm κ z₀ S =
      ∃ κ' : FQ (k + nEL e₀) →+* ℂ, (∀ c₀, κ' ((cfFQ rep k (nEL e₀)).ι c₀) = κ c₀) ∧
        CertGerm z₀ κ' o.T o.top ct (e₀.eval ((algebraMap ℂ (M z₀)).comp κ) S (X z₀)) := rfl
-- D-GK: `realFormK`
example {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n} {f : LvlK K₀ n}
    (κ' : K₀ →+* ℂ) (c : TowerIntegralCertK T f) (V : ℝ → ℂ) (U : LvlK K₀ n → ℝ → ℂ)
    (S : RootSumC K₀ (LvlK K₀ n) → ℂ → ℝ → ℂ) (θ : RootSumC K₀ (LvlK K₀ n) → ℂ → ℝ → ℝ) (t : ℝ) :
    realFormK κ' c V U S θ t = (V t).re + (c.logs.map fun cu => (κ' cu.1).re * Real.log ‖U cu.2 t‖).sum +
      (c.roots.map fun rs => ∑ α ∈ rootsCK κ' rs, (α.re * Real.log ‖S rs α t‖ - α.im * θ rs α t)).sum := rfl

-- integrateE_notElementary_germ
theorem integrateE_notElementary_germ :
    ∀ {k : ℕ} (P : (m : ℕ) → RunParamsE (FQ m))
    (hP : ∀ m, (P m).SoundE.{0} checkTowerS) (rel : RelProp)
    (zr : ZeroRebuild k) (pp : PtProp) (kummer : Bool) (B : TowerBuilderFQ k) (rep : FQRep)
    (e₀ : ExprK (FQ k)) (hne : (integrateE P rel zr pp kummer B rep e₀).isNotEl = true)
    (hus : (integrateE P rel zr pp kummer B rep e₀).AnsUnitScales)
    (κ : FQ k →+* ℂ) (z₀ : ℂ) (S : ExpLog (M z₀))
    (hdef : e₀.Defined ((algebraMap ℂ (M z₀)).comp κ) S (X z₀))
    (hyp : (integrateE P rel zr pp kummer B rep e₀).Hyp κ S),
    ¬ ∃ g : M z₀, IsElementaryGerm z₀ g ∧ g′ = e₀.eval ((algebraMap ℂ (M z₀)).comp κ) S (X z₀) :=
  @_root_.Risch.Analytic.AC3.integrateE_notElementary_germ
example : type_of% @integrateE_notElementary_germ = type_of% @_root_.Risch.Analytic.AC3.integrateE_notElementary_germ := rfl
#same_binders integrateE_notElementary_germ _root_.Risch.Analytic.AC3.integrateE_notElementary_germ

-- runE_unitScales
theorem runE_unitScales :
    ∀ {k : ℕ} (rep : FQRep) (e₀ : ExprK (FQ k)) (hs : S2bIn e₀),
    (runE (towerBuilderFQ k) rep true e₀).AnsUnitScales :=
  @_root_.Risch.Analytic.AC3.runE_unitScales
example : type_of% @runE_unitScales = type_of% @_root_.Risch.Analytic.AC3.runE_unitScales := rfl
#same_binders runE_unitScales _root_.Risch.Analytic.AC3.runE_unitScales

-- runE_notElementary_germ_U
theorem runE_notElementary_germ_U :
    ∀ {k : ℕ} (rep : FQRep) (e₀ : ExprK (FQ k)) (hs : S2bIn e₀)
    (hne : (runE (towerBuilderFQ k) rep true e₀).isNotEl = true)
    (hcase : match runE (towerBuilderFQ k) rep true e₀ with
      | .viaP .. | .ranAbs .. => True
      | _ => False)
    (κ : FQ k →+* ℂ) (r : ℝ) (hκ : RealK κ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ))),
    ¬ ∃ g : M (r : ℂ), IsElementaryGerm (r : ℂ) g ∧
      g′ = e₀.eval ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) :=
  @_root_.Risch.Analytic.AC3.runE_notElementary_germ_U
example : type_of% @runE_notElementary_germ_U = type_of% @_root_.Risch.Analytic.AC3.runE_notElementary_germ_U := rfl
#same_binders runE_notElementary_germ_U _root_.Risch.Analytic.AC3.runE_notElementary_germ_U

-- runE_notElementary_germ_I
theorem runE_notElementary_germ_I :
    ∀ {k : ℕ} (rep : FQRep) (e₀ : ExprK (FQ k)) (hs : S2bIn e₀)
    (hw : NoWitRun (cfFQ rep k (nEL e₀)) e₀)
    (hne : (runE (towerBuilderFQ k) rep true e₀).isNotEl = true)
    (hcase : match runE (towerBuilderFQ k) rep true e₀ with
      | .ranRel .. => False
      | _ => True)
    (κ : FQ k →+* ℂ) (r : ℝ) (hκ : RealK κ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hi : LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r),
    ¬ ∃ g : M (r : ℂ), IsElementaryGerm (r : ℂ) g ∧
      g′ = e₀.eval ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) :=
  @_root_.Risch.Analytic.AC3.runE_notElementary_germ_I
example : type_of% @runE_notElementary_germ_I = type_of% @_root_.Risch.Analytic.AC3.runE_notElementary_germ_I := rfl
#same_binders runE_notElementary_germ_I _root_.Risch.Analytic.AC3.runE_notElementary_germ_I

-- runE_notElementary_germ_N1
theorem runE_notElementary_germ_N1 :
    ∀ {k : ℕ} (rep : FQRep) (e₀ : ExprK (FQ k)) (hs : S2bIn e₀)
    (hne : (runE (towerBuilderFQ k) rep true e₀).isNotEl = true)
    (κ : FQ k →+* ℂ) (r : ℝ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hyp : (runE (towerBuilderFQ k) rep true e₀).Hyp κ (cS r)),
    ¬ ∃ g : M (r : ℂ), IsElementaryGerm (r : ℂ) g ∧
      g′ = e₀.eval ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) :=
  @_root_.Risch.Analytic.AC3.runE_notElementary_germ_N1
example : type_of% @runE_notElementary_germ_N1 = type_of% @_root_.Risch.Analytic.AC3.runE_notElementary_germ_N1 := rfl
#same_binders runE_notElementary_germ_N1 _root_.Risch.Analytic.AC3.runE_notElementary_germ_N1

-- integrateE_integral_germ
theorem integrateE_integral_germ :
    ∀ {k : ℕ} (P : (m : ℕ) → RunParamsE (FQ m)) (rel : RelProp)
    (zr : ZeroRebuild k) (pp : PtProp) (kummer : Bool) (B : TowerBuilderFQ k) (rep : FQRep)
    (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (z₀ : ℂ) (S : ExpLog (M z₀))
    (hdef : e₀.Defined ((algebraMap ℂ (M z₀)).comp κ) S (X z₀))
    (hyp : (integrateE P rel zr pp kummer B rep e₀).Hyp κ S),
    (integrateE P rel zr pp kummer B rep e₀).IntGerm κ z₀ S :=
  @_root_.Risch.Analytic.AC3.integrateE_integral_germ
example : type_of% @integrateE_integral_germ = type_of% @_root_.Risch.Analytic.AC3.integrateE_integral_germ := rfl
#same_binders integrateE_integral_germ _root_.Risch.Analytic.AC3.integrateE_integral_germ

-- runE_integral_germ_U
theorem runE_integral_germ_U :
    ∀ {k : ℕ} (rep : FQRep) (e₀ : ExprK (FQ k)) (hs : S2bIn e₀)
    (hcase : match runE (towerBuilderFQ k) rep true e₀ with
      | .viaP .. | .ranAbs .. => True
      | _ => False)
    (κ : FQ k →+* ℂ) (r : ℝ) (hκ : RealK κ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ))),
    (runE (towerBuilderFQ k) rep true e₀).IntGerm κ (r : ℂ) (cS r) :=
  @_root_.Risch.Analytic.AC3.runE_integral_germ_U
example : type_of% @runE_integral_germ_U = type_of% @_root_.Risch.Analytic.AC3.runE_integral_germ_U := rfl
#same_binders runE_integral_germ_U _root_.Risch.Analytic.AC3.runE_integral_germ_U

-- runE_integral_germ_I
theorem runE_integral_germ_I :
    ∀ {k : ℕ} (rep : FQRep) (e₀ : ExprK (FQ k))
    (hw : NoWitRun (cfFQ rep k (nEL e₀)) e₀)
    (hcase : match runE (towerBuilderFQ k) rep true e₀ with
      | .ranRel .. => False
      | _ => True)
    (κ : FQ k →+* ℂ) (r : ℝ) (hκ : RealK κ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hi : LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r),
    (runE (towerBuilderFQ k) rep true e₀).IntGerm κ (r : ℂ) (cS r) :=
  @_root_.Risch.Analytic.AC3.runE_integral_germ_I
example : type_of% @runE_integral_germ_I = type_of% @_root_.Risch.Analytic.AC3.runE_integral_germ_I := rfl
#same_binders runE_integral_germ_I _root_.Risch.Analytic.AC3.runE_integral_germ_I

-- realForm_cross_K
theorem realForm_cross_K :
    ∀ {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n} {f : LvlK K₀ n} (κ' : K₀ →+* ℂ) (hκ' : RealK κ') (c : TowerIntegralCertK T f)
    (hc : checkTowerIntegralK T f c = true) (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J)
    (φ : ∀ s : ℝ, s ∈ J → (LvlK K₀ n →+* M (s : ℂ)))
    (hφD : ∀ s hs a, φ s hs (T.D a) = (φ s hs a)′)
    (hφc : ∀ s hs c, φ s hs (LvlK.cst n c) = algebraMap ℂ (M (s : ℂ)) (κ' c))
    (hcoh : ∀ a : LvlK K₀ n, A6.CohF J fun s hs => φ s hs a)
    (Fc : ℂ → ℂ) (hF : ∀ s ∈ J, AnalyticAt ℂ Fc s)
    (htop : ∀ s (hs : s ∈ J), φ s hs f = mk (s : ℂ) Fc (hF s hs).meromorphicAt),
    ∃ Z : Set ℝ, (∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ Z) ∧
      ∃ (V : ℝ → ℂ) (U : LvlK K₀ n → ℝ → ℂ) (S : RootSumC K₀ (LvlK K₀ n) → ℂ → ℝ → ℂ)
        (θ : RootSumC K₀ (LvlK K₀ n) → ℂ → ℝ → ℝ),
        A6b.RealRep (J \ Z) (fun s hs => φ s hs.1 c.v) V ∧
        (∀ cu ∈ c.logs, A6b.RealRep (J \ Z) (fun s hs => φ s hs.1 cu.2) (U cu.2)) ∧
        (∀ rs ∈ c.roots, ∀ α ∈ rootsCK κ' rs, A6b.RealRep (J \ Z)
          (fun s hs => rootArgK (s : ℂ) (φ s hs.1) rs α) (S rs α)) ∧
        (∀ rs ∈ c.roots, ∀ α ∈ rootsCK κ' rs, α.im ≠ 0 → A6b.ContArg (J \ Z) (S rs α) (θ rs α)) ∧
        ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (Fc t).re t) ∧
          ∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, F y - realFormK κ' c V U S θ y = F t - realFormK κ' c V U S θ t :=
  @_root_.Risch.Analytic.AC3.realForm_cross_K
example : type_of% @realForm_cross_K = type_of% @_root_.Risch.Analytic.AC3.realForm_cross_K := rfl
#same_binders realForm_cross_K _root_.Risch.Analytic.AC3.realForm_cross_K


end Adr68Check3

/-! ## Stage AC-4 part 1 -/

namespace Adr68CheckAC4

open Risch Risch.Analytic Risch.Analytic.A8 Risch.Analytic.AC1 Risch.Analytic.AC2 Risch.Analytic.AC4 Risch.AlgC
  Risch.GC Risch.AlgC.M2 Risch.Sturm Polynomial Filter Topology
open scoped Differential

-- D-B: the executable arithmetic
example (a b : PQ) (p q : List PQ) : bAdd (a :: p) (b :: q) = (a + b) :: bAdd p q := rfl
example (q : List PQ) : bAdd [] q = q := rfl
example (a : PQ) (p : List PQ) : bAdd (a :: p) [] = a :: p := rfl
example (c : PQ) (p : List PQ) : bScale c p = p.map (c * ·) := rfl
example (q : List PQ) : bMul [] q = [] := rfl
example (a : PQ) (p q : List PQ) : bMul (a :: p) q = bAdd (bScale a q) (0 :: bMul p q) := rfl
example (p : List PQ) :
    bDer p = (p.drop 1).zipIdx.map fun (c, i) => CompPoly.CPolynomial.C ((i + 1 : ℕ) : ℚ) * c := rfl
example (C : Curve) : curveList C = (List.range C.n).map (fun i => C.low.getD i 0) ++ [1] := rfl
-- D-SW: `SepWit`, `sepRes`, `checkSep`
example : type_of% @SepWit.mk = (List PQ → List PQ → SepWit) := rfl
example (C : Curve) (w : SepWit) :
    sepRes C w = bAdd (bMul w.A (curveList C)) (bMul w.B (bDer (curveList C))) := rfl
example (C : Curve) (w : SepWit) : checkSep C w = (match sepRes C w with
    | [] => none
    | d :: rest => if d != 0 && rest.all (· == 0) then some d else none) := rfl
-- D-GAP: `cellRoot`, `Gap`, `gapsOf`, `cellUpper`, `cellLower`, `Gap.sample`, `Gap.set`
open Classical in
example (E : PQ) (c : Risch.Sturm.Cell) :
    cellRoot E c = if h : ∃ x ∈ c.set, (Risch.Sturm.toR E).eval x = 0 then h.choose else 0 := rfl
example : type_of% @Gap.mk = (Option Risch.Sturm.Cell → Option Risch.Sturm.Cell → Gap) := rfl
example : gapsOf [] = [⟨none, none⟩] := rfl
example (c : Risch.Sturm.Cell) (cs : List Risch.Sturm.Cell) : gapsOf (c :: cs) =
    ⟨none, some c⟩ :: (List.zip (c :: cs) cs).map (fun (a, b) => ⟨some a, some b⟩) ++
      [⟨some ((c :: cs).getLast (List.cons_ne_nil _ _)), none⟩] := rfl
example (r : ℚ) : cellUpper (.pt r) = r := rfl
example (l u : ℚ) : cellUpper (.ivl l u) = u := rfl
example (r : ℚ) : cellLower (.pt r) = r := rfl
example (l u : ℚ) : cellLower (.ivl l u) = l := rfl
example : Gap.sample ⟨none, none⟩ = 0 := rfl
example (b : Risch.Sturm.Cell) : Gap.sample ⟨none, some b⟩ = cellLower b - 1 := rfl
example (a : Risch.Sturm.Cell) : Gap.sample ⟨some a, none⟩ = cellUpper a + 1 := rfl
example (a b : Risch.Sturm.Cell) : Gap.sample ⟨some a, some b⟩ = (cellUpper a + cellLower b) / 2 := rfl
example (E : PQ) (g : Gap) : g.set E =
    {x | (∀ a, g.lo = some a → cellRoot E a < x) ∧ (∀ b, g.hi = some b → x < cellRoot E b)} := rfl
-- D-IV: `ac4Gaps`
example (inp : AlgInput) (w : SepWit) : ac4Gaps inp w = (do
    let D ← checkSep inp.C w
    let E := D * inp.den
    if E == 0 then none else some (E, gapsOf (Risch.Sturm.isolate E))) := rfl

-- checkSep_sound
theorem checkSep_sound :
    ∀ {C : Curve} {w : SepWit} {D : PQ} (h : checkSep C w = some D) {z : ℂ}
    (hz : polyFn D z ≠ 0),
    (fibreC C z).Separable :=
  @_root_.Risch.Analytic.AC4.checkSep_sound
example : type_of% @checkSep_sound = type_of% @_root_.Risch.Analytic.AC4.checkSep_sound := rfl
#same_binders checkSep_sound _root_.Risch.Analytic.AC4.checkSep_sound
-- gaps_spec
theorem gaps_spec :
    ∀ {E : PQ} (hE : E ≠ 0),
    (∀ g ∈ gapsOf (isolate E), IsOpen (g.set E) ∧ IsPreconnected (g.set E) ∧ ((g.sample : ℚ) : ℝ) ∈ g.set E ∧
      ∀ t ∈ g.set E, (toR E).eval t ≠ 0) ∧
    ∀ t : ℝ, (toR E).eval t ≠ 0 → ∃ g ∈ gapsOf (isolate E), t ∈ g.set E :=
  @_root_.Risch.Analytic.AC4.gaps_spec
example : type_of% @gaps_spec = type_of% @_root_.Risch.Analytic.AC4.gaps_spec := rfl
#same_binders gaps_spec _root_.Risch.Analytic.AC4.gaps_spec
-- interval_gap
theorem interval_gap :
    ∀ {inp : AlgInput} (hv : inp.C.Valid = true) (a : AlgAntider2)
    (h : ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
      [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L), (AlgResult2.integral a).Holds R)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    {c : ℂ} (hc : (fibreC inp.C ((g.sample : ℚ) : ℝ)).IsRoot c),
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ Y ((g.sample : ℚ) : ℝ) = c ∧
      let Z := exclAlg a Y (g.set E)
      (∀ x ∈ g.set E, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
      ∃ F : ℝ → ℂ, (∀ t ∈ g.set E, HasDerivAt F (gFn inp Y t) t) ∧
        ∀ ℓ, ContLogAlg a Y (g.set E) Z ℓ →
          (∀ t ∈ g.set E \ Z, ∀ᶠ y in 𝓝 t, F y - algAntiFn a Y ℓ y = F t - algAntiFn a Y ℓ t) ∧
          ∀ t₁ ∈ g.set E \ Z, ∀ t₂ ∈ g.set E \ Z,
            (F t₂ - algAntiFn a Y ℓ t₂) - (F t₁ - algAntiFn a Y ℓ t₁) ∈ algJumpLattice a :=
  @_root_.Risch.Analytic.AC4.interval_gap
example : type_of% @interval_gap = type_of% @_root_.Risch.Analytic.AC4.interval_gap := rfl
#same_binders interval_gap _root_.Risch.Analytic.AC4.interval_gap
-- logs_exist_gap
theorem logs_exist_gap :
    ∀ {inp : AlgInput} (a : AlgAntider2) {w : SepWit} {E : PQ} {gs : List Gap}
    (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs) {Y : ℂ → ℂ} (hY : BranchAlong inp.C (g.set E) Y),
    ∃ ℓ, ContLogAlg a Y (g.set E) (exclAlg a Y (g.set E)) ℓ :=
  @_root_.Risch.Analytic.AC4.logs_exist_gap
example : type_of% @logs_exist_gap = type_of% @_root_.Risch.Analytic.AC4.logs_exist_gap := rfl
#same_binders logs_exist_gap _root_.Risch.Analytic.AC4.logs_exist_gap
-- notElementary_gap
theorem notElementary_gap :
    ∀ {inp : AlgInput}
    (h : ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
      [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L), (AlgResult2.notElementary : AlgResult2 inp).Holds R)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    {Y : ℂ → ℂ} (hY : BranchAlong inp.C (g.set E) Y),
    ¬ ∃ F : ℂ → ℂ, ElementaryOn (g.set E) F ∧ ∀ t ∈ g.set E, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = gFn inp Y z :=
  @_root_.Risch.Analytic.AC4.notElementary_gap
example : type_of% @notElementary_gap = type_of% @_root_.Risch.Analytic.AC4.notElementary_gap := rfl
#same_binders notElementary_gap _root_.Risch.Analytic.AC4.notElementary_gap
-- interval_gap_M3
theorem interval_gap_M3 :
    ∀ {inp : AlgInput} (hv : inp.C.Valid = true) (a : AlgAntider2)
    (h3 : Risch.AlgC.M3.integrateM3 inp = .integral a)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    {c : ℂ} (hc : (fibreC inp.C ((g.sample : ℚ) : ℝ)).IsRoot c),
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ Y ((g.sample : ℚ) : ℝ) = c ∧
      ∃ F : ℝ → ℂ, (∀ t ∈ g.set E, HasDerivAt F (gFn inp Y t) t) ∧
        ∀ ℓ, ContLogAlg a Y (g.set E) (exclAlg a Y (g.set E)) ℓ →
          ∀ t₁ ∈ g.set E \ exclAlg a Y (g.set E), ∀ t₂ ∈ g.set E \ exclAlg a Y (g.set E),
            (F t₂ - algAntiFn a Y ℓ t₂) - (F t₁ - algAntiFn a Y ℓ t₁) ∈ algJumpLattice a :=
  @_root_.Risch.Analytic.AC4.interval_gap_M3
example : type_of% @interval_gap_M3 = type_of% @_root_.Risch.Analytic.AC4.interval_gap_M3 := rfl
#same_binders interval_gap_M3 _root_.Risch.Analytic.AC4.interval_gap_M3
-- interval_gap_M4
theorem interval_gap_M4 :
    ∀ {inp : AlgInput} (hv : inp.C.Valid = true) (a : AlgAntider2)
    (h4 : Risch.AlgC.M4.P8.integrateM4 inp = .integral a)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    {c : ℂ} (hc : (fibreC inp.C ((g.sample : ℚ) : ℝ)).IsRoot c),
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ Y ((g.sample : ℚ) : ℝ) = c ∧
      ∃ F : ℝ → ℂ, (∀ t ∈ g.set E, HasDerivAt F (gFn inp Y t) t) ∧
        ∀ ℓ, ContLogAlg a Y (g.set E) (exclAlg a Y (g.set E)) ℓ →
          ∀ t₁ ∈ g.set E \ exclAlg a Y (g.set E), ∀ t₂ ∈ g.set E \ exclAlg a Y (g.set E),
            (F t₂ - algAntiFn a Y ℓ t₂) - (F t₁ - algAntiFn a Y ℓ t₁) ∈ algJumpLattice a :=
  @_root_.Risch.Analytic.AC4.interval_gap_M4
example : type_of% @interval_gap_M4 = type_of% @_root_.Risch.Analytic.AC4.interval_gap_M4 := rfl
#same_binders interval_gap_M4 _root_.Risch.Analytic.AC4.interval_gap_M4
-- interval_gap_MC0
theorem interval_gap_MC0 :
    ∀ {inp : AlgInput} (hv : inp.C.Valid = true) (a : AlgAntider2)
    (h0 : Risch.GC.C6c.integrateMC0 inp = .integral a)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    {c : ℂ} (hc : (fibreC inp.C ((g.sample : ℚ) : ℝ)).IsRoot c),
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ Y ((g.sample : ℚ) : ℝ) = c ∧
      ∃ F : ℝ → ℂ, (∀ t ∈ g.set E, HasDerivAt F (gFn inp Y t) t) ∧
        ∀ ℓ, ContLogAlg a Y (g.set E) (exclAlg a Y (g.set E)) ℓ →
          ∀ t₁ ∈ g.set E \ exclAlg a Y (g.set E), ∀ t₂ ∈ g.set E \ exclAlg a Y (g.set E),
            (F t₂ - algAntiFn a Y ℓ t₂) - (F t₁ - algAntiFn a Y ℓ t₁) ∈ algJumpLattice a :=
  @_root_.Risch.Analytic.AC4.interval_gap_MC0
example : type_of% @interval_gap_MC0 = type_of% @_root_.Risch.Analytic.AC4.interval_gap_MC0 := rfl
#same_binders interval_gap_MC0 _root_.Risch.Analytic.AC4.interval_gap_MC0
-- notElementary_gap_runs
theorem notElementary_gap_runs :
    ∀ {inp : AlgInput}
    (hr : Risch.AlgC.M3.integrateM3 inp = .notElementary ∨ Risch.AlgC.M4.P8.integrateM4 inp = .notElementary ∨
      Risch.GC.C6c.integrateMC0 inp = .notElementary)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    {Y : ℂ → ℂ} (hY : BranchAlong inp.C (g.set E) Y),
    ¬ ∃ F : ℂ → ℂ, ElementaryOn (g.set E) F ∧ ∀ t ∈ g.set E, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = gFn inp Y z :=
  @_root_.Risch.Analytic.AC4.notElementary_gap_runs
example : type_of% @notElementary_gap_runs = type_of% @_root_.Risch.Analytic.AC4.notElementary_gap_runs := rfl
#same_binders notElementary_gap_runs _root_.Risch.Analytic.AC4.notElementary_gap_runs
-- branchAlong_real
theorem branchAlong_real :
    ∀ {C : Curve} {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hsep : ∀ t ∈ J, (fibreC C t).Separable) {Y : ℂ → ℂ} (hY : BranchAlong C J Y) {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (hre : (Y t₀).im = 0),
    ∀ t ∈ J, (Y t).im = 0 :=
  @_root_.Risch.Analytic.AC4.branchAlong_real
example : type_of% @branchAlong_real = type_of% @_root_.Risch.Analytic.AC4.branchAlong_real := rfl
#same_binders branchAlong_real _root_.Risch.Analytic.AC4.branchAlong_real
-- real_branch_exists
theorem real_branch_exists :
    ∀ (inp : AlgInput) (hv : inp.C.Valid = true) {J : Set ℝ} (hJo : IsOpen J)
    (hJc : IsPreconnected J) (hsep : ∀ t ∈ J, (fibreC inp.C t).Separable) {t₀ : ℝ} (ht₀ : t₀ ∈ J) {c : ℝ}
    (hc : (fibreC inp.C t₀).IsRoot (c : ℂ)),
    ∃ Y : ℂ → ℂ, BranchAlong inp.C J Y ∧ Y t₀ = c ∧ ∀ t ∈ J, (Y t).im = 0 :=
  @_root_.Risch.Analytic.AC4.real_branch_exists
example : type_of% @real_branch_exists = type_of% @_root_.Risch.Analytic.AC4.real_branch_exists := rfl
#same_binders real_branch_exists _root_.Risch.Analytic.AC4.real_branch_exists
-- positive_root_along
theorem positive_root_along :
    ∀ {inp : AlgInput} {T : PQ} (hT : Risch.G5.superF inp.C = some T) {J : Set ℝ}
    (hJo : IsOpen J) (hJc : IsPreconnected J) (hpos : ∀ t ∈ J, 0 < (toR T).eval t),
    ∃ Y : ℂ → ℂ, BranchAlong inp.C J Y ∧ ∀ t ∈ J, Y t = (((toR T).eval t) ^ ((1 : ℝ) / inp.C.n) : ℝ) :=
  @_root_.Risch.Analytic.AC4.positive_root_along
example : type_of% @positive_root_along = type_of% @_root_.Risch.Analytic.AC4.positive_root_along := rfl
#same_binders positive_root_along _root_.Risch.Analytic.AC4.positive_root_along

-- Part 2 (signed off 2026-12-19, §17.6)
-- D-CA: `ContArgAlg`
example (a : AlgAntider2) (Y : ℂ → ℂ) (J Z : Set ℝ) (θ : PQ × List (PQ × AElt) → ℂ → PQ × AElt → ℝ → ℝ) :
    ContArgAlg a Y J Z θ = ∀ b ∈ a.blocks, ∀ ρ ∈ Risch.GCInt.rootsZ ℂ b.1, ∀ cu ∈ b.2,
      ContinuousOn (θ b ρ cu) (J \ Z) ∧
        ∀ t ∈ J \ Z, evalFn ρ cu.2 Y t = ‖evalFn ρ cu.2 Y t‖ * Complex.exp (θ b ρ cu t * Complex.I) := rfl
-- D-RA: `realAlgFn`
example (a : AlgAntider2) (Y : ℂ → ℂ) (θ : PQ × List (PQ × AElt) → ℂ → PQ × AElt → ℝ → ℝ) (t : ℝ) :
    realAlgFn a Y θ t = (evalFn 0 a.v Y t).re + (a.blocks.map fun b => ∑ ρ ∈ Risch.GCInt.rootsZ ℂ b.1,
      (b.2.map fun cu => (Risch.AlgC.cval ρ cu.1).re * Real.log ‖evalFn ρ cu.2 Y t‖ -
        (Risch.AlgC.cval ρ cu.1).im * θ b ρ cu t).sum).sum := rfl
-- D-RJ: `realJumpLattice`
example (a : AlgAntider2) : realJumpLattice a = AddSubgroup.closure {w | ∃ b ∈ a.blocks,
    ∃ ρ ∈ Risch.GCInt.rootsZ ℂ b.1, ∃ cu ∈ b.2, w = -(2 * Real.pi) * (Risch.AlgC.cval ρ cu.1).im} := rfl

-- real_interval_gap
theorem real_interval_gap :
    ∀ {inp : AlgInput} (a : AlgAntider2)
    (h : ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
      [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L), (AlgResult2.integral a).Holds R)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    {Y : ℂ → ℂ} (hY : BranchAlong inp.C (g.set E) Y) (hre : ∀ t ∈ g.set E, (Y t).im = 0),
    let Z := exclAlg a Y (g.set E)
    (∀ t ∈ g.set E, (gFn inp Y t).im = 0) ∧
    ∃ F : ℝ → ℝ, (∀ t ∈ g.set E, HasDerivAt F (gFn inp Y t).re t) ∧
      ∀ θ, ContArgAlg a Y (g.set E) Z θ →
        (∀ t ∈ g.set E \ Z, ∀ᶠ y in 𝓝 t, F y - realAlgFn a Y θ y = F t - realAlgFn a Y θ t) ∧
        ∀ t₁ ∈ g.set E \ Z, ∀ t₂ ∈ g.set E \ Z,
          (F t₂ - realAlgFn a Y θ t₂) - (F t₁ - realAlgFn a Y θ t₁) ∈ realJumpLattice a :=
  @_root_.Risch.Analytic.AC4.real_interval_gap
example : type_of% @real_interval_gap = type_of% @_root_.Risch.Analytic.AC4.real_interval_gap := rfl
#same_binders real_interval_gap _root_.Risch.Analytic.AC4.real_interval_gap
-- args_exist_gap
theorem args_exist_gap :
    ∀ {inp : AlgInput} (a : AlgAntider2) {w : SepWit} {E : PQ} {gs : List Gap}
    (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs) {Y : ℂ → ℂ} (hY : BranchAlong inp.C (g.set E) Y),
    ∃ θ, ContArgAlg a Y (g.set E) (exclAlg a Y (g.set E)) θ :=
  @_root_.Risch.Analytic.AC4.args_exist_gap
example : type_of% @args_exist_gap = type_of% @_root_.Risch.Analytic.AC4.args_exist_gap := rfl
#same_binders args_exist_gap _root_.Risch.Analytic.AC4.args_exist_gap
-- real_interval_gap_runs
theorem real_interval_gap_runs :
    ∀ {inp : AlgInput} (hv : inp.C.Valid = true) (a : AlgAntider2)
    (hr : Risch.AlgC.M3.integrateM3 inp = .integral a ∨ Risch.AlgC.M4.P8.integrateM4 inp = .integral a ∨
      Risch.GC.C6c.integrateMC0 inp = .integral a)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    {c : ℝ} (hc : (fibreC inp.C ((g.sample : ℚ) : ℝ)).IsRoot (c : ℂ)),
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ Y ((g.sample : ℚ) : ℝ) = c ∧ (∀ t ∈ g.set E, (Y t).im = 0) ∧
      ∃ F : ℝ → ℝ, (∀ t ∈ g.set E, HasDerivAt F (gFn inp Y t).re t ∧ (gFn inp Y t).im = 0) ∧
        ∀ θ, ContArgAlg a Y (g.set E) (exclAlg a Y (g.set E)) θ →
          ∀ t₁ ∈ g.set E \ exclAlg a Y (g.set E), ∀ t₂ ∈ g.set E \ exclAlg a Y (g.set E),
            (F t₂ - realAlgFn a Y θ t₂) - (F t₁ - realAlgFn a Y θ t₁) ∈ realJumpLattice a :=
  @_root_.Risch.Analytic.AC4.real_interval_gap_runs
example : type_of% @real_interval_gap_runs = type_of% @_root_.Risch.Analytic.AC4.real_interval_gap_runs := rfl
#same_binders real_interval_gap_runs _root_.Risch.Analytic.AC4.real_interval_gap_runs

end Adr68CheckAC4

namespace Adr68CheckAC4P3

open Risch Risch.G0 Risch.Build Risch.Route Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.Analytic Risch.Analytic.AC2
  Risch.Analytic.AC4 Risch.Analytic.A8 Risch.Analytic.AC1 Risch.C7a Risch.Sturm Risch.Interval Risch.GCRoute
  Risch.Analytic.AC4.P3 Polynomial Filter Topology
open scoped Differential

-- D-P3a, D-P3q, D-P3f: `aAt`, `qAt`, `evalXY`
example (p : XYProblem) (t : ℝ) : aAt p t = (toR p.a.1.num).eval t / (toR p.a.1.den).eval t := rfl
example (p : XYProblem) (t : ℝ) : qAt p t = (toR p.a.1.den).eval t := rfl
example (F : List PQ) (t c : ℝ) :
    evalXY F t c = ((List.range F.length).map fun i => (toR (F.getD i 0)).eval t * c ^ i).sum := rfl
-- D-P3r: `realExpLog` (the zero derivation, as a local instance)
example : (letI : Differential ℝ := ⟨0⟩; realExpLog.A) = ⊤ := rfl
example : (letI : Differential ℝ := ⟨0⟩; realExpLog.P) = Set.Ioi 0 := rfl
example : (letI : Differential ℝ := ⟨0⟩; realExpLog.E) = Real.exp := rfl
example : (letI : Differential ℝ := ⟨0⟩; realExpLog.Lg) = Real.log := rfl

-- real_reading_form3
theorem real_reading_form3 :
    ∀ {e : Expr} {p : XYProblem} (hp : toXY e = some p) {inp : AlgInput}
    (hi : inpOf3 p = some inp) (hs : checkSrc3 p inp = true) (a : AlgAntider2) (ha : runC7a inp = .integral a)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    (hpos : 0 < aAt p ((g.sample : ℚ) : ℝ)),
    (∀ t ∈ g.set E, 0 < aAt p t) ∧
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧
      (∀ t ∈ g.set E, Y t = ((qAt p t * aAt p t ^ ((1 : ℝ) / p.n) : ℝ) : ℂ)) ∧
      ∃ F : ℝ → ℝ, (∀ t ∈ g.set E, HasDerivAt F (gFn inp Y t).re t) ∧
        (∀ t ∈ g.set E, (Risch.Printed.DExpr.ofExpr e).DefinedAt (fun _ => 0) t →
          (gFn inp Y t).re = realValAt t e) ∧
        ∀ θ, ContArgAlg a Y (g.set E) (exclAlg a Y (g.set E)) θ →
          ∀ t₁ ∈ g.set E \ exclAlg a Y (g.set E), ∀ t₂ ∈ g.set E \ exclAlg a Y (g.set E),
            (F t₂ - realAlgFn a Y θ t₂) - (F t₁ - realAlgFn a Y θ t₁) ∈ realJumpLattice a :=
  @_root_.Risch.Analytic.AC4.P3.real_reading_form3
example : type_of% @real_reading_form3 = type_of% @_root_.Risch.Analytic.AC4.P3.real_reading_form3 := rfl
#same_binders real_reading_form3 _root_.Risch.Analytic.AC4.P3.real_reading_form3

-- notElementary_form3
theorem notElementary_form3 :
    ∀ {e : Expr} {p : XYProblem} (hp : toXY e = some p) {inp : AlgInput}
    (hi : inpOf3 p = some inp) (hs : checkSrc3 p inp = true) (ha : runC7a inp = .notElementary)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    (hpos : 0 < aAt p ((g.sample : ℚ) : ℝ)),
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧
      (∀ t ∈ g.set E, Y t = ((qAt p t * aAt p t ^ ((1 : ℝ) / p.n) : ℝ) : ℂ)) ∧
      (∀ t ∈ g.set E, (Risch.Printed.DExpr.ofExpr e).DefinedAt (fun _ => 0) t →
          (gFn inp Y t).re = realValAt t e) ∧
      ¬ ∃ F : ℂ → ℂ, ElementaryOn (g.set E) F ∧ ∀ t ∈ g.set E, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = gFn inp Y z :=
  @_root_.Risch.Analytic.AC4.P3.notElementary_form3
example : type_of% @notElementary_form3 = type_of% @_root_.Risch.Analytic.AC4.P3.notElementary_form3 := rfl
#same_binders notElementary_form3 _root_.Risch.Analytic.AC4.P3.notElementary_form3

-- real_reading_form12
theorem real_reading_form12 :
    ∀ {F rNum : List PQ} {rDen : PQ} {r : XYExpr} (hr : rOfXY F r = some (rNum, rDen))
    {inp : AlgInput} {aF : PQ} (hm : monicModel F rNum rDen = some (inp, aF)) (a : AlgAntider2)
    (ha : runC7a inp = .integral a) {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs))
    {g : Gap} (hg : g ∈ gs) (haF : ∀ t ∈ g.set E, (toR aF).eval t ≠ 0) {c : ℝ}
    (hc : evalXY F ((g.sample : ℚ) : ℝ) c = 0),
    ∃ y : ℝ → ℝ, ContinuousOn y (g.set E) ∧ y ((g.sample : ℚ) : ℝ) = c ∧ (∀ t ∈ g.set E, evalXY F t (y t) = 0) ∧
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ (∀ t ∈ g.set E, Y t = (((toR aF).eval t * y t : ℝ) : ℂ)) ∧
      ∃ Fn : ℝ → ℝ, (∀ t ∈ g.set E, HasDerivAt Fn (gFn inp Y t).re t) ∧
        (∀ t ∈ g.set E, XYDef (t : ℝ) (y t) (fun _ => 0) r → (gFn inp Y t).re = r.eval (t : ℝ) (y t) (fun _ => 0)) ∧
        ∀ θ, ContArgAlg a Y (g.set E) (exclAlg a Y (g.set E)) θ →
          ∀ t₁ ∈ g.set E \ exclAlg a Y (g.set E), ∀ t₂ ∈ g.set E \ exclAlg a Y (g.set E),
            (Fn t₂ - realAlgFn a Y θ t₂) - (Fn t₁ - realAlgFn a Y θ t₁) ∈ realJumpLattice a :=
  @_root_.Risch.Analytic.AC4.P3.real_reading_form12
example : type_of% @real_reading_form12 = type_of% @_root_.Risch.Analytic.AC4.P3.real_reading_form12 := rfl
#same_binders real_reading_form12 _root_.Risch.Analytic.AC4.P3.real_reading_form12

-- notElementary_form12
theorem notElementary_form12 :
    ∀ {F rNum : List PQ} {rDen : PQ} {r : XYExpr} (hr : rOfXY F r = some (rNum, rDen))
    {inp : AlgInput} {aF : PQ} (hm : monicModel F rNum rDen = some (inp, aF)) (ha : runC7a inp = .notElementary)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    (haF : ∀ t ∈ g.set E, (toR aF).eval t ≠ 0) {c : ℝ} (hc : evalXY F ((g.sample : ℚ) : ℝ) c = 0),
    ∃ y : ℝ → ℝ, ContinuousOn y (g.set E) ∧ y ((g.sample : ℚ) : ℝ) = c ∧ (∀ t ∈ g.set E, evalXY F t (y t) = 0) ∧
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ (∀ t ∈ g.set E, Y t = (((toR aF).eval t * y t : ℝ) : ℂ)) ∧
      (∀ t ∈ g.set E, XYDef (t : ℝ) (y t) (fun _ => 0) r → (gFn inp Y t).re = r.eval (t : ℝ) (y t) (fun _ => 0)) ∧
      ¬ ∃ Fn : ℂ → ℂ, ElementaryOn (g.set E) Fn ∧
        ∀ t ∈ g.set E, ∀ᶠ z in 𝓝 (t : ℂ), deriv Fn z = gFn inp Y z :=
  @_root_.Risch.Analytic.AC4.P3.notElementary_form12
example : type_of% @notElementary_form12 = type_of% @_root_.Risch.Analytic.AC4.P3.notElementary_form12 := rfl
#same_binders notElementary_form12 _root_.Risch.Analytic.AC4.P3.notElementary_form12

end Adr68CheckAC4P3

/-! ## ADR 0068 AC-4 §17.14: AC4-MC, interval readings for `integrateMC` -/

namespace Adr68CheckAC4MC

open Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.Analytic Risch.Analytic.AC2 Risch.Analytic.AC4 Risch.Analytic.A8
  Risch.Analytic.AC1 Polynomial Filter Topology
open scoped Differential

-- interval_gap_MC
theorem interval_gap_MC :
    ∀ {inp : AlgInput} (hv : inp.C.Valid = true) (a : AlgAntider2)
    (h : Risch.GC.C6c7.integrateMC inp = .integral a)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    {c : ℂ} (hc : (fibreC inp.C ((g.sample : ℚ) : ℝ)).IsRoot c),
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ Y ((g.sample : ℚ) : ℝ) = c ∧
      ∃ F : ℝ → ℂ, (∀ t ∈ g.set E, HasDerivAt F (gFn inp Y t) t) ∧
        ∀ ℓ, ContLogAlg a Y (g.set E) (exclAlg a Y (g.set E)) ℓ →
          ∀ t₁ ∈ g.set E \ exclAlg a Y (g.set E), ∀ t₂ ∈ g.set E \ exclAlg a Y (g.set E),
            (F t₂ - algAntiFn a Y ℓ t₂) - (F t₁ - algAntiFn a Y ℓ t₁) ∈ algJumpLattice a :=
  @_root_.Risch.Analytic.AC4.interval_gap_MC
example : type_of% @interval_gap_MC = type_of% @_root_.Risch.Analytic.AC4.interval_gap_MC := rfl
#same_binders interval_gap_MC _root_.Risch.Analytic.AC4.interval_gap_MC

-- notElementary_gap_MC
theorem notElementary_gap_MC :
    ∀ {inp : AlgInput} (h : Risch.GC.C6c7.integrateMC inp = .notElementary)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    {Y : ℂ → ℂ} (hY : BranchAlong inp.C (g.set E) Y),
    ¬ ∃ F : ℂ → ℂ, ElementaryOn (g.set E) F ∧ ∀ t ∈ g.set E, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = gFn inp Y z :=
  @_root_.Risch.Analytic.AC4.notElementary_gap_MC
example : type_of% @notElementary_gap_MC = type_of% @_root_.Risch.Analytic.AC4.notElementary_gap_MC := rfl
#same_binders notElementary_gap_MC _root_.Risch.Analytic.AC4.notElementary_gap_MC

-- real_interval_gap_MC
theorem real_interval_gap_MC :
    ∀ {inp : AlgInput} (hv : inp.C.Valid = true) (a : AlgAntider2)
    (h : Risch.GC.C6c7.integrateMC inp = .integral a)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    {c : ℝ} (hc : (fibreC inp.C ((g.sample : ℚ) : ℝ)).IsRoot (c : ℂ)),
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ Y ((g.sample : ℚ) : ℝ) = c ∧ (∀ t ∈ g.set E, (Y t).im = 0) ∧
      ∃ F : ℝ → ℝ, (∀ t ∈ g.set E, HasDerivAt F (gFn inp Y t).re t ∧ (gFn inp Y t).im = 0) ∧
        ∀ θ, ContArgAlg a Y (g.set E) (exclAlg a Y (g.set E)) θ →
          ∀ t₁ ∈ g.set E \ exclAlg a Y (g.set E), ∀ t₂ ∈ g.set E \ exclAlg a Y (g.set E),
            (F t₂ - realAlgFn a Y θ t₂) - (F t₁ - realAlgFn a Y θ t₁) ∈ realJumpLattice a :=
  @_root_.Risch.Analytic.AC4.real_interval_gap_MC
example : type_of% @real_interval_gap_MC = type_of% @_root_.Risch.Analytic.AC4.real_interval_gap_MC := rfl
#same_binders real_interval_gap_MC _root_.Risch.Analytic.AC4.real_interval_gap_MC

end Adr68CheckAC4MC

/-! ## ADR 0068 step (1), EP (§17.17, signed off §17.18): endpoint integrability -/

namespace Adr68CheckEP

universe u

open Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.Analytic Risch.Analytic.AC2 Risch.Analytic.AC4 Risch.Analytic.A8
  Risch.Analytic.AC1 Risch.Analytic.AC4.P3 Risch.Analytic.AC4.EP Risch.Build Risch.Sturm Polynomial Filter Topology
  MeasureTheory Set Risch.C7a Risch.Route Risch.G0 Risch.GCRoute Risch.Interval
open scoped Differential

-- D-EC1: `EndCert` (witnesses only)
example : type_of% @EndCert.mk =
    (List PQ → List PQ → PQ → PQ → PQ → PQ → ℕ → PQ → PQ → PQ → List ℕ → List PQ → EndCert) := rfl
example (w : EndCert) : w = ⟨w.G, w.H, w.s, w.sE, w.su, w.sv, w.d, w.q, w.qu, w.qv, w.j, w.qs⟩ := rfl
-- `bPow`, `endLhs`, `rootInCell`
example (p : List PQ) : bPow p 0 = [1] := rfl
example (p : List PQ) (k : ℕ) : bPow p (k + 1) = bMul (bPow p k) p := rfl
example (inp : AlgInput) (G : List PQ) : endLhs inp G = (let n := G.length - 1
    (List.range (n + 1)).foldr
      (fun k acc => bAdd (bScale (G.getD k 0 * inp.den ^ (n - k)) (bPow inp.num k)) acc) []) := rfl
example (s : PQ) (r : ℚ) : rootInCell s (.pt r) = (s.eval r == 0) := rfl
example (s : PQ) (l u : ℚ) : rootInCell s (.ivl l u) = decide (s.eval l * s.eval u < 0) := rfl
-- D-EC2: `checkEnd`
example (inp : AlgInput) (E : PQ) (c : Cell) (w : EndCert) : checkEnd inp E c w = (let n := w.G.length - 1
    decide (1 ≤ n) && w.G.getLastD 0 != 0 &&
    (bAdd (endLhs inp w.G) (bScale (-1) (bMul w.H (curveList inp.C)))).all (· == 0) &&
    E == w.s * w.sE && w.su * w.s + w.sv * CompPoly.CPolynomial.derivative w.s == 1 && rootInCell w.s c &&
    w.G.getLastD 0 == w.s ^ w.d * w.q && w.qu * w.s + w.qv * w.q == 1 &&
    w.j.length == n && w.qs.length == n &&
    (List.range n).all fun k =>
      w.G.getD k 0 == w.s ^ w.j.getD k 0 * w.qs.getD k 0 &&
      (w.G.getD k 0 == 0 || decide (w.d < w.j.getD k 0 + (n - k)))) := rfl

-- limit_left_of_integrable
theorem limit_left_of_integrable :
    ∀ {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {F f : ℝ → V} {a b : ℝ} (hab : a < b)
    (hF : ∀ t ∈ Ioo a b, HasDerivAt F (f t) t) (hi : ∀ c ∈ Ioo a b, IntervalIntegrable f volume a c),
    ∃ L, Tendsto F (𝓝[>] a) (𝓝 L) ∧ ∀ c ∈ Ioo a b, ∫ t in a..c, f t = F c - L :=
  @_root_.Risch.Analytic.AC4.EP.limit_left_of_integrable
example : type_of% @limit_left_of_integrable.{u} = type_of% @_root_.Risch.Analytic.AC4.EP.limit_left_of_integrable.{u} := rfl
#same_binders limit_left_of_integrable _root_.Risch.Analytic.AC4.EP.limit_left_of_integrable

-- limit_right_of_integrable
theorem limit_right_of_integrable :
    ∀ {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {F f : ℝ → V} {a b : ℝ} (hab : a < b)
    (hF : ∀ t ∈ Ioo a b, HasDerivAt F (f t) t) (hi : ∀ c ∈ Ioo a b, IntervalIntegrable f volume c b),
    ∃ L, Tendsto F (𝓝[<] b) (𝓝 L) ∧ ∀ c ∈ Ioo a b, ∫ t in c..b, f t = L - F c :=
  @_root_.Risch.Analytic.AC4.EP.limit_right_of_integrable
example : type_of% @limit_right_of_integrable.{u} = type_of% @_root_.Risch.Analytic.AC4.EP.limit_right_of_integrable.{u} := rfl
#same_binders limit_right_of_integrable _root_.Risch.Analytic.AC4.EP.limit_right_of_integrable

-- fujiwara
theorem fujiwara :
    ∀ {n : ℕ} (c : ℕ → ℂ) (hn : c n ≠ 0) {M : ℝ} (hM : 0 ≤ M) (hc : ∀ k < n, ‖c k / c n‖ ≤ M ^ (n - k)) {z : ℂ}
    (hz : ∑ k ∈ Finset.range (n + 1), c k * z ^ k = 0),
    ‖z‖ ≤ 2 * M :=
  @_root_.Risch.Analytic.AC4.EP.fujiwara
example : type_of% @fujiwara = type_of% @_root_.Risch.Analytic.AC4.EP.fujiwara := rfl
#same_binders fujiwara _root_.Risch.Analytic.AC4.EP.fujiwara

-- integrable_left_of_bound
theorem integrable_left_of_bound :
    ∀ {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {f : ℝ → V} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Ioo a b)) {δ K α : ℝ} (hδ : 0 < δ) (hα : α < 1)
    (hb : ∀ t ∈ Ioo a b, t - a < δ → ‖f t‖ ≤ K * (t - a) ^ (-α)),
    ∀ c ∈ Ioo a b, IntervalIntegrable f volume a c :=
  @_root_.Risch.Analytic.AC4.EP.integrable_left_of_bound
example : type_of% @integrable_left_of_bound.{u} = type_of% @_root_.Risch.Analytic.AC4.EP.integrable_left_of_bound.{u} := rfl
#same_binders integrable_left_of_bound _root_.Risch.Analytic.AC4.EP.integrable_left_of_bound

-- integrable_right_of_bound
theorem integrable_right_of_bound :
    ∀ {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {f : ℝ → V} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Ioo a b)) {δ K α : ℝ} (hδ : 0 < δ) (hα : α < 1)
    (hb : ∀ t ∈ Ioo a b, b - t < δ → ‖f t‖ ≤ K * (b - t) ^ (-α)),
    ∀ c ∈ Ioo a b, IntervalIntegrable f volume c b :=
  @_root_.Risch.Analytic.AC4.EP.integrable_right_of_bound
example : type_of% @integrable_right_of_bound.{u} = type_of% @_root_.Risch.Analytic.AC4.EP.integrable_right_of_bound.{u} := rfl
#same_binders integrable_right_of_bound _root_.Risch.Analytic.AC4.EP.integrable_right_of_bound

-- checkEnd_bound
theorem checkEnd_bound :
    ∀ {inp : AlgInput} {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap}
    (hg : g ∈ gs) {c : Cell} (hc : g.lo = some c ∨ g.hi = some c) {cert : EndCert}
    (hce : checkEnd inp E c cert = true),
    ∃ δ > 0, ∃ K α : ℝ, α < 1 ∧ ∀ Y : ℂ → ℂ, ∀ t ∈ g.set E, |t - cellRoot E c| < δ →
      (fibreC inp.C t).IsRoot (Y t) → ‖gFn inp Y t‖ ≤ K * |t - cellRoot E c| ^ (-α) :=
  @_root_.Risch.Analytic.AC4.EP.checkEnd_bound
example : type_of% @checkEnd_bound = type_of% @_root_.Risch.Analytic.AC4.EP.checkEnd_bound := rfl
#same_binders checkEnd_bound _root_.Risch.Analytic.AC4.EP.checkEnd_bound

-- endpoint_left_MC
theorem endpoint_left_MC :
    ∀ {inp : AlgInput} (hv : inp.C.Valid = true) (a : AlgAntider2) (h : Risch.GC.C6c7.integrateMC inp = .integral a)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs) {c : ℝ}
    (hc : (fibreC inp.C ((g.sample : ℚ) : ℝ)).IsRoot (c : ℂ)) {cl : Cell} (hlo : g.lo = some cl) {cert : EndCert}
    (hce : checkEnd inp E cl cert = true),
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ Y ((g.sample : ℚ) : ℝ) = c ∧ (∀ t ∈ g.set E, (Y t).im = 0) ∧
      ∃ F : ℝ → ℝ, (∀ t ∈ g.set E, HasDerivAt F (gFn inp Y t).re t) ∧
        ∃ L : ℝ, Tendsto F (𝓝[>] (cellRoot E cl)) (𝓝 L) ∧
          ∀ t ∈ g.set E, ∫ s in (cellRoot E cl)..t, (gFn inp Y s).re = F t - L :=
  @_root_.Risch.Analytic.AC4.EP.endpoint_left_MC
example : type_of% @endpoint_left_MC = type_of% @_root_.Risch.Analytic.AC4.EP.endpoint_left_MC := rfl
#same_binders endpoint_left_MC _root_.Risch.Analytic.AC4.EP.endpoint_left_MC

-- endpoint_right_MC
theorem endpoint_right_MC :
    ∀ {inp : AlgInput} (hv : inp.C.Valid = true) (a : AlgAntider2) (h : Risch.GC.C6c7.integrateMC inp = .integral a)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs) {c : ℝ}
    (hc : (fibreC inp.C ((g.sample : ℚ) : ℝ)).IsRoot (c : ℂ)) {cr : Cell} (hhi : g.hi = some cr) {cert : EndCert}
    (hce : checkEnd inp E cr cert = true),
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ Y ((g.sample : ℚ) : ℝ) = c ∧ (∀ t ∈ g.set E, (Y t).im = 0) ∧
      ∃ F : ℝ → ℝ, (∀ t ∈ g.set E, HasDerivAt F (gFn inp Y t).re t) ∧
        ∃ L : ℝ, Tendsto F (𝓝[<] (cellRoot E cr)) (𝓝 L) ∧
          ∀ t ∈ g.set E, ∫ s in t..(cellRoot E cr), (gFn inp Y s).re = L - F t :=
  @_root_.Risch.Analytic.AC4.EP.endpoint_right_MC
example : type_of% @endpoint_right_MC = type_of% @_root_.Risch.Analytic.AC4.EP.endpoint_right_MC := rfl
#same_binders endpoint_right_MC _root_.Risch.Analytic.AC4.EP.endpoint_right_MC

-- endpoint_left_form3
theorem endpoint_left_form3 :
    ∀ {e : Expr} {p : XYProblem} (hp : toXY e = some p) {inp : AlgInput} (hi : inpOf3 p = some inp)
    (hs : checkSrc3 p inp = true) {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap}
    (hg : g ∈ gs) (hpos : 0 < aAt p ((g.sample : ℚ) : ℝ))
    (hd : ∀ t ∈ g.set E, (Risch.Printed.DExpr.ofExpr e).DefinedAt (fun _ => 0) t) {cl : Cell} (hlo : g.lo = some cl)
    {cert : EndCert} (hce : checkEnd inp E cl cert = true) {F : ℝ → ℝ}
    (hF : ∀ t ∈ g.set E, HasDerivAt F (realValAt t e) t),
    ∃ L : ℝ, Tendsto F (𝓝[>] (cellRoot E cl)) (𝓝 L) ∧
      ∀ t ∈ g.set E, ∫ s in (cellRoot E cl)..t, realValAt s e = F t - L :=
  @_root_.Risch.Analytic.AC4.EP.endpoint_left_form3
example : type_of% @endpoint_left_form3 = type_of% @_root_.Risch.Analytic.AC4.EP.endpoint_left_form3 := rfl
#same_binders endpoint_left_form3 _root_.Risch.Analytic.AC4.EP.endpoint_left_form3

-- endpoint_right_form3
theorem endpoint_right_form3 :
    ∀ {e : Expr} {p : XYProblem} (hp : toXY e = some p) {inp : AlgInput} (hi : inpOf3 p = some inp)
    (hs : checkSrc3 p inp = true) {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap}
    (hg : g ∈ gs) (hpos : 0 < aAt p ((g.sample : ℚ) : ℝ))
    (hd : ∀ t ∈ g.set E, (Risch.Printed.DExpr.ofExpr e).DefinedAt (fun _ => 0) t) {cr : Cell} (hhi : g.hi = some cr)
    {cert : EndCert} (hce : checkEnd inp E cr cert = true) {F : ℝ → ℝ}
    (hF : ∀ t ∈ g.set E, HasDerivAt F (realValAt t e) t),
    ∃ L : ℝ, Tendsto F (𝓝[<] (cellRoot E cr)) (𝓝 L) ∧
      ∀ t ∈ g.set E, ∫ s in t..(cellRoot E cr), realValAt s e = L - F t :=
  @_root_.Risch.Analytic.AC4.EP.endpoint_right_form3
example : type_of% @endpoint_right_form3 = type_of% @_root_.Risch.Analytic.AC4.EP.endpoint_right_form3 := rfl
#same_binders endpoint_right_form3 _root_.Risch.Analytic.AC4.EP.endpoint_right_form3

end Adr68CheckEP
