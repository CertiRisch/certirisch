import Risch.Analytic.Coverage3c
import Risch.Analytic.Coverage4
import Risch.Analytic.Coverage4b

/-!
# ADR 0068's signed-off statements, part c (AC-3, AC-4 parts 1 and 2), machine-checked against the repository

Split from `Test/Adr68Statements.lean` (the lead, 2026-12-21: every part well under 70% of the 900 s self-test limit);
the sections, rows and pins moved unchanged. Negative control: `scripts/test_adr68c_statements.py`.

**Stage AC-3** (signed off 2026-12-14, §13.6; namespace `Adr68Check3`): body pins for D-US `UnitScales`, D-RC
`ResultE.certs` (with `AnsUnitScales`), D-NE `ResultE.isNotEl`, D-AGK `antiGermK` (with `rootsCK`, `rootArgK`,
`LogBrK`, `RootBrK`), `RealizesK`, `CertGerm`, D-IG `ResultE.IntGerm` (its `ranGen` case) and D-GK `realFormK`;
copies of AC-3a-S/C/U/I/N1, AC-3b-S/U/I and AC-3c-S.

**Stage AC-4 part 1** (signed off 2026-12-19, §17.3; namespace `Adr68CheckAC4`): body pins of D-B (`bAdd`, `bScale`,
`bMul`, `bDer`, `curveList`), D-SW (`SepWit`, `sepRes`, `checkSep`), D-GAP (`cellRoot`, `Gap`, `gapsOf`, `cellUpper`,
`cellLower`, `Gap.sample`, `Gap.set`) and D-IV `ac4Gaps`; copies of AC4-W, -G, -S, -E, -N, -M (four), -R, -RX, -P.
Part 2 (signed off 2026-12-19, §17.6): body pins of D-CA `ContArgAlg`, D-RA `realAlgFn`, D-RJ `realJumpLattice`;
copies of AC4-RF, -RA, -RM.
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

end
