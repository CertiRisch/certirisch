import Risch.S2b.HypIndep
import Risch.S2b.RadHyp
import Risch.S2b.IntegrateESound
import Risch.S2b.CompleteOn
import Risch.Analytic.Coverage
import Risch.Analytic.RealForm
import Risch.Analytic.Glue

/-!
# ADR 0068 AC-3 draft v1 (for sign-off): the parametric side

Definitions for sign-off: D-US `UnitScales`, D-RC `ResultE.certs`, D-NE `ResultE.isNotEl`,
D-AGK (`rootsCK`, `rootArgK`, `LogBrK`, `RootBrK`, `antiGermK`), D-IG `ResultE.IntGerm`,
D-GK `realFormK`.

Statements for sign-off: AC-3a-S/C/U/I/N1, AC-3b-S/U/I, AC-3c-S. Proofs are `sorry` in this draft except
the connecting lemma's parts (`ScaleCheck.lean`: `bstep_scale`, `bpass_scale`, `buildC_unitScales`,
`reached_scale_S2bIn`, proved).
-/

open Filter Topology

noncomputable section

namespace Risch.Analytic.AC3

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I Risch.Analytic Risch.S2b
open Risch.Build (ExpLog)
open Risch.Roots
open scoped Differential

variable {k : ℕ}

/-! ## AC-3a: `notElementary` as germs -/

/-- **D-US (for sign-off).** Every exp generator of the certificate has scale `1` (no tower rescale). -/
def UnitScales {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] (c : RepCertC K₀ K) : Prop :=
  ∀ pa ∈ c.visit, ∀ d cv q m, pa.2 = AnnC.genE d cv q m → d = 1

/-- Untrusted helper: a decision procedure for `UnitScales` (for `#guard`s). -/
def unitScalesB {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] (c : RepCertC K₀ K) : Bool :=
  c.visit.all fun pa => match pa.2 with | .genE d .. => d == 1 | _ => true

theorem unitScalesB_spec {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] (c : RepCertC K₀ K) :
    unitScalesB c = true ↔ UnitScales c := by
  sorry

/-- **D-RC (for sign-off).** The certificate an answer was run on (none for `viaP`, `refused`). -/
def _root_.Risch.S2b.ResultE.certs {rep : FQRep} {e₀ : ExprK (FQ k)} :
    ResultE rep e₀ → List (RepCertC (FQ k) (FQ (k + nEL e₀)))
  | .ranAbs c .. | .ranGen c .. | .ranAbsW c .. | .ranGenW c .. | .ranRel c .. => [c]
  | _ => []

/-- `UnitScales` for every certificate the answer was run on. -/
def _root_.Risch.S2b.ResultE.AnsUnitScales {rep : FQRep} {e₀ : ExprK (FQ k)} (res : ResultE rep e₀) :
    Prop :=
  ∀ c ∈ res.certs, UnitScales c

/-- **D-NE (for sign-off).** A `notElementary` answer, as `ResultE.Holds` reads it (`ranRel`: some part). -/
def _root_.Risch.S2b.ResultE.isNotEl {rep : FQRep} {e₀ : ExprK (FQ k)} : ResultE rep e₀ → Bool
  | .viaP _ _ _ .notElementary | .ranAbs _ _ _ _ _ _ .notElementary
  | .ranGen _ _ _ _ .notElementary | .ranAbsW _ _ _ _ _ _ .notElementary
  | .ranGenW _ _ _ _ .notElementary => true
  | .ranRel _ _ _ _ _ _ parts =>
    parts.any fun pr => match pr.2 with | .notElementary => true | _ => false
  | _ => false

/-- **AC-3a-S.** A unit-scale `notElementary` answer of `integrateE` (any parameters) whose hypothesis
holds in a structure on `M z₀` is non-elementary as germs at `z₀`. (The values-field restriction carries
every clause of `Hyp` except `CertInA`'s division clause, which unit scales make trivial: ADR 0068 §12.) -/
theorem integrateE_notElementary_germ (P : (m : ℕ) → RunParamsE (FQ m)) (rel : RelProp)
    (zr : ZeroRebuild k) (pp : PtProp) (kummer : Bool) (B : TowerBuilderFQ k) (rep : FQRep)
    (e₀ : ExprK (FQ k)) (hne : (integrateE P rel zr pp kummer B rep e₀).isNotEl = true)
    (hus : (integrateE P rel zr pp kummer B rep e₀).AnsUnitScales)
    (κ : FQ k →+* ℂ) (z₀ : ℂ) (S : ExpLog (M z₀))
    (hdef : e₀.Defined ((algebraMap ℂ (M z₀)).comp κ) S (X z₀))
    (hyp : (integrateE P rel zr pp kummer B rep e₀).Hyp κ S) :
    ¬ ∃ g : M z₀, IsElementaryGerm z₀ g ∧ g′ = e₀.eval ((algebraMap ℂ (M z₀)).comp κ) S (X z₀) := by
  sorry

/-- **AC-3a-C (the connecting lemma).** On `S2bIn` inputs every answer of `runE` has unit scales
(`reached_scale`: no reached choice rescales; `buildC_unitScales`; `runE`'s certificates are the builder's,
`zrDyn = zrNone`). -/
theorem runE_unitScales (rep : FQRep) (e₀ : ExprK (FQ k)) (hs : S2bIn e₀) :
    (runE (towerBuilderFQ k) rep true e₀).AnsUnitScales := by
  -- every certificate an answer carries is the builder's (`zrDyn = zrNone`)
  let Built : ResultE rep e₀ → Prop := fun res => ∀ c ∈ res.certs, (towerBuilderFQ k).build rep e₀ = .ok c
  have hrel : ∀ (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
      (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
        (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o) (hd : o.descent = none),
      (towerBuilderFQ k).build rep e₀ = .ok c →
      Built (integrateE.relRoute (fun m => E1b.RunParamsE.dyn (rootFinderFQ (k := m) rep)) relDyn ptDyn
        true rep e₀ c o h hd) := by
    intro c o h hd hb
    unfold integrateE.relRoute
    dsimp only
    repeat' split
    all_goals
      intro c' hc'
      simp only [ResultE.certs, List.mem_singleton, List.not_mem_nil] at hc'
      try (subst hc'; exact hb)
  have hfb : Built (integrateE.fromBuilder (fun m => E1b.RunParamsE.dyn (rootFinderFQ (k := m) rep))
      relDyn zrDyn ptDyn true (towerBuilderFQ k) rep e₀) := by
    unfold integrateE.fromBuilder
    dsimp only
    cases hb : (towerBuilderFQ k).build rep e₀ with
    | error w => intro c' hc'; simp [ResultE.certs] at hc'
    | ok c =>
      dsimp only
      split
      · intro c' hc'; simp [ResultE.certs] at hc'
      · next o h =>
        unfold integrateE.runCert
        dsimp only
        repeat' split
        all_goals first
          | exact hrel c o h ‹_› hb
          | (exfalso; simp_all [zrDyn, zrNone]; done)
          | (intro c' hc'
             simp only [ResultE.certs, List.mem_singleton, List.not_mem_nil] at hc'
             try (subst hc'; exact hb))
  have hB : Built (runE (towerBuilderFQ k) rep true e₀) := by
    show Built (integrateE _ _ _ _ _ _ _ _)
    unfold integrateE
    split
    · split
      · intro c' hc'; simp [ResultE.certs] at hc'
      · exact hfb
    · exact hfb
  intro c hc
  exact Risch.TB.W0.buildC_unitScales (hB c hc) (reached_scale_S2bIn rep e₀ hs)

/-- **AC-3a-U.** Unconditional on `viaP` and `ranAbs` answers in scope, at real parameter values. -/
theorem runE_notElementary_germ_U (rep : FQRep) (e₀ : ExprK (FQ k)) (hs : S2bIn e₀)
    (hne : (runE (towerBuilderFQ k) rep true e₀).isNotEl = true)
    (hcase : match runE (towerBuilderFQ k) rep true e₀ with
      | .viaP .. | .ranAbs .. => True
      | _ => False)
    (κ : FQ k →+* ℂ) (r : ℝ) (hκ : RealK κ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ))) :
    ¬ ∃ g : M (r : ℂ), IsElementaryGerm (r : ℂ) g ∧
      g′ = e₀.eval ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) := by
  sorry

/-- **AC-3a-I.** Under ledger independence (the Schanuel boundary), `ranGen` too (`hyp_real_indep`). -/
theorem runE_notElementary_germ_I (rep : FQRep) (e₀ : ExprK (FQ k)) (hs : S2bIn e₀)
    (hw : NoWitRun (cfFQ rep k (nEL e₀)) e₀)
    (hne : (runE (towerBuilderFQ k) rep true e₀).isNotEl = true)
    (hcase : match runE (towerBuilderFQ k) rep true e₀ with
      | .ranRel .. => False
      | _ => True)
    (κ : FQ k →+* ℂ) (r : ℝ) (hκ : RealK κ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hi : LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r) :
    ¬ ∃ g : M (r : ℂ), IsElementaryGerm (r : ℂ) g ∧
      g′ = e₀.eval ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) := by
  sorry

/-- **AC-3a-N1.** `ranRel` (radical) answers in scope, given their hypothesis at `cS r` (from N1's
`hypRad_of_N1` at the run's pass; the glue from the answer to that pass is the build's). -/
theorem runE_notElementary_germ_N1 (rep : FQRep) (e₀ : ExprK (FQ k)) (hs : S2bIn e₀)
    (hne : (runE (towerBuilderFQ k) rep true e₀).isNotEl = true)
    (κ : FQ k →+* ℂ) (r : ℝ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hyp : (runE (towerBuilderFQ k) rep true e₀).Hyp κ (cS r)) :
    ¬ ∃ g : M (r : ℂ), IsElementaryGerm (r : ℂ) g ∧
      g′ = e₀.eval ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) :=
  integrateE_notElementary_germ _ _ _ _ _ _ rep e₀ hne (runE_unitScales rep e₀ hs) κ _ (cS r) hdef hyp

/-! ## AC-3b: `integral` (a), the antiderivative germ, realization constructed -/

section AGK

variable (z₀ : ℂ) {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n}
  {f : LvlK K₀ n}

/-- The roots of a root sum's `R`, read by `κ'`, in `ℂ` (distinct). -/
def rootsCK (κ' : K₀ →+* ℂ) (rs : RootSumC K₀ (LvlK K₀ n)) : Finset ℂ :=
  open Classical in ((CompPoly.CPolynomial.toPoly rs.R).map κ').roots.toFinset

/-- `S_rs(α)` read through `φ`. -/
def rootArgK (φ : LvlK K₀ n →+* M z₀) (rs : RootSumC K₀ (LvlK K₀ n)) (α : ℂ) : M z₀ :=
  ((CompPoly.CPolynomial.toPoly rs.S).map φ).eval (algebraMap ℂ (M z₀) α)

/-- **D-AGK1.** Chosen local logarithms of the certificate's log arguments. -/
def LogBrK (φ : LvlK K₀ n →+* M z₀) (c : TowerIntegralCertK T f) (ℓ : LvlK K₀ n → M z₀) : Prop :=
  ∀ cu ∈ c.logs, ℓ cu.2 ∈ AnG z₀ ∧ expAn z₀ (ℓ cu.2) = φ cu.2

/-- **D-AGK2.** Chosen local logarithms of the root-sum terms. -/
def RootBrK (κ' : K₀ →+* ℂ) (φ : LvlK K₀ n →+* M z₀) (c : TowerIntegralCertK T f)
    (ρ : RootSumC K₀ (LvlK K₀ n) → ℂ → M z₀) : Prop :=
  ∀ rs ∈ c.roots, ∀ α ∈ rootsCK κ' rs, ρ rs α ∈ AnG z₀ ∧ expAn z₀ (ρ rs α) = rootArgK z₀ φ rs α

/-- **D-AGK (for sign-off).** A5a's `antiGerm` for `TowerIntegralCertK`, coefficients read by `κ'`:
`φ v + Σ κ'(cᵢ)·ℓ uᵢ + Σ_rs Σ_{α} α·ρ_rs(α)`. -/
def antiGermK (κ' : K₀ →+* ℂ) (φ : LvlK K₀ n →+* M z₀) (c : TowerIntegralCertK T f)
    (ℓ : LvlK K₀ n → M z₀) (ρ : RootSumC K₀ (LvlK K₀ n) → ℂ → M z₀) : M z₀ :=
  φ c.v + (c.logs.map fun cu => algebraMap ℂ (M z₀) (κ' cu.1) * ℓ cu.2).sum +
    (c.roots.map fun rs => ∑ α ∈ rootsCK κ' rs, algebraMap ℂ (M z₀) α * ρ rs α).sum

/-- A realization of `T` in `M z₀` over `κ'`, sending `top` to `g`. -/
def RealizesK (κ' : K₀ →+* ℂ) (T : TowerK K₀ n) (top : LvlK K₀ n) (g : M z₀)
    (φ : LvlK K₀ n →+* M z₀) : Prop :=
  (∀ a, φ (T.D a) = (φ a)′) ∧ (∀ c, φ (LvlK.cst n c) = algebraMap ℂ (M z₀) (κ' c)) ∧ φ top = g

/-- The certificate's germ claim: some realization sends `top` to `g`, and for every choice of local
branches the antiderivative germ differentiates to `g`. -/
def CertGerm (κ' : K₀ →+* ℂ) (T : TowerK K₀ n) (top : LvlK K₀ n) (c : TowerIntegralCertK T top)
    (g : M z₀) : Prop :=
  ∃ φ : LvlK K₀ n →+* M z₀, RealizesK z₀ κ' T top g φ ∧
    ∀ ℓ ρ, LogBrK z₀ φ c ℓ → RootBrK z₀ κ' φ c ρ → (antiGermK z₀ κ' φ c ℓ ρ)′ = g

end AGK

/-- **D-IG (for sign-off).** What an `integral` answer claims as germs at `z₀`: `viaP`, `ranAbs`
read by `κ`; `ranGen` by some `κ'` extending `κ`; every other answer claims nothing here. -/
def _root_.Risch.S2b.ResultE.IntGerm {rep : FQRep} {e₀ : ExprK (FQ k)} (κ : FQ k →+* ℂ) (z₀ : ℂ)
    (S : ExpLog (M z₀)) : ResultE rep e₀ → Prop
  | .viaP _ o _ (.integral c _) =>
    CertGerm z₀ κ o.T o.top c (e₀.eval ((algebraMap ℂ (M z₀)).comp κ) S (X z₀))
  | .ranAbs _ _ _ T₀ top₀ _ (.integral c _) =>
    CertGerm z₀ κ T₀ top₀ c (e₀.eval ((algebraMap ℂ (M z₀)).comp κ) S (X z₀))
  | .ranGen _ o _ _ (.integral c _) =>
    ∃ κ' : FQ (k + nEL e₀) →+* ℂ, (∀ c₀, κ' ((cfFQ rep k (nEL e₀)).ι c₀) = κ c₀) ∧
      CertGerm z₀ κ' o.T o.top c (e₀.eval ((algebraMap ℂ (M z₀)).comp κ) S (X z₀))
  | _ => True

/-- **AC-3b-S.** Given its hypothesis in a structure on `M z₀`, an `integral` answer of `integrateE`
(any parameters) is an antiderivative germ for some realization sending the integrand to `e₀`'s germ
(TB-S1/S2's realization in `M z₀` itself: no values-field restriction, so no unit-scale condition). -/
theorem integrateE_integral_germ (P : (m : ℕ) → RunParamsE (FQ m)) (rel : RelProp)
    (zr : ZeroRebuild k) (pp : PtProp) (kummer : Bool) (B : TowerBuilderFQ k) (rep : FQRep)
    (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (z₀ : ℂ) (S : ExpLog (M z₀))
    (hdef : e₀.Defined ((algebraMap ℂ (M z₀)).comp κ) S (X z₀))
    (hyp : (integrateE P rel zr pp kummer B rep e₀).Hyp κ S) :
    (integrateE P rel zr pp kummer B rep e₀).IntGerm κ z₀ S := by
  sorry

/-- **AC-3b-U.** Unconditional on `viaP`/`ranAbs` answers in scope at real parameter values. -/
theorem runE_integral_germ_U (rep : FQRep) (e₀ : ExprK (FQ k)) (hs : S2bIn e₀)
    (hcase : match runE (towerBuilderFQ k) rep true e₀ with
      | .viaP .. | .ranAbs .. => True
      | _ => False)
    (κ : FQ k →+* ℂ) (r : ℝ) (hκ : RealK κ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ))) :
    (runE (towerBuilderFQ k) rep true e₀).IntGerm κ (r : ℂ) (cS r) := by
  sorry

/-- **AC-3b-I.** Under ledger independence, `ranGen` too. -/
theorem runE_integral_germ_I (rep : FQRep) (e₀ : ExprK (FQ k))
    (hw : NoWitRun (cfFQ rep k (nEL e₀)) e₀)
    (hcase : match runE (towerBuilderFQ k) rep true e₀ with
      | .ranRel .. => False
      | _ => True)
    (κ : FQ k →+* ℂ) (r : ℝ) (hκ : RealK κ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hi : LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r) :
    (runE (towerBuilderFQ k) rep true e₀).IntGerm κ (r : ℂ) (cS r) := by
  sorry

/-! ## AC-3c: `integral` (b), the real form across an interval -/

section GK

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n}
  {f : LvlK K₀ n}

/-- **D-GK (for sign-off).** A6b's real form for `TowerIntegralCertK`, coefficients read by `κ'`
(real on `K₀`, `RealK κ'`, so `κ'(cᵢ)` is real):
`G_ℝ(t) = Re V(t) + Σ Re κ'(cᵢ)·log‖Uᵢ(t)‖ + Σ_rs Σ_α (Re α·log‖S_α(t)‖ − Im α·θ_α(t))`. -/
def realFormK (κ' : K₀ →+* ℂ) (c : TowerIntegralCertK T f) (V : ℝ → ℂ) (U : LvlK K₀ n → ℝ → ℂ)
    (S : RootSumC K₀ (LvlK K₀ n) → ℂ → ℝ → ℂ) (θ : RootSumC K₀ (LvlK K₀ n) → ℂ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (V t).re + (c.logs.map fun cu => (κ' cu.1).re * Real.log ‖U cu.2 t‖).sum +
    (c.roots.map fun rs => ∑ α ∈ rootsCK κ' rs,
      (α.re * Real.log ‖S rs α t‖ - α.im * θ rs α t)).sum

/-- **AC-3c-S (generic in the certificate, A6d's `realForm_cross_gen` pattern, A6c-U's shape).** For a
checked certificate over `K₀`, a real `κ'`, a family of differential ring homs `φ s` on an open
interval `J` that read constants through `κ'` and every element coherently (`CohF`, A6a's `run_gens`
for the run's maps), and a function `Fc` analytic on `J` whose germ is `φ s f`: there is a closed
discrete `Z` in `J` and representatives and continuous arguments on `J \ Z` such that `Re Fc` has an
antiderivative `F` on all of `J` with `F − G_ℝ` locally constant on `J \ Z`. -/
theorem realForm_cross_K (κ' : K₀ →+* ℂ) (hκ' : RealK κ') (c : TowerIntegralCertK T f)
    (hc : checkTowerIntegralK T f c = true) (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J)
    (φ : ∀ s : ℝ, s ∈ J → (LvlK K₀ n →+* M (s : ℂ)))
    (hφD : ∀ s hs a, φ s hs (T.D a) = (φ s hs a)′)
    (hφc : ∀ s hs c, φ s hs (LvlK.cst n c) = algebraMap ℂ (M (s : ℂ)) (κ' c))
    (hcoh : ∀ a : LvlK K₀ n, A6.CohF J fun s hs => φ s hs a)
    (Fc : ℂ → ℂ) (hF : ∀ s ∈ J, AnalyticAt ℂ Fc s)
    (htop : ∀ s (hs : s ∈ J), φ s hs f = mk (s : ℂ) Fc (hF s hs).meromorphicAt) :
    ∃ Z : Set ℝ, (∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ Z) ∧
      ∃ (V : ℝ → ℂ) (U : LvlK K₀ n → ℝ → ℂ) (S : RootSumC K₀ (LvlK K₀ n) → ℂ → ℝ → ℂ)
        (θ : RootSumC K₀ (LvlK K₀ n) → ℂ → ℝ → ℝ),
        A6b.RealRep (J \ Z) (fun s hs => φ s hs.1 c.v) V ∧
        (∀ cu ∈ c.logs, A6b.RealRep (J \ Z) (fun s hs => φ s hs.1 cu.2) (U cu.2)) ∧
        (∀ rs ∈ c.roots, ∀ α ∈ rootsCK κ' rs, A6b.RealRep (J \ Z)
          (fun s hs => rootArgK (s : ℂ) (φ s hs.1) rs α) (S rs α)) ∧
        (∀ rs ∈ c.roots, ∀ α ∈ rootsCK κ' rs, α.im ≠ 0 → A6b.ContArg (J \ Z) (S rs α) (θ rs α)) ∧
        ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (Fc t).re t) ∧
          ∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, F y - realFormK κ' c V U S θ y = F t - realFormK κ' c V U S θ t := by
  sorry

end GK

end Risch.Analytic.AC3
