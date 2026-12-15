import Risch.TB.Walk0
import Risch.TB.SF
import Risch.S2b.IntegrateE
import Risch.TB.S6Root
import Risch.S2b.HypIndep
import Risch.S2b.RadHyp
import Risch.S2b.IntegrateESound
import Risch.S2b.CompleteOn
import Risch.Analytic.Coverage
import Risch.Analytic.RealForm
import Risch.Analytic.Glue

namespace Risch.TB.W0
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Risch.S2.ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [Risch.S2.ConstSpan K]
variable {cf : BCfg K₀ K}

/-- An annotation's exp scale is the run's scale at its position. -/
def ScaleOK (rn : BRun K) (pa : ℕ × AnnC K) : Prop :=
  ∀ d cv q m, pa.2 = AnnC.genE d cv q m → d = lookD rn.scale pa.1 1

theorem logRw_scale {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K} {p : ℕ}
    {c : ExprK K} (h : bstep.logRw cf sub sub0 b p c = .go b') (rn : BRun K) :
    ∃ a, b'.anns = b.anns ++ [(p, a)] ∧ ScaleOK rn (p, a) := by
  unfold bstep.logRw at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals first
    | (obtain ⟨N', k', m', ha⟩ := logConstAnn_rwL ‹logConstAnn _ _ _ _ _ = Except.ok _›
       first
         | exact (‹∀ (N' : ℕ) (k' m' : List ℤ), _ = AnnC.rwL N' k' m' → False› _ _ _ ha).elim
         | exact ⟨_, (apply_fields h).2.1, fun d cv q m he => by rw [ha] at he; cases he⟩)
    | exact ⟨_, (apply_fields h).2.1, fun d cv q m he => nomatch he⟩

theorem bstep_scale {rn : BRun K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K}
    {p : ℕ} (h : bstep cf rn sub sub0 b p = .go b') :
    ∃ R, b'.anns = b.anns ++ R ∧ ∀ x ∈ R, ScaleOK rn x := by
  unfold bstep at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals try have hfold := ‹List.foldl _ _ _ = BR.go _›
  all_goals first
    | exact (‹∀ (b' : BSt K₀ K), _ = BR.go b' → False› _ h).elim
    | (rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
        exact (‹∀ (d : ℕ) (cv : List ℤ) (q : K) (m : List ℤ), _ = AnnC.genE d cv q m → False› _ _ _ _ hm).elim)
    | skip
  all_goals first
    | exact ⟨_, (apply_fields h).2.1, fun x hx => by
        rw [List.mem_singleton.mp hx]; exact fun d cv q m he => nomatch he⟩
    | (cases h
       have hap := ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _›
       refine ⟨_, (apply_fields hap).2.1, fun x hx => ?_⟩
       rw [List.mem_singleton.mp hx]
       intro d cv q m he
       rcases try_genE ‹(_ <|> _) = some _› with ⟨m', hm⟩ | ⟨m', hm⟩ <;> (rw [hm] at he; cases he; rfl))
    | (obtain ⟨a, h1, h2⟩ := logRw_scale h rn
       exact ⟨_, h1, by simpa using h2⟩)
    | skip
  all_goals
    have hfold' : List.foldl (pushF cf sub sub0 p rn) _ _ = _ := hfold
    rename_i bb _
    obtain ⟨⟨R0, hR0, hR0p, -, -⟩, -⟩ := pushF_fold_noW (cf := cf) _ _ p rn _ _ bb hfold'
    obtain ⟨a, h1, h2⟩ := logRw_scale h rn
    rw [h1, hR0]
    refine ⟨R0 ++ [(p, a)], by simp, fun x hx => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨-, u, hh, hu⟩ := hR0p x hx
      intro d cv q m he; rw [hu] at he; cases he
    · rw [List.mem_singleton.mp hx]; exact h2


theorem bpass_go_scale {rn : BRun K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} :
    ∀ (ps : List ℕ) (b bf : BSt K₀ K), (∀ x ∈ b.anns, ScaleOK rn x) →
      bpass.go cf rn sub sub0 ps b = .go bf → ∀ x ∈ bf.anns, ScaleOK rn x
  | [], b, bf, hb, h => by rw [bpass.go] at h; cases h; exact hb
  | p :: ps, b, bf, hb, h => by
    rw [bpass.go] at h
    cases hs : bstep cf rn sub sub0 b p with
    | go b' =>
      rw [hs] at h
      obtain ⟨R, hR, hRs⟩ := bstep_scale hs
      refine bpass_go_scale ps b' bf (fun x hx => ?_) h
      rw [hR] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hb x hx
      · exact hRs x hx
    | _ => rw [hs] at h; cases h

/-- **Every exp generator of a pass has the run's scale at its position.** -/
theorem bpass_scale {rn : BRun K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)}
    {L : List (LedgerE K)} {epos : List ℕ} {L0 : Option (List (LedgerE K₀))} {bf : BSt K₀ K}
    (h : bpass cf rn sub sub0 L epos L0 = .go bf) : ∀ x ∈ bf.anns, ScaleOK rn x :=
  bpass_go_scale _ _ bf (fun x hx => by simp at hx) h

/-- **The connecting lemma (AC-3a).** If every choice the builder reaches has no tower scale, every
exp generator of the built certificate has scale `1`. -/
theorem buildC_unitScales {e₀ : ExprK K₀} {c : RepCertC K₀ K} (hb : buildC cf e₀ = .ok c)
    (hsc : ∀ rn, Reached cf (e₀.mapC cf.ι).subterms e₀.subterms rn → rn.scale = []) :
    ∀ pa ∈ c.visit, ∀ d cv q m, pa.2 = AnnC.genE d cv q m → d = 1 := by
  set sub := (e₀.mapC cf.ι).subterms with hsubdef
  unfold buildC buildCT at hb
  dsimp only at hb
  rcases loopA_spec (cf := cf) (sub := sub) (sub0 := e₀.subterms) (fuelOf e₀) {} false
      BSt.init .init with ⟨bb, hf⟩ | ⟨bb, hf⟩ | ⟨hrn, hbp, hgf⟩
  · split at hb
    · rename_i hla; rw [hla] at hf; cases hf; split_ifs at hb <;> simp at hb
    all_goals (rename_i hla; rw [hla] at hf; cases hf)
  · split at hb
    · rename_i hla; rw [hla] at hf; cases hf; split_ifs at hb <;> simp at hb
    all_goals (rename_i hla; rw [hla] at hf; cases hf)
  split at hb
  · split_ifs at hb <;> simp at hb
  all_goals first
    | (rename_i hla; rw [hla] at hgf; exact hgf.elim)
    | skip
  rename_i b1 rn tw hla
  rw [hla] at hbp hrn
  have h0 := hsc rn hrn
  have hs1 := bpass_scale (cf := cf) hbp
  have key : ∀ (rn' : BRun K) (b : BSt K₀ K), rn'.scale = [] → (∀ x ∈ b.anns, ScaleOK rn' x) →
      ∀ pa ∈ b.anns, ∀ d cv q m, pa.2 = AnnC.genE d cv q m → d = 1 := by
    intro rn' b h0 hs pa hpa d cv q m he
    have := hs pa hpa d cv q m he
    rw [h0, lookD_nil] at this; exact this
  have k1 := key rn b1 (hsc rn hrn) hs1
  have mem1 : ∀ c', c' ∈ [b1.cert cf sub, { b1.cert cf sub with descent := none }] →
      ∀ pa ∈ c'.visit, ∀ d cv q m, pa.2 = AnnC.genE d cv q m → d = 1 := by
    intro c' hc'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl <;> exact k1
  split_ifs at hb
  · exact mem1 c (SF.pickC_mem _ _ _ _ hb)
  · split at hb
    · rename_i b2 hb2
      have k2 := key _ b2 (by simp [hsc rn hrn]) (bpass_scale (cf := cf) hb2)
      split_ifs at hb
      · have hm := SF.pickC_mem _ _ _ _ hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | hm
        · exact k2
        · exact mem1 c (by simpa using hm)
      · exact mem1 c (SF.pickC_mem _ _ _ _ hb)
    · exact mem1 c (SF.pickC_mem _ _ _ _ hb)

end Risch.TB.W0

namespace Risch.S2b
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I Risch.TB Risch.Analytic Risch.TB.SF Risch.TB.AI

/-- **In class, the builder never rescales** (ADR 0055 repair (a), L5; `reached_scale`). -/
theorem reached_scale_S2bIn (rep : FQRep) {k : ℕ} (e₀ : ExprK (FQ k)) (hs : S2bIn e₀) :
    ∀ rn, Reached (cfFQ rep k (nEL e₀)) (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms rn →
      rn.scale = [] := by
  obtain ⟨⟨κ, r, -, hdef, hch⟩, hsfin⟩ := hs
  intro rn hr
  exact (Risch.TB.L5.reached_scale (φ := liftHom k (nEL e₀)) (liftHom k (nEL e₀)).injective κ (fun _ => rfl)
    (fun y hy => ANZ.of_Pc hy) hdef (sfIn_sub hsfin) hch hr).1

end Risch.S2b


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
