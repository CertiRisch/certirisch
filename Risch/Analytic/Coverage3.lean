import Risch.S2b.HypIndep
import Risch.S2b.RadHyp
import Risch.S2b.IntegrateESound
import Risch.S2b.CompleteOn
import Risch.Analytic.Coverage
import Risch.Analytic.TrigTransfer
import Risch.TB.S6Root

/-!
# ADR 0068 AC-3a: the parametric `notElementary` answers as germs

Signed off by the lead (2026-12-14) as ADR 0068 §13 (draft v1, decisions 1–4 of §13.3).

* The connecting lemma (§12.3): `bstep_scale`, `bpass_scale`, `buildC_unitScales` (every `genE` of a pass has the
  run's scale; the built certificate's are `1` when no reached choice rescales), `reached_scale_S2bIn`.
* `valFieldG` and its model: `Risch/Analytic/TrigTransfer.lean`'s `valFieldK` model with `ℚ(i)` generalized to any
  coefficient field (copied, renamed `…G`).
* D-US `UnitScales`, D-RC `ResultE.certs`, D-NE `ResultE.isNotEl` (signed off).
* `hyp_restrict`: an answer's `Hyp` carries to the values-field restriction when its certificate has unit scales.
* **AC-3a-S** `integrateE_notElementary_germ`, **AC-3a-C** `runE_unitScales`, **AC-3a-U**, **AC-3a-I**, **AC-3a-N1**.
-/

open Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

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

namespace Risch.Analytic

open scoped Differential
open Risch.Build Risch.M2I Risch.Trig

universe u

section ModelG

variable {N : Type u} [Field N] [Differential N] {C : Type u} [Field C] [Algebra C N]
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

variable (C) in
/-- The values field `C(X, values of e's subterms)` of an `ExprK ℚ(i)`. -/
def valFieldG (σ : K₀ →+* N) (S : ExpLog N) (X : N) (e : ExprK K₀) : IntermediateField C N :=
  IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X})

lemma mem_valFieldG_X (σ : K₀ →+* N) (S : ExpLog N) (X : N) (e : ExprK K₀) :
    X ∈ valFieldG C σ S X e :=
  IntermediateField.subset_adjoin C _ (Set.mem_insert _ _)

lemma mem_valFieldG_sub (σ : K₀ →+* N) (S : ExpLog N) (X : N) {e s : ExprK K₀}
    (hs : s ∈ e.subterms) : s.eval σ S X ∈ valFieldG C σ S X e :=
  IntermediateField.subset_adjoin C _ (Set.mem_insert_of_mem _ ⟨s, hs, rfl⟩)

lemma subK_transG {s a e : ExprK K₀} (hs : s ∈ a.subterms) (ha : a ∈ e.subterms) :
    s ∈ e.subterms := by
  rw [ExprK.mem_subterms] at *
  exact ExprK.allSub_trans hs ha

lemma selfKG (e : ExprK K₀) : e ∈ e.subterms := ExprK.mem_subterms.2 (ExprK.mem_allSub_self e)

lemma subK_add_leftG {s a b : ExprK K₀} (h : s ∈ a.subterms) : s ∈ (ExprK.add a b).subterms :=
  ExprK.mem_subterms_add.mpr (Or.inr (Or.inl h))
lemma subK_add_rightG {s a b : ExprK K₀} (h : s ∈ b.subterms) : s ∈ (ExprK.add a b).subterms :=
  ExprK.mem_subterms_add.mpr (Or.inr (Or.inr h))
lemma subK_mul_leftG {s a b : ExprK K₀} (h : s ∈ a.subterms) : s ∈ (ExprK.mul a b).subterms :=
  ExprK.mem_subterms_mul.mpr (Or.inr (Or.inl h))
lemma subK_mul_rightG {s a b : ExprK K₀} (h : s ∈ b.subterms) : s ∈ (ExprK.mul a b).subterms :=
  ExprK.mem_subterms_mul.mpr (Or.inr (Or.inr h))
lemma subK_unaryG {s a : ExprK K₀} {f : ExprK K₀ → ExprK K₀} (hf : (f a).allSub = a.allSub ++ [f a])
    (h : s ∈ a.subterms) : s ∈ (f a).subterms :=
  (ExprK.mem_subterms_unary hf).mpr (Or.inr h)

/-- The values field is `D`-stable (`Risch/Trig/Model.lean`'s `valField_stable` over `ExprK`). -/
theorem valFieldG_stable (hconst : ∀ c : C, (algebraMap C N c)′ = 0) (σ : K₀ →+* N)
    (hσ : ∀ c : K₀, (σ c)′ = 0) (S : ExpLog N) (X : N)
    (hX : X′ = 1) (e : ExprK K₀) (hdef : e.Defined σ S X) :
    ∀ z ∈ valFieldG C σ S X e, z′ ∈ valFieldG C σ S X e := by
  set F := valFieldG C σ S X e with hFdef
  let G : IntermediateField C N :=
    { carrier := {x | x ∈ F ∧ x′ ∈ F}
      mul_mem' := fun ⟨ha, ha'⟩ ⟨hb, hb'⟩ => ⟨mul_mem ha hb, by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        exact add_mem (mul_mem ha hb') (mul_mem hb ha')⟩
      add_mem' := fun ⟨ha, ha'⟩ ⟨hb, hb'⟩ => ⟨add_mem ha hb, by
        rw [Derivation.map_add]
        exact add_mem ha' hb'⟩
      algebraMap_mem' := fun a => ⟨IntermediateField.algebraMap_mem _ a, by
        rw [hconst]; exact F.zero_mem⟩
      inv_mem' := fun x ⟨hx, hx'⟩ => ⟨inv_mem hx, by
        rw [Derivation.leibniz_inv, smul_eq_mul]
        exact mul_mem (neg_mem (pow_mem (inv_mem hx) 2)) hx'⟩ }
  have hloc := (ExprK.defined_iff σ S X e).mp hdef
  have hval : ∀ s : ExprK K₀, s ∈ e.subterms → s.eval σ S X ∈ G := by
    intro s
    induction s with
    | x =>
      intro _
      refine ⟨mem_valFieldG_X σ S X e, ?_⟩
      change X′ ∈ F
      rw [hX]; exact F.one_mem
    | cst c =>
      intro hs
      refine ⟨mem_valFieldG_sub σ S X hs, ?_⟩
      change (σ c)′ ∈ F
      rw [hσ]; exact F.zero_mem
    | add a b iha ihb =>
      intro hs
      exact G.add_mem (iha (subK_transG (subK_add_leftG (selfKG a)) hs))
        (ihb (subK_transG (subK_add_rightG (selfKG b)) hs))
    | mul a b iha ihb =>
      intro hs
      exact G.mul_mem (iha (subK_transG (subK_mul_leftG (selfKG a)) hs))
        (ihb (subK_transG (subK_mul_rightG (selfKG b)) hs))
    | neg a ih =>
      intro hs
      exact G.neg_mem (ih (subK_transG (subK_unaryG (f := .neg) rfl (selfKG a)) hs))
    | inv a ih =>
      intro hs
      exact G.inv_mem (ih (subK_transG (subK_unaryG (f := .inv) rfl (selfKG a)) hs))
    | zpow a k ih =>
      intro hs
      exact zpow_mem (ih (subK_transG (subK_unaryG (f := (.zpow · k)) rfl (selfKG a)) hs)) k
    | exp a ih =>
      intro hs
      have ha := ih (subK_transG (subK_unaryG (f := .exp) rfl (selfKG a)) hs)
      have hA : a.eval σ S X ∈ S.A := hloc _ hs
      refine ⟨mem_valFieldG_sub σ S X hs, ?_⟩
      change (S.E (a.eval σ S X))′ ∈ F
      rw [S.deriv_E _ hA]
      exact F.mul_mem ha.2 (mem_valFieldG_sub σ S X hs)
    | log a ih =>
      intro hs
      have ha := ih (subK_transG (subK_unaryG (f := .log) rfl (selfKG a)) hs)
      have hP : a.eval σ S X ∈ S.P := hloc _ hs
      refine ⟨mem_valFieldG_sub σ S X hs, ?_⟩
      change (S.Lg (a.eval σ S X))′ ∈ F
      rw [S.deriv_Lg hP]
      exact F.div_mem ha.2 ha.1
  have hle : F ≤ G := IntermediateField.adjoin_le_iff.mpr (by
    rintro z (hz | ⟨s, hs, rfl⟩)
    · rw [hz]; exact ⟨mem_valFieldG_X σ S X e, by rw [hX]; exact F.one_mem⟩
    · exact hval s hs)
  exact fun z hz => (hle hz).2

/-- An `ExprK` whose subterm values lie in `F` reads the same in the restricted structure, with
the constants read by `σ` restricted to `F`. -/
theorem restrict_evalG (σ : K₀ →+* N) (S : ExpLog N) (F : IntermediateField C N)
    (hF : ∀ z ∈ F, z′ ∈ F) (hσF : ∀ c, σ c ∈ F) (X : F) :
    ∀ s : ExprK K₀, s.Defined σ S X → (∀ s' ∈ s.subterms, s'.eval σ S X ∈ F) →
    (letI := restrictDifferential F hF
     s.Defined (σ.codRestrict F hσF) (restrictExpLog S F hF) X ∧
       ((s.eval (σ.codRestrict F hσF) (restrictExpLog S F hF) X : F) : N) = s.eval σ S X) := by
  let _ := restrictDifferential F hF
  intro s
  induction s with
  | x => intro _ _; exact ⟨trivial, rfl⟩
  | cst c => intro _ _; exact ⟨trivial, rfl⟩
  | add a b iha ihb =>
    intro hd hm
    obtain ⟨ha, ha'⟩ := iha hd.1 fun s' hs' => hm s' (subK_add_leftG hs')
    obtain ⟨hb, hb'⟩ := ihb hd.2 fun s' hs' => hm s' (subK_add_rightG hs')
    exact ⟨⟨ha, hb⟩, by simp only [ExprK.eval, IntermediateField.coe_add, ha', hb']⟩
  | mul a b iha ihb =>
    intro hd hm
    obtain ⟨ha, ha'⟩ := iha hd.1 fun s' hs' => hm s' (subK_mul_leftG hs')
    obtain ⟨hb, hb'⟩ := ihb hd.2 fun s' hs' => hm s' (subK_mul_rightG hs')
    exact ⟨⟨ha, hb⟩, by simp only [ExprK.eval, IntermediateField.coe_mul, ha', hb']⟩
  | neg a ih =>
    intro hd hm
    obtain ⟨ha, ha'⟩ := ih hd fun s' hs' => hm s' (subK_unaryG (f := .neg) rfl hs')
    exact ⟨ha, by simp only [ExprK.eval, IntermediateField.coe_neg, ha']⟩
  | inv a ih =>
    intro hd hm
    obtain ⟨ha, ha'⟩ := ih hd.1 fun s' hs' => hm s' (subK_unaryG (f := .inv) rfl hs')
    refine ⟨⟨ha, fun h0 => hd.2 ?_⟩, by simp only [ExprK.eval, IntermediateField.coe_inv, ha']⟩
    rw [← ha', h0]; rfl
  | zpow a k ih =>
    intro hd hm
    obtain ⟨ha, ha'⟩ := ih hd.1 fun s' hs' => hm s' (subK_unaryG (f := (.zpow · k)) rfl hs')
    refine ⟨⟨ha, fun hk h0 => hd.2 hk ?_⟩, ?_⟩
    · rw [← ha', h0]; rfl
    · have := map_zpow₀ F.val (a.eval (σ.codRestrict F hσF) (restrictExpLog S F hF) X) k
      simp only [ExprK.eval]
      exact this.trans (congrArg (· ^ k) ha')
  | exp a ih =>
    intro hd hm
    obtain ⟨ha, ha'⟩ := ih hd.1 fun s' hs' => hm s' (subK_unaryG (f := .exp) rfl hs')
    have hE : S.E ((a.eval (σ.codRestrict F hσF) (restrictExpLog S F hF) X : F) : N) ∈ F := by
      rw [ha']; exact hm _ (selfKG _)
    refine ⟨⟨ha, ?_, hE⟩, ?_⟩
    · rw [ha']; exact hd.2
    · change ((restrictExpLog S F hF).E _ : N) = S.E (a.eval σ S X)
      rw [restrictExpLog_E S F hF _ hE, ha']
  | log a ih =>
    intro hd hm
    obtain ⟨ha, ha'⟩ := ih hd.1 fun s' hs' => hm s' (subK_unaryG (f := .log) rfl hs')
    have hL : S.Lg ((a.eval (σ.codRestrict F hσF) (restrictExpLog S F hF) X : F) : N) ∈ F := by
      rw [ha']; exact hm _ (selfKG _)
    refine ⟨⟨ha, ?_, hL⟩, ?_⟩
    · rw [ha']; exact hd.2
    · change ((restrictExpLog S F hF).Lg _ : N) = S.Lg (a.eval σ S X)
      rw [restrictExpLog_Lg S F hF _ hL, ha']

/-- A subterm of a defined `ExprK` is defined. -/
lemma definedG_of_mem_subterms {σ : K₀ →+* N} {S : ExpLog N} {X : N} {e s : ExprK K₀}
    (hdef : e.Defined σ S X) (hs : s ∈ e.subterms) : s.Defined σ S X :=
  (ExprK.defined_iff σ S X s).mpr fun s' hs' =>
    (ExprK.defined_iff σ S X e).mp hdef s' (subK_transG hs' hs)

/-- Constants read by `σ` lie in every intermediate field when the constants of `N` are `C`. -/
lemma σ_memG (hC : ∀ y : N, y′ = 0 → y ∈ (algebraMap C N).range) (σ : K₀ →+* N)
    (hσ : ∀ c : K₀, (σ c)′ = 0) (F : IntermediateField C N) (c : K₀) : σ c ∈ F := by
  obtain ⟨w, hw⟩ := hC _ (hσ c)
  rw [← hw]; exact F.algebraMap_mem w

/-- **The model on the values field (`ExprK`):** with the restricted derivation, structure and
constants map, `F` satisfies W10c's hypotheses for `e` at `X`, and `e`'s value there is its
value in `N`. -/
theorem valFieldG_model (hconst : ∀ c : C, (algebraMap C N c)′ = 0)
    (hC : ∀ y : N, y′ = 0 → y ∈ (algebraMap C N).range) (σ : K₀ →+* N)
    (hσ : ∀ c : K₀, (σ c)′ = 0) (S : ExpLog N) (X : N) (hX : X′ = 1)
    (e : ExprK K₀) (hdef : e.Defined σ S X) :
    letI := restrictDifferential (valFieldG C σ S X e)
      (valFieldG_stable hconst σ hσ S X hX e hdef)
    let F := valFieldG C σ S X e
    let σF : K₀ →+* F := σ.codRestrict F (σ_memG hC σ hσ F)
    let SF := restrictExpLog S F (valFieldG_stable hconst σ hσ S X hX e hdef)
    let XF : F := ⟨X, mem_valFieldG_X σ S X e⟩
    (∀ c : C, (algebraMap C F c)′ = 0) ∧
    (∀ y : F, y′ = 0 → y ∈ (algebraMap C F).range) ∧
    (∀ c : K₀, (σF c)′ = 0) ∧ XF′ = 1 ∧
    IntermediateField.adjoin C (insert XF {y | ∃ s ∈ e.subterms, y = s.eval σF SF XF}) = ⊤ ∧
    e.Defined σF SF XF ∧ ((e.eval σF SF XF : F) : N) = e.eval σ S X := by
  set F := valFieldG C σ S X e with hFdef
  set hF := valFieldG_stable hconst σ hσ S X hX e hdef
  let _ := restrictDifferential F hF
  intro F' σF SF XF
  have hev : ∀ s ∈ e.subterms, s.Defined σF SF XF ∧ ((s.eval σF SF XF : F) : N) = s.eval σ S X :=
    fun s hs => restrict_evalG σ S F hF (σ_memG hC σ hσ F) XF s (definedG_of_mem_subterms hdef hs)
      fun s' hs' => mem_valFieldG_sub σ S X (subK_transG hs' hs)
  refine ⟨fun c => Subtype.ext (hconst c), fun y hy => ?_, fun c => Subtype.ext (hσ c),
    Subtype.ext hX, ?_, hev e (selfKG e)⟩
  · obtain ⟨c, hc⟩ := hC y (congrArg Subtype.val hy)
    exact ⟨c, Subtype.ext hc⟩
  · apply top_le_iff.mp
    intro z _
    have hle : F ≤ (IntermediateField.adjoin C
        (insert XF {y | ∃ s ∈ e.subterms, y = s.eval σF SF XF})).map F.val := by
      rw [IntermediateField.adjoin_map]
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro w (hw | ⟨s, hs, rfl⟩)
      · exact IntermediateField.subset_adjoin C _ ⟨XF, Set.mem_insert _ _, hw.symm⟩
      · exact IntermediateField.subset_adjoin C _
          ⟨s.eval σF SF XF, Set.mem_insert_of_mem _ ⟨s, hs, rfl⟩, (hev s hs).2⟩
    obtain ⟨w, hw, hwz⟩ := hle z.2
    have : w = z := Subtype.ext hwz
    rw [← this]; exact hw

end ModelG
end Risch.Analytic

namespace Risch.Analytic.AC3

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I Risch.Analytic Risch.S2b
open Risch.Build (ExpLog)
open Risch.Roots Risch.Trig
open scoped Differential

variable {k : ℕ}

/-- **D-US (for sign-off).** Every exp generator of the certificate has scale `1` (no tower rescale). -/
def UnitScales {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] (c : RepCertC K₀ K) : Prop :=
  ∀ pa ∈ c.visit, ∀ d cv q m, pa.2 = AnnC.genE d cv q m → d = 1

/-- Untrusted helper: a decision procedure for `UnitScales` (for `#guard`s). -/
def unitScalesB {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] (c : RepCertC K₀ K) : Bool :=
  c.visit.all fun pa => match pa.2 with | .genE d .. => d == 1 | _ => true

theorem unitScalesB_spec {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] (c : RepCertC K₀ K) :
    unitScalesB c = true ↔ UnitScales c := by
  unfold unitScalesB UnitScales
  rw [List.all_eq_true]
  constructor
  · intro h pa hpa d cv q m he
    have := h pa hpa
    rw [he] at this
    simpa using this
  · intro h pa hpa
    rcases hpa2 : pa.2 with _ | _ | ⟨d, cv, q, m⟩ | _ | _ | _ <;> simp
    exact h pa hpa d cv q m hpa2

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

/-! ### The values-field restriction carries `Hyp` (unit scales) -/

section Transfer

variable {z₀ : ℂ} (S : ExpLog (M z₀)) (F : IntermediateField ℂ (M z₀)) (hF : ∀ z ∈ F, z′ ∈ F)

theorem const_memF {y : M z₀} (hy : y′ = 0) : y ∈ F := by
  obtain ⟨c, rfl⟩ := constants_range z₀ y hy
  exact F.algebraMap_mem c

theorem memA_of (y : F) (hy : (y : M z₀)′ = 0) (hA : (y : M z₀) ∈ S.A) :
    letI := restrictDifferential F hF
    y ∈ (restrictExpLog S F hF).A :=
  ⟨hA, const_memF F (by rw [S.deriv_E _ hA, hy, zero_mul])⟩

theorem memP_of (y : F) (hy : (y : M z₀)′ = 0) (hP : (y : M z₀) ∈ S.P) :
    letI := restrictDifferential F hF
    y ∈ (restrictExpLog S F hF).P :=
  ⟨hP, const_memF F (by rw [S.deriv_Lg hP, hy, zero_div])⟩

theorem E_coe (y : F) (h : S.E (y : M z₀) ∈ F) :
    letI := restrictDifferential F hF
    (((restrictExpLog S F hF).E y : F) : M z₀) = S.E y :=
  restrictExpLog_E S F hF y h

theorem Lg_coe (y : F) (h : S.Lg (y : M z₀) ∈ F) :
    letI := restrictDifferential F hF
    (((restrictExpLog S F hF).Lg y : F) : M z₀) = S.Lg y :=
  restrictExpLog_Lg S F hF y h

theorem cst_deriv (c : ℂ) : ((algebraMap ℂ F c : F) : M z₀)′ = 0 := const_deriv z₀ c

variable {K₀ K : Type} [Field K₀] [Field K] [DecidableEq K] [CharZero K]

theorem ledgerDefined_restrict {ι : K₀ → K} {Lg : List (LedgerE K)} {κ : K₀ →+* ℂ}
    (h : LedgerDefined ι Lg κ S) :
    letI := restrictDifferential F hF
    LedgerDefined ι Lg κ (restrictExpLog S F hF) := by
  letI := restrictDifferential F hF
  intro ent hent
  have h1 := h ent hent
  cases ent with
  | logK i c b ab =>
    obtain ⟨c₀, b₀, e1, e2, e3, e4⟩ := h1
    refine ⟨c₀, b₀, e1, e2, e3, ?_⟩
    cases ab
    · exact memP_of S F hF _ (cst_deriv F _) e4
    · exact memP_of S F hF _ (by rw [IntermediateField.coe_pow, Derivation.leibniz_pow, cst_deriv]; simp) e4
  | expK i a => exact h1

theorem ledgerValues_restrict {ι : K₀ → K} {J : ℕ} {Lg : List (LedgerE K)} {κ : K₀ →+* ℂ} {s : List ℂ}
    (h : LedgerValues ι J Lg κ S s) :
    letI := restrictDifferential F hF
    LedgerValues ι J Lg κ (restrictExpLog S F hF) s := by
  letI := restrictDifferential F hF
  refine ⟨h.1, fun i hi => ?_⟩
  have h2 := h.2 i hi
  revert h2
  cases hL : Lg[i]? with
  | none => exact id
  | some ent =>
    cases ent with
    | logK j c b ab =>
      intro h2 c₀ b₀ e1 e2
      have h3 := h2 c₀ b₀ e1 e2
      cases ab
      · simp only [Bool.false_eq_true, ↓reduceIte] at h3 ⊢
        apply Subtype.ext
        have hm : S.Lg ((algebraMap ℂ F (κ b₀) : F) : M z₀) ∈ F := by
          change S.Lg (algebraMap ℂ (M z₀) (κ b₀)) ∈ F
          rw [← h3]; exact F.mul_mem (F.algebraMap_mem _) (F.algebraMap_mem _)
        rw [Lg_coe S F hF _ hm]; exact h3
      · simp only [↓reduceIte] at h3 ⊢
        apply Subtype.ext
        have hm : S.Lg (((algebraMap ℂ F (κ b₀)) ^ 2 : F) : M z₀) ∈ F := by
          change S.Lg (algebraMap ℂ (M z₀) (κ b₀) ^ 2) ∈ F
          rw [← h3]
          exact F.mul_mem (F.mul_mem (by simp) (F.algebraMap_mem _)) (F.algebraMap_mem _)
        rw [Lg_coe S F hF _ hm]; exact h3
    | expK j a =>
      intro h2 a₀ e1
      have h3 := h2 a₀ e1
      apply Subtype.ext
      have hm : S.E ((algebraMap ℂ F (κ a₀) : F) : M z₀) ∈ F := by
        change S.E (algebraMap ℂ (M z₀) (κ a₀)) ∈ F
        rw [← h3]; exact F.algebraMap_mem _
      rw [E_coe S F hF _ hm]; exact h3

theorem certInA_restrict [DecidableEq K₀] [CharZero K₀] {ι : K₀ → K} {σ : List K} {c : RepCertC K₀ K}
    {o : RepOutC K₀ K} {κ : K₀ →+* ℂ} {s : List ℂ} (hus : UnitScales c) (h : CertInA ι σ c o κ s S) :
    letI := restrictDifferential F hF
    CertInA ι σ c o κ s (restrictExpLog S F hF) := by
  letI := restrictDifferential F hF
  obtain ⟨ψ, h1, h2, h3, h4⟩ := h
  refine ⟨ψ, h1, h2, fun y hy => ?_, fun pa hpa d cv q m hpa2 a ha => ?_⟩
  · obtain ⟨hy', hA⟩ := h3 y hy
    exact ⟨hy', memA_of S F hF _ (cst_deriv F _) hA⟩
  · rw [hus pa hpa d cv q m hpa2, Nat.cast_one, div_one]; exact ha

theorem ledgerConsistent_restrict {σ : List K} {Lg : List (LedgerE K)} {κ' : K →+* ℂ}
    (h : LedgerConsistent σ Lg κ' S) :
    letI := restrictDifferential F hF
    LedgerConsistent σ Lg κ' (restrictExpLog S F hF) := by
  letI := restrictDifferential F hF
  intro ent hent
  obtain ⟨hA, hE⟩ := h ent hent
  refine ⟨memA_of S F hF _ (cst_deriv F _) hA, ?_⟩
  cases ent with
  | logK i c b ab =>
    cases ab
    · apply Subtype.ext
      have hm : S.E ((algebraMap ℂ F (κ' (LedgerE.a σ (.logK i c b false))) : F) : M z₀) ∈ F := by
        change S.E (algebraMap ℂ (M z₀) _) ∈ F
        rw [hE]; exact F.algebraMap_mem _
      rw [E_coe S F hF _ hm]; exact hE
    · apply Subtype.ext
      have hm : S.E ((2 * algebraMap ℂ F (κ' (LedgerE.a σ (.logK i c b true))) : F) : M z₀) ∈ F := by
        change S.E (2 * algebraMap ℂ (M z₀) _) ∈ F
        rw [hE]; exact F.pow_mem (F.algebraMap_mem _) 2
      rw [E_coe S F hF _ hm]; exact hE
  | expK i a =>
    apply Subtype.ext
    have hm : S.E ((algebraMap ℂ F (κ' (LedgerE.a σ (.expK i a))) : F) : M z₀) ∈ F := by
      change S.E (algebraMap ℂ (M z₀) _) ∈ F
      rw [hE]; exact F.algebraMap_mem _
    rw [E_coe S F hF _ hm]; exact hE

theorem certInAκ_restrict [DecidableEq K₀] [CharZero K₀] {σ : List K} {c : RepCertC K₀ K}
    {o : RepOutC K₀ K} {κ' : K →+* ℂ} (hus : UnitScales c) (h : CertInAκ σ c o κ' S) :
    letI := restrictDifferential F hF
    CertInAκ σ c o κ' (restrictExpLog S F hF) := by
  letI := restrictDifferential F hF
  obtain ⟨h3, h4⟩ := h
  refine ⟨fun y hy => memA_of S F hF _ (cst_deriv F _) (h3 y hy), fun pa hpa d cv q m hpa2 a ha => ?_⟩
  rw [hus pa hpa d cv q m hpa2, Nat.cast_one, div_one]; exact ha

theorem hypRad_restrict {rep : FQRep} {k J : ℕ} {κ : FQ k →+* ℂ} {Lg : List (LedgerE (FQ (k + J)))}
    {rc : RadCert} {sh : List (FQ (k + J))} {vs : List (ℕ × AnnC (FQ (k + J)))}
    (hus : ∀ pa ∈ vs, ∀ d cv q m, pa.2 = AnnC.genE d cv q m → d = 1)
    (h : HypRad rep k J κ S Lg rc sh vs) :
    letI := restrictDifferential F hF
    HypRad rep k J κ (restrictExpLog S F hF) Lg rc sh vs := by
  letI := restrictDifferential F hF
  obtain ⟨κ', ψ, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨κ', ψ, h1, h2, fun ent hent => ?_, fun y hy => ?_, fun pa hpa d cv q m hpa2 a ha => ?_, h6⟩
  · obtain ⟨ha, hb, hA, hE⟩ := h3 ent hent
    refine ⟨ha, hb, memA_of S F hF _ (cst_deriv F _) hA, ?_⟩
    cases ent with
    | logK i c b ab =>
      cases ab
      · apply Subtype.ext
        have hm : S.E ((algebraMap ℂ F (ψ ⟨_, ha⟩) : F) : M z₀) ∈ F := by
          change S.E (algebraMap ℂ (M z₀) _) ∈ F
          rw [hE]; exact F.algebraMap_mem _
        rw [E_coe S F hF _ hm]; exact hE
      · apply Subtype.ext
        have hm : S.E ((2 * algebraMap ℂ F (ψ ⟨_, ha⟩) : F) : M z₀) ∈ F := by
          change S.E (2 * algebraMap ℂ (M z₀) _) ∈ F
          rw [hE]; exact F.pow_mem (F.algebraMap_mem _) 2
        rw [E_coe S F hF _ hm]; exact hE
    | expK i a =>
      apply Subtype.ext
      have hm : S.E ((algebraMap ℂ F (ψ ⟨_, ha⟩) : F) : M z₀) ∈ F := by
        change S.E (algebraMap ℂ (M z₀) _) ∈ F
        rw [hE]; exact F.algebraMap_mem _
      rw [E_coe S F hF _ hm]; exact hE
  · obtain ⟨hy', hA⟩ := h4 y hy
    exact ⟨hy', memA_of S F hF _ (cst_deriv F _) hA⟩
  · rw [hus pa hpa d cv q m hpa2, Nat.cast_one, div_one]; exact ha

end Transfer

/-- An answer's `Hyp` carries to the values-field restriction when its certificate has unit scales
(`ranAbsW`/`ranGenW` never occur: `Origin`). -/
theorem hyp_restrict {rep : FQRep} {e₀ : ExprK (FQ k)} {z₀ : ℂ} (S : ExpLog (M z₀))
    (F : IntermediateField ℂ (M z₀)) (hF : ∀ z ∈ F, z′ ∈ F) (κ : FQ k →+* ℂ) (res : ResultE rep e₀)
    (ho : Origin res) (hus : res.AnsUnitScales) (hyp : res.Hyp κ S) :
    letI := restrictDifferential F hF
    res.Hyp κ (restrictExpLog S F hF) := by
  letI := restrictDifferential F hF
  cases res with
  | viaP => trivial
  | ranAbs c o h T₀ top₀ hd r =>
    obtain ⟨h1, s, h2, h3⟩ := hyp
    exact ⟨ledgerDefined_restrict S F hF h1, s, ledgerValues_restrict S F hF h2,
      certInA_restrict S F hF (hus c (by simp [ResultE.certs])) h3⟩
  | ranGen c o h hd r =>
    obtain ⟨κ', h1, h2, h3⟩ := hyp
    exact ⟨κ', h1, ledgerConsistent_restrict S F hF h2,
      certInAκ_restrict S F hF (hus c (by simp [ResultE.certs])) h3⟩
  | ranAbsW => exact ho.elim
  | ranGenW => exact ho.elim
  | ranRel c o h hd rc sc parts =>
    exact hypRad_restrict S F hF (hus c (by simp [ResultE.certs])) hyp
  | refused => trivial

/-- A `notElementary` answer's claim (`isNotEl`) is non-elementarity. -/
theorem holds_notEl {rep : FQRep} {e₀ : ExprK (FQ k)} {C L : Type} [Field C] [Field L] [Differential L]
    [Algebra C L] (κ : FQ k →+* C) (S : ExpLog L) (X : L) (res : ResultE rep e₀)
    (hne : res.isNotEl = true) (hH : res.Holds κ S X) :
    ¬ HasElementaryIntegralAnyConstants L (e₀.eval ((algebraMap C L).comp κ) S X) := by
  cases res with
  | viaP c o h r => cases r <;> simp_all [ResultE.isNotEl, ResultE.Holds]
  | ranAbs c o h T₀ top₀ hd r => cases r <;> simp_all [ResultE.isNotEl, ResultE.Holds]
  | ranGen c o h hd r => cases r <;> simp_all [ResultE.isNotEl, ResultE.Holds]
  | ranAbsW c o h T₀ top₀ hd r => cases r <;> simp_all [ResultE.isNotEl, ResultE.Holds]
  | ranGenW c o h hd r => cases r <;> simp_all [ResultE.isNotEl, ResultE.Holds]
  | ranRel c o h hd rc sc parts => exact hH.2 hne
  | refused => simp [ResultE.isNotEl] at hne

/-- **AC-3a-S.** A unit-scale `notElementary` answer of `integrateE` (any sound parameters) whose
hypothesis holds in a structure on `M z₀` is non-elementary as germs at `z₀`. (The values-field
restriction carries every clause of `Hyp` except `CertInA`'s division clause, which unit scales make
trivial: ADR 0068 §12.) -/
theorem integrateE_notElementary_germ (P : (m : ℕ) → RunParamsE (FQ m))
    (hP : ∀ m, (P m).SoundE.{0} checkTowerS) (rel : RelProp)
    (zr : ZeroRebuild k) (pp : PtProp) (kummer : Bool) (B : TowerBuilderFQ k) (rep : FQRep)
    (e₀ : ExprK (FQ k)) (hne : (integrateE P rel zr pp kummer B rep e₀).isNotEl = true)
    (hus : (integrateE P rel zr pp kummer B rep e₀).AnsUnitScales)
    (κ : FQ k →+* ℂ) (z₀ : ℂ) (S : ExpLog (M z₀))
    (hdef : e₀.Defined ((algebraMap ℂ (M z₀)).comp κ) S (X z₀))
    (hyp : (integrateE P rel zr pp kummer B rep e₀).Hyp κ S) :
    ¬ ∃ g : M z₀, IsElementaryGerm z₀ g ∧ g′ = e₀.eval ((algebraMap ℂ (M z₀)).comp κ) S (X z₀) := by
  have hσc : ∀ c, (((algebraMap ℂ (M z₀)).comp κ) c)′ = 0 := fun c => const_deriv z₀ _
  have hF := valFieldG_stable (C := ℂ) (const_deriv z₀) ((algebraMap ℂ (M z₀)).comp κ) hσc S (X z₀)
    (X_deriv z₀) e₀ hdef
  obtain ⟨hcF, hCF, -, hXF, hgenF, hdefF, hevF⟩ :=
    valFieldG_model (C := ℂ) (const_deriv z₀) (constants_range z₀) ((algebraMap ℂ (M z₀)).comp κ) hσc S
      (X z₀) (X_deriv z₀) e₀ hdef
  letI := restrictDifferential (valFieldG ℂ ((algebraMap ℂ (M z₀)).comp κ) S (X z₀) e₀) hF
  have hσeq : ((algebraMap ℂ (M z₀)).comp κ).codRestrict
      (valFieldG ℂ ((algebraMap ℂ (M z₀)).comp κ) S (X z₀) e₀)
      (σ_memG (constants_range z₀) _ hσc _) =
      (algebraMap ℂ (valFieldG ℂ ((algebraMap ℂ (M z₀)).comp κ) S (X z₀) e₀)).comp κ :=
    RingHom.ext fun c => Subtype.ext rfl
  rw [hσeq] at hgenF hdefF hevF
  have hypF := hyp_restrict S _ hF κ _ (integrateE_origin P rel zr pp kummer B rep e₀) hus hyp
  have hH := integrateE_sound P hP rel zr pp kummer B rep e₀ ℂ _ κ hcF hCF _ _ hXF hgenF hdefF hypF
  have hnot := holds_notEl κ _ _ _ hne hH
  rintro ⟨g, hg, hg'⟩
  refine not_elemOver_of_formal _ hF _ hnot ⟨g, ?_, ?_⟩
  · exact elemOver_mono (ratZ_le_of_deriv_one _ (mem_valFieldG_X _ S (X z₀) e₀) (X_deriv z₀)) hg
  · rw [hg', hevF]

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
  have hyp : (runE (towerBuilderFQ k) rep true e₀).Hyp κ (cS r) := by
    have key : ∀ res : ResultE rep e₀, (match res with
        | .viaP .. | .ranAbs .. => True
        | _ => False) → (match res with
        | .viaP .. | .ranAbs .. | .ranAbsW .. => True
        | .ranGen .. | .ranGenW .. | .ranRel .. => False
        | .refused _ => True) := by
      intro res; cases res <;> simp
    exact hyp_real _ relDyn zrDyn ptDyn (towerBuilderFQ k) rep e₀ hs κ r hκ hdef (key _ hcase)
  exact integrateE_notElementary_germ _ (fun m => E1b.RunParamsE.dyn_sound _) _ _ _ _ _ rep e₀ hne
    (runE_unitScales rep e₀ hs) κ _ (cS r) hdef hyp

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
  exact integrateE_notElementary_germ _ (fun m => E1b.RunParamsE.dyn_sound _) _ _ _ _ _ rep e₀ hne
    (runE_unitScales rep e₀ hs) κ _ (cS r) hdef (hyp_real_indep rep e₀ hw κ r hκ hdef hi hcase)

/-- **AC-3a-N1.** `ranRel` (radical) answers in scope, given their hypothesis at `cS r` (from N1's
`hypRad_of_N1` at the run's pass; the glue from the answer to that pass is the build's). -/
theorem runE_notElementary_germ_N1 (rep : FQRep) (e₀ : ExprK (FQ k)) (hs : S2bIn e₀)
    (hne : (runE (towerBuilderFQ k) rep true e₀).isNotEl = true)
    (κ : FQ k →+* ℂ) (r : ℝ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hyp : (runE (towerBuilderFQ k) rep true e₀).Hyp κ (cS r)) :
    ¬ ∃ g : M (r : ℂ), IsElementaryGerm (r : ℂ) g ∧
      g′ = e₀.eval ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) :=
  integrateE_notElementary_germ _ (fun m => E1b.RunParamsE.dyn_sound _) _ _ _ _ _ rep e₀ hne
    (runE_unitScales rep e₀ hs) κ _ (cS r) hdef hyp

end Risch.Analytic.AC3
