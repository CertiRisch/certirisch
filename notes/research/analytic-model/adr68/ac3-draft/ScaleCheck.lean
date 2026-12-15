import Risch.TB.Walk0
import Risch.TB.SF
import Risch.S2b.IntegrateE
import Risch.TB.S6Root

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

#print axioms Risch.TB.W0.buildC_unitScales
#print axioms Risch.S2b.reached_scale_S2bIn
