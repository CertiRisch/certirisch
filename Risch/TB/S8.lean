import Risch.TB.S6Root
import Risch.TB.WalkW
import Risch.TB.NL.Complete
import Risch.TB.NL.NoWit

/-!
# ADR 0055 stage 2b-ii-b: the after-witness specialization in class, and TB-S8

In class, the walk's invariant at `cexpAn r` (the exponential on all germs analytic at `r`) holds
along a whole pass, witness generators included: the class invariant `InvC` (2b-ii-a′'s `PInv` at the
walked positions) gives every split's pushed pieces their values and logarithms (`foldOK_cls`).
-/

namespace Risch.TB.L5

open Risch Risch.S2 Risch.TB.AI Risch.TB.R3 Risch.TB.Sat Risch.TB.SF Risch.TB.W0 CompPoly
open Risch.M2I Risch.PF Risch.Run Risch.FF Risch.Analytic
open scoped Differential

set_option linter.unusedSectionVars false

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K] [DecidableEq K]
  [CharZero K] [ConstSpan K] {φ : K₀ →+* K} {e₀ : ExprK K₀}

/-- **The class walk's invariant**: `PInv` at the walked positions, the rest consecutive. -/
def InvC (φ : K₀ →+* K) (κ : K₀ →+* ℂ) (r : ℝ) (e₀ : ExprK K₀) (rn : BRun K) (ps : List ℕ)
    (b : BSt K₀ K) : Prop :=
  ∃ m k, ps = List.range' m k ∧ PInv φ ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) e₀ κ rn m b

theorem invC_step (hι : Function.Injective φ) (κ : K₀ →+* ℂ) (r : ℝ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true) {cf : BCfg K₀ K} {rn : BRun K}
    (hscale : rn.scale = []) (hlc : rn.lc = []) {p : ℕ} {ps : List ℕ} {b b' : BSt K₀ K}
    (hI : InvC φ κ r e₀ rn (p :: ps) b)
    (h : bstep cf rn (e₀.mapC φ).subterms e₀.subterms b p = .go b') : InvC φ κ r e₀ rn ps b' := by
  obtain ⟨m, k, hps, hP⟩ := hI
  cases k with
  | zero => simp at hps
  | succ k =>
    rw [List.range'_succ] at hps
    obtain ⟨rfl, rfl⟩ := List.cons.inj hps
    obtain ⟨m', hP', -⟩ := walk_all hι κ (fun _ => rfl) (fun y hy => ANZ.of_Pc hy) hdef hsf
      (fun c hc => cst_mem_mapC hι hc) (cf := cf) hscale hlc 1 p b hP
    have hl : W0.lastGo cf rn (e₀.mapC φ).subterms e₀.subterms (List.range' p 1) b = b' := by
      simp [List.range', W0.lastGo, h]
    rw [hl] at hP'
    have hm : m' = p + 1 := by
      have h2 := bstep_go_fst h
      rw [hP.2.2.2.2.2.2, ← List.range_succ, hP'.2.2.2.2.2.2] at h2
      simpa using congrArg List.length h2
    exact ⟨m', k, by rw [hm], hP'⟩

/-- **In class, the split's pushes keep the walk's invariant** at `cexpAn r`: argument (i) makes every
pushed piece a level-0 piece over `K₀` nonzero at `r` (its value read by `evC`, with an analytic
logarithm) or a covered `X` (skipped). -/
theorem foldOK_cls (hι : Function.Injective φ) (κ : K₀ →+* ℂ) (r : ℝ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true) {cf : BCfg K₀ K} (hφ : ⇑φ = cf.ι) {rn : BRun K}
    (hshift : rn.shift = []) {m : ℕ} {b : BSt K₀ K}
    (hP : PInv φ ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) e₀ κ rn m b) (s : List (M (r : ℂ)))
    (p : ℕ) :
    FoldOK cf ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (Real.cexpAn (r : ℂ))
      (evC φ ((algebraMap ℂ (M (r : ℂ))).comp κ) (X (r : ℂ))) (X (r : ℂ)) e₀ s rn b p := by
  intro W c v hn hg hv0 hsp bb hfold
  obtain ⟨⟨I⟩, hS, -, -, hQ, -, -⟩ := hP
  have hn' : (e₀.mapC φ).subterms[p]? = some (.log c) := by rw [hφ]; exact hn
  have hg' : b.s.get (posOf (e₀.mapC φ).subterms c) = some v := by rw [hφ]; exact hg
  have hsp' := (split_arg hι κ (fun _ => rfl) (fun y hy => ANZ.of_Pc hy) hdef hsf I hS hQ.1 hQ.2.1
    hn' hg' hv0 hsp).2.1
  refine push_fold_W (cf := cf) hshift (splitIn b.base (decompLv b.s.n v).1).2
    ⟨b.s, b.anns, b.L, b.epos, b.isExp, b.gpos, b.ev, b.m0, (splitIn b.base (decompLv b.s.n v).1).1⟩ bb
    (W.congr rfl rfl rfl rfl) (fun u hu => ?_) hfold
  rcases hsp' u hu with ⟨a, rfl, ha⟩ | hcov
  · exact .inl ⟨fun b₁ W₁ => ⟨(nv_facts φ hφ κ r ha b₁ W₁).1, (nv_facts φ hφ κ r ha b₁ W₁).2.1⟩,
      (nv_facts φ hφ κ r ha _ W).2.2⟩
  · exact .inr hcov

/-- **In class, no restart repeats a charge**: a tower rescale never happens (`bpass_nr`), a split
names unsplit positions (`bpass_rescaleS_fresh`, `reached_split`), a re-basing an uncharged one. -/
theorem loopStep_no_repeat (hι : Function.Injective φ) (κ : K₀ →+* ℂ) (r : ℝ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true)
    (hch : ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀)
    {cf : BCfg K₀ K} {rn : BRun K} (hr : Reached cf (e₀.mapC φ).subterms e₀.subterms rn) {tw : Bool}
    {b : BSt K₀ K} {rn' : BRun K} {tw' : Bool} :
    loopStep cf (e₀.mapC φ).subterms e₀.subterms rn tw ≠ .inl (.fail (.outOfScope "repeat") b, rn', tw') := by
  intro h
  obtain ⟨hsc, hlc⟩ := reached_scale hι κ (fun _ => rfl) (fun y hy => ANZ.of_Pc hy) hdef hsf hch hr
  have hfr : ∀ new : List (ℕ × ℕ), new ≠ [] → (∀ kp ∈ new, kp ∉ rn.charged) → new.Nodup →
      (!new.isEmpty && new.all (fun kp => !rn.charged.contains kp) && decide new.Nodup) = true := by
    intro new h1 h2 h3
    simp only [Bool.and_eq_true, List.isEmpty_eq_false_iff, decide_eq_true_eq,
      List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.contains_eq_mem, decide_eq_false_iff_not]
    exact ⟨⟨h1, fun kp hk => h2 kp hk⟩, h3⟩
  unfold loopStep at h
  dsimp only at h
  split at h
  · rename_i upd p bb hbp
    exact (bpass_nr hι κ (fun _ => rfl) (fun y hy => ANZ.of_Pc hy) hdef hsf hch hsc hlc).2 upd p hbp
  · rename_i ps bb hbp
    obtain ⟨hne, hnd, hns⟩ := bpass_rescaleS_fresh cf rn _ _ _ _ _ hbp
    have hf := hfr _ (by simpa using hne) (fun kp hk hc => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hk
      exact hns g hg (reached_split hr g hc)) (hnd.map fun _ _ e => by simpa using e)
    split_ifs at h with hc
    rw [hf] at hc; cases hc
  · rename_i upd p bb hbp
    have hf := hfr _ (by simp) (fun kp hk hc => by
      rw [List.mem_singleton.mp hk] at hc
      exact bpass_rescaleE_fresh cf rn _ _ _ _ _ hbp hc) (List.nodup_singleton _)
    split_ifs at h with hc
    rw [hf] at hc; cases hc
  · simp only [Sum.inl.injEq, Prod.mk.injEq] at h
    have := bpass_notOOS cf rn (e₀.mapC φ).subterms e₀.subterms [] [] (some [])
    rw [h.1] at this
    exact this

theorem loopA_no_repeat (hι : Function.Injective φ) (κ : K₀ →+* ℂ) (r : ℝ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true)
    (hch : ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀)
    {cf : BCfg K₀ K} : ∀ (f : ℕ) (rn : BRun K) (tw : Bool) (b0 b : BSt K₀ K),
      Reached cf (e₀.mapC φ).subterms e₀.subterms rn →
      (loopA cf (e₀.mapC φ).subterms e₀.subterms f rn tw b0).1 ≠ .fail (.outOfScope "repeat") b
  | 0, rn, tw, b0, b, _ => by
    simp only [loopA, ne_eq, BR.fail.injEq, RefuseC.outOfScope.injEq, not_and]
    intro h; exact absurd h (by decide)
  | f + 1, rn, tw, b0, b, hr => by
    rw [loopA]
    cases hs : loopStep cf (e₀.mapC φ).subterms e₀.subterms rn tw with
    | inl x =>
      obtain ⟨r0, rn1, tw1⟩ := x
      intro heq
      simp only at heq
      rw [heq] at hs
      exact loopStep_no_repeat hι κ r hdef hsf hch hr hs
    | inr x =>
      obtain ⟨rn', tw', b2⟩ := x
      exact loopA_no_repeat hι κ r hdef hsf hch f rn' tw' b2 b (.step hr hs)

/-- **(ADR 0063 step 2) In the empty-ledger witness-free class, no restart repeats a charge.** -/
theorem loopStep_no_repeat_nl (hι : Function.Injective φ) (κ : K₀ →+* ℂ) (r : ℝ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hch : ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀)
    {cf : BCfg K₀ K}
    (hnl : ∀ rn, Reached cf (e₀.mapC φ).subterms e₀.subterms rn →
      (NL.stOf (bpass cf rn (e₀.mapC φ).subterms e₀.subterms [] [] (some []))).L = [] ∧
      NL.hasW (NL.stOf (bpass cf rn (e₀.mapC φ).subterms e₀.subterms [] [] (some []))) = false)
    {rn : BRun K} (hr : Reached cf (e₀.mapC φ).subterms e₀.subterms rn) {tw : Bool}
    {b : BSt K₀ K} {rn' : BRun K} {tw' : Bool} :
    loopStep cf (e₀.mapC φ).subterms e₀.subterms rn tw ≠ .inl (.fail (.outOfScope "repeat") b, rn', tw') := by
  intro h
  obtain ⟨hsc, hlc⟩ := NL.reached_scale_nl hι (κ := κ) (fun _ => rfl) hdef hch hnl hr
  have hfr : ∀ new : List (ℕ × ℕ), new ≠ [] → (∀ kp ∈ new, kp ∉ rn.charged) → new.Nodup →
      (!new.isEmpty && new.all (fun kp => !rn.charged.contains kp) && decide new.Nodup) = true := by
    intro new h1 h2 h3
    simp only [Bool.and_eq_true, List.isEmpty_eq_false_iff, decide_eq_true_eq,
      List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.contains_eq_mem, decide_eq_false_iff_not]
    exact ⟨⟨h1, fun kp hk => h2 kp hk⟩, h3⟩
  unfold loopStep at h
  dsimp only at h
  split at h
  · rename_i upd p bb hbp
    obtain ⟨hL, hW⟩ := hnl rn hr
    exact (NL.bpass_nr_nl hι (κ := κ) (fun _ => rfl) hdef hch hsc hlc (NL.reached_shift hr) hL hW).2
      upd p hbp
  · rename_i ps bb hbp
    obtain ⟨hne, hnd, hns⟩ := bpass_rescaleS_fresh cf rn _ _ _ _ _ hbp
    have hf := hfr _ (by simpa using hne) (fun kp hk hc => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hk
      exact hns g hg (reached_split hr g hc)) (hnd.map fun _ _ e => by simpa using e)
    split_ifs at h with hc
    rw [hf] at hc; cases hc
  · rename_i upd p bb hbp
    have hf := hfr _ (by simp) (fun kp hk hc => by
      rw [List.mem_singleton.mp hk] at hc
      exact bpass_rescaleE_fresh cf rn _ _ _ _ _ hbp hc) (List.nodup_singleton _)
    split_ifs at h with hc
    rw [hf] at hc; cases hc
  · simp only [Sum.inl.injEq, Prod.mk.injEq] at h
    have := bpass_notOOS cf rn (e₀.mapC φ).subterms e₀.subterms [] [] (some [])
    rw [h.1] at this
    exact this

theorem loopA_no_repeat_nl (hι : Function.Injective φ) (κ : K₀ →+* ℂ) (r : ℝ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hch : ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀)
    {cf : BCfg K₀ K}
    (hnl : ∀ rn, Reached cf (e₀.mapC φ).subterms e₀.subterms rn →
      (NL.stOf (bpass cf rn (e₀.mapC φ).subterms e₀.subterms [] [] (some []))).L = [] ∧
      NL.hasW (NL.stOf (bpass cf rn (e₀.mapC φ).subterms e₀.subterms [] [] (some []))) = false) :
    ∀ (f : ℕ) (rn : BRun K) (tw : Bool) (b0 b : BSt K₀ K),
      Reached cf (e₀.mapC φ).subterms e₀.subterms rn →
      (loopA cf (e₀.mapC φ).subterms e₀.subterms f rn tw b0).1 ≠ .fail (.outOfScope "repeat") b
  | 0, rn, tw, b0, b, _ => by
    simp only [loopA, ne_eq, BR.fail.injEq, RefuseC.outOfScope.injEq, not_and]
    intro h; exact absurd h (by decide)
  | f + 1, rn, tw, b0, b, hr => by
    rw [loopA]
    cases hs : loopStep cf (e₀.mapC φ).subterms e₀.subterms rn tw with
    | inl x =>
      obtain ⟨r0, rn1, tw1⟩ := x
      intro heq
      simp only at heq
      rw [heq] at hs
      exact loopStep_no_repeat_nl hι κ r hdef hch hnl hr hs
    | inr x =>
      obtain ⟨rn', tw', b2⟩ := x
      exact loopA_no_repeat_nl hι κ r hdef hch hnl f rn' tw' b2 b (.step hr hs)

/-- `loopA`'s own `outOfScope` refusals are the fuel's and a repeated charge's. -/
theorem loopA_oos {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} :
    ∀ (f : ℕ) (rn : BRun K) (tw : Bool) (b0 b : BSt K₀ K) (str : String),
      (loopA cf sub sub0 f rn tw b0).1 = .fail (.outOfScope str) b → str = "fuel" ∨ str = "repeat"
  | 0, _, _, _, _, _, h => by
    simp only [loopA, BR.fail.injEq, RefuseC.outOfScope.injEq] at h; exact .inl h.1.symm
  | f + 1, rn, tw, b0, b, str, h => by
    rw [loopA] at h
    cases hs : loopStep cf sub sub0 rn tw with
    | inl x =>
      obtain ⟨r0, rn1, tw1⟩ := x
      rw [hs] at h
      simp only at h
      rcases _root_.Risch.TB.loopStep_inl hs with h' | ⟨bb, h'⟩
      · rw [h] at h'; exact h'.elim
      · rw [h] at h'; simp only [BR.fail.injEq, RefuseC.outOfScope.injEq] at h'; exact .inr h'.1
    | inr x =>
      obtain ⟨rn', tw', b2⟩ := x
      rw [hs] at h
      exact loopA_oos f rn' tw' b2 b str h

section FQ

/-- **In class, no pass refuses `undefined`** (with or without a witness generator): the walk at
`cexpAn r` carries the exact specialization to the refusing step, whose formal zero would be the
input's actual value, defined at `r`. -/
theorem bpass_undef_cls (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (r : ℝ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hch : ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀)
    (hsfIn : sfIn e₀ = true) {rn : BRun (FQ (k + nEL e₀))}
    (hr : Reached (cfFQ rep k (nEL e₀)) (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms rn)
    {bf : BSt (FQ k) (FQ (k + nEL e₀))}
    (hp : bpass (cfFQ rep k (nEL e₀)) rn (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms [] []
      (some []) = .fail .undefined bf) : False := by
  have hι : Function.Injective (cfFQ rep k (nEL e₀)).ι := (liftHom k (nEL e₀)).injective
  have hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true := sfIn_sub hsfIn
  obtain ⟨hscale, hlc⟩ := reached_scale (φ := liftHom k (nEL e₀)) hι κ (fun _ => rfl)
    (fun y hy => ANZ.of_Pc hy) hdef hsf hch hr
  have hshift := Ex.reached_shift hr
  have hJt : cntEL (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms.length ≤ (cfFQ rep k (nEL e₀)).J := by
    rw [cntEL_full, subterms_mapC hι, List.filter_map, List.length_map, nEL_eq]
    apply le_of_eq; congr 1; apply List.filter_congr; intro y _; exact isEL_mapC _ y
  have hloc := (ExprK.defined_iff _ _ _ e₀).mp hdef
  have hκc : ∀ c, ((algebraMap ℂ (M (r : ℂ))).comp κ c)′ = 0 := fun c => by
    rw [RingHom.comp_apply]; exact const_deriv (r : ℂ) (κ c)
  have hdivS : ∀ a ∈ (cS r).A, ∀ d : ℕ, 0 < d → a / (d : M (r : ℂ)) ∈ (cS r).A :=
    fun a ha d hd => cS_div r d hd a ha
  set n := (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms.length
  have hp' := hp
  unfold bpass at hp'
  rcases bpass_go_last (cf := cfFQ rep k (nEL e₀)) rn _ _ _ _ with h1 | ⟨p, h1, -⟩
  · rw [hp'] at h1; cases h1
  rw [hp'] at h1
  have hNJ := lastGo_len (cf := cfFQ rep k (nEL e₀)) rn (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms
    e₀.subterms n 0 ⟨StC.init, [], [], [], [], [], [], (some []).map fun L0 => (StC.init, [], L0), []⟩
  rw [← List.range_eq_range', Nat.zero_add] at hNJ
  have h0 : cntEL (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms 0 = 0 := by simp [cntEL]
  simp only [h0, List.length_nil, Nat.zero_add, Nat.add_zero] at hNJ
  -- the class invariant along the pass, and the push hypothesis it gives
  have hInv : ∀ p ps (b b' : BSt (FQ k) (FQ (k + nEL e₀))), InvC (liftHom k (nEL e₀)) κ r e₀ rn (p :: ps) b →
      bstep (cfFQ rep k (nEL e₀)) rn (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms b p = .go b' →
      InvC (liftHom k (nEL e₀)) κ r e₀ rn ps b' :=
    fun p ps b b' hI h => invC_step hι κ r hdef hsf hscale hlc hI h
  have hPS : ∀ s', PushOK (cfFQ rep k (nEL e₀)) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r)
      (Real.cexpAn (r : ℂ)) (evC (liftHom k (nEL e₀)) ((algebraMap ℂ (M (r : ℂ))).comp κ) (X (r : ℂ)))
      (X (r : ℂ)) e₀ s' rn (InvC (liftHom k (nEL e₀)) κ r e₀ rn) := by
    intro s' p ps b b' hI _ _
    obtain ⟨m, k', -, hPI⟩ := hI
    exact foldOK_cls hι κ r hdef hsf rfl hshift hPI s' p
  have hW0 : InvC (liftHom k (nEL e₀)) κ r e₀ rn (List.range n)
      ⟨StC.init, [], [], [], [], [], [], (some []).map fun L0 => (StC.init, [], L0), []⟩ :=
    ⟨0, n, List.range_eq_range' .., pinv_start hκc κ rn _⟩
  obtain ⟨s, hsl, hs⟩ := exists_fix (Gsym ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r)
    (Real.cexpAn (r : ℂ)) (evC (liftHom k (nEL e₀)) ((algebraMap ℂ (M (r : ℂ))).comp κ) (X (r : ℂ)))
    (X (r : ℂ)) e₀ (W0.lastGo (cfFQ rep k (nEL e₀)) rn (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms
      e₀.subterms (List.range n)
      ⟨StC.init, [], [], [], [], [], [], (some []).map fun L0 => (StC.init, [], L0), []⟩))
    (fun t s s' hag => Gsym_agree _ t s s' hag) _
  have hP0 := fun σ hσc hσJ => hP0_FQ k (nEL e₀) ((algebraMap ℂ (M (r : ℂ))).comp κ) hκc σ hσc hσJ
  have hsc := symbols_const (cf := cfFQ rep k (nEL e₀)) hι (Real.cexpAn (r : ℂ)) Real.compat_cS
    hdivS hloc hshift (X_deriv _) hP0 (some []) _ hInv hPS hW0
    (hNJ.trans hJt) s hsl (fun t ht => hs t (hsl ▸ ht))
  obtain ⟨P0, hι0, hσ0⟩ := hP0 s hsc (fun i hi => List.getD_eq_default _ _ (by
    have h4 : s.length ≤ nEL e₀ := hsl ▸ hNJ.trans hJt
    omega))
  obtain ⟨W0'⟩ := init_WInv (cf := cfFQ rep k (nEL e₀)) (e₀ := e₀) (Real.cexpAn (r : ℂ)) (X_deriv _)
    hι0 hσ0 (some [])
  obtain ⟨⟨WF⟩, -⟩ := walk_W hι Real.compat_cS hdivS hloc hshift s _ hInv (hPS s)
    _ _ W0' (fun pa hpa => by cases hpa) rfl (by intro pa hpa; cases hpa) List.pairwise_lt_range hW0
    (fun t _ ht => hs t (hsl ▸ ht))
  obtain ⟨m, hPF, -⟩ := walk_all (φ := liftHom k (nEL e₀)) (liftHom k (nEL e₀)).injective κ (fun _ => rfl)
    (fun y hy => ANZ.of_Pc hy) hdef hsf (fun c hc => cst_mem_mapC (liftHom k (nEL e₀)).injective hc)
    (cf := cfFQ rep k (nEL e₀)) hscale hlc n 0 _ (pinv_start hκc κ rn _)
  rw [← List.range_eq_range'] at hPF
  exact bstep_undef_W hι hloc Real.compat_cS hdivS WF
    (lastGo_AnnR hι hloc rn _ _ (fun pa hpa => by cases hpa)) h1.symm
    (fun _ => foldOK_cls hι κ r hdef hsf rfl hshift hPF s p)

end FQ

end Risch.TB.L5

namespace Risch.TB

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I Risch.TB.AI Risch.TB.SF Risch.Analytic

/-- **(ADR 0063 S4-S3) Pass 1 refuses no `rootOverLog` on `sfIn` inputs or `NoLedgerRun` runs in
class** (`L5.loopA_ne_root`, `loopA_ne_root_nl`). -/
theorem loopA_ne_root_sfnl (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (r : ℝ)
    (hκ : RealK κ) (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hch : ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀)
    (hsf : sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀) (b : BSt (FQ k) (FQ (k + nEL e₀))) :
    (loopA (cfFQ rep k (nEL e₀)) (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms
      (fuelOf e₀) {} false BSt.init).1 ≠ .fail .rootOverLog b := by
  rcases hsf with hs | hn
  · exact L5.loopA_ne_root (φ := liftHom k (nEL e₀)) (liftHom k (nEL e₀)).injective κ (fun _ => rfl)
      (fun y hy => ANZ.of_Pc hy) hdef (sfIn_sub hs) hch (cf := cfFQ rep k (nEL e₀)) (fuelOf e₀) false
      BSt.init b
  · exact loopA_ne_root_nl rep k e₀ (NL.noLedgerB_of_run rep k e₀ hn) κ r hκ hdef hch b

/-- **TB-S8 on `sfIn` and `NoLedgerRun` (stage 2b-ii-b; widened, ADR 0063 S2-S1; S4-S2's first two
disjuncts, `buildFQ_complete` in `S8L.lean` has the third). The builder builds every input in class**: real
parameters, defined at `cS r`, a transcendental chain there, and `sfIn` or a run whose pass 1 keeps
an empty ledger and pushes no witness generator (`NoLedgerRun`). Every refusal is excluded:
`undefined` (TB-S6 against `ValidC`), `rootOverLog` (TB-S6 against `ChainTrans`), `internal` (never),
and `outOfScope`: not `"witness generator in pass 1"` (pass 1 refuses no `rootOverLog`), not the fuel
(TB-S12), not a repeated charge (`loopA_no_repeat`, `loopA_no_repeat_nl`), not an `undefined` after a
witness generator (`bpass_undef_cls`; none in a `NoLedgerRun` run). -/
theorem buildFQ_complete_sfnl (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (r : ℝ)
    (hκ : RealK κ) (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hch : ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀)
    (hsf : sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀) : ∃ c, buildFQ rep k e₀ = .ok c := by
  cases hb : buildFQ rep k e₀ with
  | ok c => exact ⟨c, rfl⟩
  | error why =>
    exfalso
    cases why with
    | undefined => exact buildFQ_undefined rep k e₀ hb ⟨κ, r, hκ, hdef⟩
    | rootOverLog =>
      obtain ⟨b, hla⟩ := buildFQ_rootOverLog_fail rep k e₀ hb
      exact loopA_ne_root_sfnl rep k e₀ κ r hκ hdef hch hsf b hla
    | internal m => exact buildFQ_ne_internal rep k e₀ m hb
    | outOfScope str =>
      have hb0 := hb
      have hι : Function.Injective (cfFQ rep k (nEL e₀)).ι := (liftHom k (nEL e₀)).injective
      unfold buildFQ buildC buildCT at hb
      dsimp only at hb
      split at hb
      · rename_i w b _ _ hla
        simp only [Except.error.injEq] at hb
        split_ifs at hb with h1 h2
        · exact loopA_ne_root_sfnl rep k e₀ κ r hκ hdef hch hsf b (by rw [hla, h1.1])
        · obtain ⟨rn', hr, hp⟩ := Ex.loopA_fail _ _ _ _ .init RefuseC.undefined b
            (by intro m h'; cases h') (by rw [hla, h2.1])
          rcases hsf with hsf | hsf
          · exact L5.bpass_undef_cls rep k e₀ κ r hdef hch hsf hr hp
          · obtain ⟨-, hW⟩ := NL.NoLedgerRun.reached hsf hr
            rw [hp] at hW
            have : NL.hasW b = true := h2.2
            rw [show NL.stOf (BR.fail RefuseC.undefined b) = b from rfl] at hW
            rw [hW] at this; cases this
        · subst hb
          rcases L5.loopA_oos _ _ _ _ _ _ (by rw [hla]) with hs | hs
          · exact fuelOf_sufficient rep k e₀ (hsf.imp_right (noWitRun_of_noLedgerRun _ _)) (hs ▸ hb0)
          · subst hs
            rcases hsf with hsf | hsf
            · exact L5.loopA_no_repeat (φ := liftHom k (nEL e₀)) hι κ r hdef (sfIn_sub hsf) hch
                (cf := cfFQ rep k (nEL e₀)) (fuelOf e₀) {} false BSt.init b .init (congrArg Prod.fst hla)
            · exact L5.loopA_no_repeat_nl (φ := liftHom k (nEL e₀)) hι κ r hdef hch
                (cf := cfFQ rep k (nEL e₀)) (fun _ hr => NL.NoLedgerRun.reached hsf hr) (fuelOf e₀) {}
                false BSt.init b .init (congrArg Prod.fst hla)
      all_goals
        repeat' (split at hb)
        all_goals first | exact pickC_ne_oos _ _ _ _ _ _ hb | simp at hb

end Risch.TB
