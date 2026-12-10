import Risch.S2b.NoWitPass

/-!
# ADR 0051 S2b-P2: the witness-certificate lemma

Structural part: with no split position in the choices (`rn.splitAt = []`), no builder step pushes a
witness generator (`bstep_go_noW`), so neither does a pass (`bpass_noW`).
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I Risch.TB.SF Risch.TB.W0
  Risch.TB.L5 Risch.TB.R3 Risch.TB.AI Risch.Analytic
open scoped Differential

section Struct

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K]
  [DecidableEq K] [CharZero K] [ConstSpan K] {cf : BCfg K₀ K}

theorem apply_noW {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K}
    {p : ℕ} {a : AnnC K} {L : List (LedgerE K)} {a0 : Option (AnnC K₀ × List (LedgerE K₀))}
    {gen : Option Bool} {ev : List (ℕ × List ℚ × ℕ × ℕ)} {epos : List ℕ} {base : List (Piece K × Bool)}
    (h : b.apply cf sub sub0 p a L a0 gen ev epos base = .go b') (ha : ∀ u hh, a ≠ .genW u hh)
    (hw : hasW b = false) : hasW b' = false := by
  unfold hasW at hw ⊢
  rw [(apply_fields h).2.1, List.any_append, hw, Bool.false_or]
  cases a <;> first | rfl | exact absurd rfl (ha _ _)

/-- **No builder step pushes a witness generator** without split positions. -/
theorem bstep_go_noW {rn : BRun K} (hsp : rn.splitAt = []) {sub : List (ExprK K)}
    {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K} {p : ℕ} (hw : hasW b = false)
    (h : bstep cf rn sub sub0 b p = .go b') : hasW b' = false := by
  unfold bstep at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals first
    | (refine apply_noW h ?_ hw; intro _ _ hh; cases hh; done)
    | exact hasW_logRw h hw
    | (rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
        exact (‹∀ (d : ℕ) (cv : List ℤ) (q : K) (m : List ℤ), _ = AnnC.genE d cv q m → False› _ _ _ _ hm).elim)
    | (simp [hsp] at *; done)
    | (cases h
       have hap := ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _›
       have htry := ‹(_ <|> _) = some _›
       have key := apply_noW hap ?g hw
       case g =>
         intro u hh ha
         rcases try_genE htry with ⟨m, hm⟩ | ⟨m, hm⟩ <;> (rw [hm] at ha; cases ha)
       exact key)


theorem bpass_go_noW {rn : BRun K} (hsp : rn.splitAt = []) {sub : List (ExprK K)}
    {sub0 : List (ExprK K₀)} : ∀ (ps : List ℕ) (b bb : BSt K₀ K), hasW b = false →
      bpass.go cf rn sub sub0 ps b = .go bb → hasW bb = false
  | [], b, bb, hw, h => by rw [bpass.go] at h; cases h; exact hw
  | p :: ps, b, bb, hw, h => by
    rw [bpass.go] at h
    cases hb : bstep cf rn sub sub0 b p with
    | go b' =>
      rw [hb] at h
      exact bpass_go_noW hsp ps b' bb (bstep_go_noW hsp hw hb) h
    | _ => rw [hb] at h; cases h

/-- **No pass pushes a witness generator** without split positions. -/
theorem bpass_noW {rn : BRun K} (hsp : rn.splitAt = []) {sub : List (ExprK K)}
    {sub0 : List (ExprK K₀)} {L : List (LedgerE K)} {epos : List ℕ}
    {L0 : Option (List (LedgerE K₀))} {bb : BSt K₀ K}
    (h : bpass cf rn sub sub0 L epos L0 = .go bb) : hasW bb = false :=
  bpass_go_noW hsp _ _ bb rfl h

end Struct


section Class

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K]
  [DecidableEq K] [CharZero K] [ConstSpan K] {φ : K₀ →+* K} {z₀ : ℂ} {κ'' : K₀ →+* M z₀}
  {S : Risch.Build.ExpLog (M z₀)} {e₀ : ExprK K₀}

/-- **A pass in class on the headline's scope never asks for a split.** -/
theorem bpass_noS (hι : Function.Injective φ) (κ : K₀ →+* ℂ)
    (hκ : ∀ c, κ'' c = algebraMap ℂ (M z₀) (κ c)) (hSP : ∀ y ∈ S.P, ANZ y)
    (hdef : e₀.Defined κ'' S (X z₀)) (hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true)
    (hnl : ∀ b, ExprK.exp b ∈ (e₀.mapC φ).subterms → xFreeE (ExprK.exp b) = false →
      hasLogS b = false)
    {cf : BCfg K₀ K} {rn : BRun K} (hscale : rn.scale = []) (hlc : rn.lc = [])
    (ps : List ℕ) (b' : BSt K₀ K) :
    bpass cf rn (e₀.mapC φ).subterms e₀.subterms [] [] (some []) ≠ .rescaleS ps b' := by
  have hκ' : ∀ c, (κ'' c)′ = 0 := fun c => by rw [hκ]; exact const_deriv z₀ _
  have hcst := fun c (hc : ExprK.cst c ∈ (e₀.mapC φ).subterms) => cst_mem_mapC hι hc
  obtain ⟨m, hP, h | h⟩ := walk_all hι κ hκ hSP hdef hsf hcst
    (cf := cf) hscale hlc (e₀.mapC φ).subterms.length 0 _
    (pinv_start hκ' κ rn ((some []).map fun L0 => (StC.init, [], L0)))
  · unfold bpass
    rw [List.range_eq_range', h]
    intro h'; cases h'
  · have hL := walk_L0 hι κ hκ hSP hdef hsf hcst hnl (cf := cf) hscale hlc
      (e₀.mapC φ).subterms.length 0 _
      (pinv_start hκ' κ rn ((some []).map fun L0 => (StC.init, [], L0)))
      ⟨by simp [StC.init, ExpArgsL0], fun pv hpv => by cases hpv⟩
    unfold bpass
    rw [List.range_eq_range', h]
    exact bstep_ne_rescaleS hι κ hsf hnl hP hL ps b'

/-- **No split position in class on the headline's scope**: every choice the run reaches has no
split position (nor, by TB-S8, a tower scale or a log combination). -/
theorem reached_noS (hι : Function.Injective φ) (κ : K₀ →+* ℂ)
    (hκ : ∀ c, κ'' c = algebraMap ℂ (M z₀) (κ c)) (hSP : ∀ y ∈ S.P, ANZ y)
    (hdef : e₀.Defined κ'' S (X z₀)) (hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true)
    (hch : ChainTrans (C := ℂ) κ'' S (X z₀) e₀)
    (hnl : ∀ b, ExprK.exp b ∈ (e₀.mapC φ).subterms → xFreeE (ExprK.exp b) = false →
      hasLogS b = false)
    {cf : BCfg K₀ K} {rn : BRun K} (hr : Reached cf (e₀.mapC φ).subterms e₀.subterms rn) :
    rn.splitAt = [] := by
  induction hr with
  | init => rfl
  | @step rn rn' tw tw' b hr hs ih =>
    obtain ⟨h1, h2⟩ := reached_scale hι κ hκ hSP hdef hsf hch hr
    unfold loopStep at hs
    dsimp only at hs
    split at hs
    · rename_i upd p b hb
      exact ((bpass_nr hι κ hκ hSP hdef hsf hch h1 h2).2 upd p hb).elim
    · rename_i ps b hb
      exact (bpass_noS hι κ hκ hSP hdef hsf hnl h1 h2 ps b hb).elim
    all_goals first
      | (split_ifs at hs; cases hs; exact ih)
      | cases hs

end Class


section FQ

theorem hasLogS_mapC {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K]
    [DecidableEq K] [CharZero K] (φ : K₀ → K) : ∀ e : ExprK K₀, hasLogS (e.mapC φ) = hasLogS e
  | .x => rfl
  | .cst _ => rfl
  | .add a b | .mul a b => by simp [ExprK.mapC, hasLogS, hasLogS_mapC φ a, hasLogS_mapC φ b]
  | .neg a | .inv a | .zpow a _ | .exp a => by simp [ExprK.mapC, hasLogS, hasLogS_mapC φ a]
  | .log _ => rfl

/-- No exp's argument mentions a log, in the run's terms. -/
theorem noLogArg_of {k J : ℕ} {ι : FQ k → FQ (k + J)} (hι : Function.Injective ι)
    {e₀ : ExprK (FQ k)} (h : expArgHasLog e₀ = false) :
    ∀ b, ExprK.exp b ∈ (e₀.mapC ι).subterms → xFreeE (ExprK.exp b) = false → hasLogS b = false := by
  intro b hb _
  rw [subterms_mapC hι] at hb
  obtain ⟨y, hy, hyb⟩ := List.mem_map.1 hb
  cases y <;> simp [ExprK.mapC] at hyb
  rename_i b₀
  subst hyb
  rw [hasLogS_mapC]
  by_contra hl
  obtain ⟨t, ht, c, rfl⟩ := exists_log_of_hasLogS b₀ (by simpa using hl)
  have : expArgHasLog e₀ = true := by
    unfold expArgHasLog
    rw [List.any_eq_true]
    exact ⟨_, hy, by simp only; rw [List.any_eq_true]; exact ⟨_, ht, rfl⟩⟩
  rw [h] at this; cases this

/-- **The witness-certificate lemma.** On an input in class with `sfIn` and no log in an exp's
argument, the builder's certificate has no witness generator. -/
theorem buildFQ_noW (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (r : ℝ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hch : ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀)
    (hsfin : sfIn e₀ = true) (hnl : expArgHasLog e₀ = false)
    {c : RepCertC (FQ k) (FQ (k + nEL e₀))} (hb : buildFQ rep k e₀ = .ok c) : c.hasW = false := by
  have hι : Function.Injective (cfFQ rep k (nEL e₀)).ι := (liftHom k (nEL e₀)).injective
  have hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true := sfIn_sub hsfin
  have hnl' := noLogArg_of (J := nEL e₀) hι hnl
  set sub := (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms with hsubdef
  unfold buildFQ buildC buildCT at hb
  dsimp only at hb
  rcases loopA_spec (cf := cfFQ rep k (nEL e₀)) (sub := sub) (sub0 := e₀.subterms) (fuelOf e₀) {} false
      BSt.init .init with ⟨bb, hf⟩ | ⟨bb, hf⟩ | ⟨hreach, hbp, hgf⟩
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
  rw [hla] at hbp hreach
  have hsp : rn.splitAt = [] :=
    reached_noS (φ := liftHom k (nEL e₀)) hι κ (fun _ => rfl) (fun y hy => ANZ.of_Pc hy) hdef hsf
      hch hnl' hreach
  have hw1 : hasW b1 = false := bpass_noW hsp hbp
  have hcW : ∀ (bb : BSt (FQ k) (FQ (k + nEL e₀))), hasW bb = false →
      (bb.cert (cfFQ rep k (nEL e₀)) sub).hasW = false ∧
      ({ bb.cert (cfFQ rep k (nEL e₀)) sub with descent := none } :
        RepCertC (FQ k) (FQ (k + nEL e₀))).hasW = false :=
    fun bb hw => ⟨hw, hw⟩
  split_ifs at hb
  · rcases List.mem_cons.1 (pickC_mem _ _ _ _ hb) with rfl | hm
    · exact (hcW b1 hw1).1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      subst hm; exact (hcW b1 hw1).2
  · split at hb
    · rename_i b2 hb2
      have hw2 : hasW b2 = false := bpass_noW (rn := { rn with shift := shiftsOf (cfFQ rep k (nEL e₀)) b1, charged := [] }) hsp hb2
      split_ifs at hb
      · have hm := pickC_mem _ _ _ _ hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact (hcW b2 hw2).1
        · exact (hcW b1 hw1).1
        · exact (hcW b1 hw1).2
      · have hm := pickC_mem _ _ _ _ hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact (hcW b1 hw1).1
        · exact (hcW b1 hw1).2
    · have hm := pickC_mem _ _ _ _ hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact (hcW b1 hw1).1
      · exact (hcW b1 hw1).2

end FQ

end Risch.S2b
