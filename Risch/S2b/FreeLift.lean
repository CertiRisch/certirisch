import Risch.S2b.FreeExpF1

/-!
# ADR 0051 S2b-P2: the free-ledger lemma's step invariants along whole passes

A pass's start state, with any starting ledger, is in TB-S8's walk invariant `PInv` (`PInv` reads
the checker state, not the ledger), so pass 2 is covered as pass 1 is. Any invariant every in-class
step keeps holds along the walk (`walk_inv`) and at a finished pass (`bpass_inv`). The free-ledger
lemma's invariant `FrInv` (the level-`0` and image invariants, the ledger invariants, the log half,
no witness generator) is kept by every step on the headline's scope (`bstep_go_FrInv`).
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I Risch.TB.SF Risch.TB.R3
  Risch.TB.L5 Risch.TB.Sat Risch.TB.AI Risch.Analytic CompPoly
open scoped Differential

section Walk

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K]
  [DecidableEq K] [CharZero K] [ConstSpan K] {φ : K₀ →+* K} {z₀ : ℂ} {κ'' : K₀ →+* M z₀}
  {S : Risch.Build.ExpLog (M z₀)} {e₀ : ExprK K₀}

/-- **A pass's initial state with any starting ledger** is in the walk's invariant. -/
theorem pinv_start' (hκ : ∀ c, (κ'' c)′ = 0) (κ : K₀ →+* ℂ) (rn : BRun K)
    (L : List (LedgerE K)) (epos : List ℕ) (m0 : Option (Mirror K₀)) :
    PInv φ κ'' S e₀ κ rn 0 (⟨StC.init, [], L, epos, [], [], [], m0, []⟩ : BSt K₀ K) :=
  ⟨RI.init hκ, ⟨⟨.base, .base⟩, (fun pv h => by cases h)⟩, (fun e he => by cases he),
    IsRegularTowerK.base, ⟨Risch.TB.AI.ShOK.init _, (fun e he => by cases he), (fun e he => by cases he)⟩,
    ⟨_, SIc.init rn⟩, rfl⟩

/-- **Any invariant kept by every in-class step holds along the walk.** -/
theorem walk_inv (hι : Function.Injective φ) (κ : K₀ →+* ℂ)
    (hκ : ∀ c, κ'' c = algebraMap ℂ (M z₀) (κ c)) (hSP : ∀ y ∈ S.P, ANZ y)
    (hdef : e₀.Defined κ'' S (X z₀)) (hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true)
    (hcst : ∀ c, ExprK.cst c ∈ (e₀.mapC φ).subterms → ∃ c₀, c = φ c₀)
    {cf : BCfg K₀ K} {rn : BRun K} (hscale : rn.scale = []) (hlc : rn.lc = [])
    (Q : BSt K₀ K → Prop)
    (hstep : ∀ (a : ℕ) (b b' : BSt K₀ K), PInv φ κ'' S e₀ κ rn a b → Q b →
      bstep cf rn (e₀.mapC φ).subterms e₀.subterms b a = .go b' → Q b') :
    ∀ (k a : ℕ) (b : BSt K₀ K), PInv φ κ'' S e₀ κ rn a b → Q b →
      Q (W0.lastGo cf rn (e₀.mapC φ).subterms e₀.subterms (List.range' a k) b)
  | 0, a, b, _, hQ => by simpa [List.range', W0.lastGo] using hQ
  | k + 1, a, b, hP, hQ => by
    obtain ⟨⟨I⟩, hS, hB, hT, hQA, ⟨cls, hSI⟩, hpos⟩ := hP
    have hκ' : ∀ c, (κ'' c)′ = 0 := fun c => by rw [hκ]; exact const_deriv z₀ _
    have hsf' : ∀ y ∈ (e₀.mapC φ).subterms, (sfShape y).2 = true := by
      intro y hy
      rw [subterms_mapC hι] at hy
      obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp hy
      rw [sfShape_mapC]; exact hsf y₀ hy₀
    rw [List.range'_succ]
    simp only [W0.lastGo]
    cases h : bstep cf rn (e₀.mapC φ).subterms e₀.subterms b a with
    | go b' =>
      dsimp only
      have hQ' := hstep a b b' ⟨⟨I⟩, hS, hB, hT, hQA, ⟨cls, hSI⟩, hpos⟩ hQ h
      obtain ⟨I'⟩ := bstep_go_ri hι hκ' hdef hsf hcst hscale hlc I hS hB hT
        (fun c v hn hg h0 hsp u hu =>
          ((split_arg hι κ hκ hSP hdef hsf I hS hQA.1 hQA.2.1 hn hg h0 hsp).2.1 u hu).imp
            (fun ⟨a, ha, hnv⟩ => ha ▸ witOK_of_NV κ hκ hnv) id) h
      obtain ⟨hS', hB'⟩ := Risch.TB.SF.bstep_go_sinv (φ := φ) rfl hsf' hcst hS hB h
      obtain ⟨cls', hSI'⟩ := bstep_SI hι hκ hSP hdef hsf I hS hQA hSI h
      exact walk_inv hι κ hκ hSP hdef hsf hcst hscale hlc Q hstep k (a + 1) b'
        ⟨⟨I'⟩, hS', hB', bstep_go_rinv hT h, bstep_QA hι hκ hSP hdef hsf hcst I hS hQA h, ⟨cls', hSI'⟩,
          by rw [bstep_go_fst h, hpos, List.range_succ]⟩ hQ'
    | _ => exact hQ

/-- **At a finished pass in class**, an invariant every in-class step keeps holds. -/
theorem bpass_inv (hι : Function.Injective φ) (κ : K₀ →+* ℂ)
    (hκ : ∀ c, κ'' c = algebraMap ℂ (M z₀) (κ c)) (hSP : ∀ y ∈ S.P, ANZ y)
    (hdef : e₀.Defined κ'' S (X z₀)) (hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true)
    {cf : BCfg K₀ K} {rn : BRun K} (hscale : rn.scale = []) (hlc : rn.lc = [])
    (Q : BSt K₀ K → Prop)
    (hstep : ∀ (a : ℕ) (b b' : BSt K₀ K), PInv φ κ'' S e₀ κ rn a b → Q b →
      bstep cf rn (e₀.mapC φ).subterms e₀.subterms b a = .go b' → Q b')
    {L : List (LedgerE K)} {epos : List ℕ} {L0 : Option (List (LedgerE K₀))} {b1 : BSt K₀ K}
    (hQ0 : Q ⟨StC.init, [], L, epos, [], [], [], L0.map fun L0 => (StC.init, [], L0), []⟩)
    (h : bpass cf rn (e₀.mapC φ).subterms e₀.subterms L epos L0 = .go b1) : Q b1 := by
  have hκ' : ∀ c, (κ'' c)′ = 0 := fun c => by rw [hκ]; exact const_deriv z₀ _
  have hcst := fun c (hc : ExprK.cst c ∈ (e₀.mapC φ).subterms) => cst_mem_mapC hι hc
  have hP0 := pinv_start' (φ := φ) (S := S) (e₀ := e₀) hκ' κ rn L epos (L0.map fun L0 => (StC.init, [], L0))
  have hW := walk_inv hι κ hκ hSP hdef hsf hcst hscale hlc Q hstep (e₀.mapC φ).subterms.length 0 _ hP0 hQ0
  obtain ⟨m, hPm, hg | hg⟩ := walk_all hι κ hκ hSP hdef hsf hcst (cf := cf) hscale hlc
    (e₀.mapC φ).subterms.length 0 _ hP0
  · unfold bpass at h
    rw [List.range_eq_range', hg] at h
    cases h; exact hW
  · unfold bpass at h
    rw [List.range_eq_range', hg] at h
    exact hstep m _ _ hPm hW h

end Walk


section Shape

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K]
  [DecidableEq K] [CharZero K] [ConstSpan K]

/-- The ledger's shape: within `J`, entry `i` at index `i`. -/
def LedJ (J : ℕ) (L : List (LedgerE K)) : Prop :=
  L.length ≤ J ∧ ∀ (i : ℕ) (e : LedgerE K), L[i]? = some e → e.idx = i

theorem LedJ.snoc {J : ℕ} {L : List (LedgerE K)} (h : LedJ J L) (hlt : L.length < J) (e : LedgerE K)
    (he : e.idx = L.length) : LedJ J (L ++ [e]) := by
  refine ⟨by simp; omega, fun i e' he' => ?_⟩
  by_cases hi : i < L.length
  · rw [List.getElem?_append_left hi] at he'; exact h.2 i e' he'
  · rw [List.getElem?_append_right (by omega)] at he'
    have : i - L.length = 0 := by
      by_contra hne
      simp [List.getElem?_eq_none (by simp; omega : [e].length ≤ i - L.length)] at he'
    rw [this] at he'; simp at he'; subst he'; rw [he]; omega

theorem logRw_LedJ {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K}
    {p : ℕ} {c : ExprK K} (hD : LedJ cf.J b.L) (hv : ∀ v, b.s.get (posOf sub c) = some v → v ≠ 0)
    (h : bstep.logRw cf sub sub0 b p c = .go b') : LedJ cf.J b'.L := by
  unfold bstep.logRw at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals
    obtain ⟨-, -, hL⟩ := apply_fields h
    have hκ := kappa_ne_zero (hv _ ‹b.s.get (posOf sub c) = some _›) ‹constOfK _ = some _›
    rcases logConstAnn_ledger hκ ‹logConstAnn _ _ _ _ _ = Except.ok _› with hs | ⟨hJ, κ0, -, hL', -⟩
    · rw [hL, hs]; exact hD
    · rw [hL, hL']; exact hD.snoc hJ _ rfl

theorem bstep_go_LedJ {cf : BCfg K₀ K} {rn : BRun K} (hsp : rn.splitAt = [])
    {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K} {p : ℕ} (hD : LedJ cf.J b.L)
    (h : bstep cf rn sub sub0 b p = .go b') : LedJ cf.J b'.L := by
  unfold bstep at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals first
    | (rw [(apply_fields h).2.2]; exact hD)
    | (rw [(apply_fields h).2.2]; exact hD.snoc ‹_› _ rfl)
    | (refine logRw_LedJ hD ?_ h
       intro v hv'
       revert hv'
       rw [‹b.s.get (posOf sub _) = some _›]
       intro hv'
       rw [← Option.some.inj hv']
       assumption)
    | exact (‹∀ (b' : BSt K₀ K), _ = BR.go b' → False› _ h).elim
    | (cases h
       dsimp only
       rw [(apply_fields ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _›).2.2]
       exact hD)
    | (rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
        exact (‹∀ (d : ℕ) (cv : List ℤ) (q : K) (m : List ℤ), _ = AnnC.genE d cv q m → False› _ _ _ _ hm).elim)
    | (simp [hsp] at *; done)

end Shape


section Class

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K]
  [DecidableEq K] [CharZero K] [ConstSpan K] {φ : K₀ →+* K} {z₀ : ℂ} {κ'' : K₀ →+* M z₀}
  {S : Risch.Build.ExpLog (M z₀)} {e₀ : ExprK K₀}

variable (φ) in
/-- **The free-ledger lemma's pass invariant.** -/
def FrInv (sub : List (ExprK K)) (J : ℕ) (b : BSt K₀ K) : Prop :=
  L0Inv sub b.s ∧ IInv (φ := φ) sub b.s ∧ LedI φ b.L ∧ LedJ J b.L ∧ LogFr b ∧ W0.hasW b = false

/-- A pass's start state with a ledger satisfying the ledger parts. -/
theorem FrInv.start {sub : List (ExprK K)} {J : ℕ} {L : List (LedgerE K)} (hD : LedI φ L)
    (hJ : LedJ J L) (hlf : PrefInd (logBs L) ∧ ∀ x ∈ logBs L, x ≠ 0) (epos : List ℕ)
    (m0 : Option (Mirror K₀)) :
    FrInv φ sub J (⟨StC.init, [], L, epos, [], [], [], m0, []⟩ : BSt K₀ K) :=
  ⟨⟨by simp [StC.init, ExpArgsL0], fun pv hpv => by cases hpv⟩,
    ⟨by simp [StC.init, ExpArgsI], fun pv hpv => (by cases hpv), ⟨rfl, fun j => j.elim0⟩⟩,
    hD, hJ, hlf, rfl⟩

/-- **Every in-class step on the headline's scope keeps `FrInv`.** -/
theorem bstep_go_FrInv (hι : Function.Injective φ) {cf : BCfg K₀ K} (hιc : cf.ι = ⇑φ)
    (hok : LogRelOK cf) {rn : BRun K} (hlc : rn.lc = []) (hsp : rn.splitAt = [])
    (hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true)
    (hnl : ∀ b, ExprK.exp b ∈ (e₀.mapC φ).subterms → xFreeE (ExprK.exp b) = false →
      hasLogS b = false)
    (hexp : ∀ b, ExprK.exp b ∈ (e₀.mapC φ).subterms → noEL b = true)
    {κ : K₀ →+* ℂ} {a : ℕ} {b b' : BSt K₀ K} (hP : PInv φ κ'' S e₀ κ rn a b)
    (hF : FrInv φ (e₀.mapC φ).subterms cf.J b)
    (h : bstep cf rn (e₀.mapC φ).subterms e₀.subterms b a = .go b') :
    FrInv φ (e₀.mapC φ).subterms cf.J b' := by
  obtain ⟨-, hS, hB, hT, -, -, -⟩ := hP
  obtain ⟨hL, hI, hD, hJ, hlf, hw⟩ := hF
  have hcst := fun c (hc : ExprK.cst c ∈ (e₀.mapC φ).subterms) => cst_mem_mapC hι hc
  have hsf' : ∀ y ∈ (e₀.mapC φ).subterms, (sfShape y).2 = true := by
    intro y hy
    rw [subterms_mapC hι] at hy
    obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp hy
    rw [sfShape_mapC]; exact hsf y₀ hy₀
  exact ⟨bstep_go_L0 hlc rfl hsf' hnl hcst hS hB hL h, bstep_go_IInv hιc hlc hsp rfl hexp hcst hI h,
    bstep_go_LedI hsp rfl hexp hI hL hT hD h, bstep_go_LedJ hsp hJ h, bstep_go_logfr hok hsp hw hlf h,
    bstep_go_noW hsp hw h⟩

/-- **A finished in-class pass on the headline's scope keeps `FrInv`** from its starting ledger. -/
theorem bpass_FrInv (hι : Function.Injective φ) (κ : K₀ →+* ℂ)
    (hκ : ∀ c, κ'' c = algebraMap ℂ (M z₀) (κ c)) (hSP : ∀ y ∈ S.P, ANZ y)
    (hdef : e₀.Defined κ'' S (X z₀)) (hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true)
    (hnl : ∀ b, ExprK.exp b ∈ (e₀.mapC φ).subterms → xFreeE (ExprK.exp b) = false →
      hasLogS b = false)
    (hexp : ∀ b, ExprK.exp b ∈ (e₀.mapC φ).subterms → noEL b = true)
    {cf : BCfg K₀ K} (hιc : cf.ι = ⇑φ) (hok : LogRelOK cf) {rn : BRun K} (hscale : rn.scale = [])
    (hlc : rn.lc = []) (hsp : rn.splitAt = [])
    {L : List (LedgerE K)} {epos : List ℕ} {L0 : Option (List (LedgerE K₀))} {b1 : BSt K₀ K}
    (hD : LedI φ L) (hJ : LedJ cf.J L) (hlf : PrefInd (logBs L) ∧ ∀ x ∈ logBs L, x ≠ 0)
    (h : bpass cf rn (e₀.mapC φ).subterms e₀.subterms L epos L0 = .go b1) :
    FrInv φ (e₀.mapC φ).subterms cf.J b1 :=
  bpass_inv hι κ hκ hSP hdef hsf hscale hlc (FrInv φ (e₀.mapC φ).subterms cf.J)
    (fun _ _ _ hP hF hs => bstep_go_FrInv hι hιc hok hlc hsp hsf hnl hexp hP hF hs)
    (FrInv.start hD hJ hlf epos _) h

end Class


section FQ

theorem logRelOK_FQ (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x) (k J : ℕ) :
    LogRelOK (cfFQ rep k J) :=
  ⟨fun _ _ _ _ h => logRel_some_spec h, fun bs κ h h0 => logRel_none_sound rep hrep k J bs κ h0 h⟩

/-- **The driver: every certificate the builder returns on the headline's scope takes its ledger
from a finished pass in `FrInv`** (pass 1 under reached choices, or pass 2 from pass 1's ledger). -/
theorem buildFQ_FrInv (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x) (k : ℕ)
    (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (r : ℝ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hch : ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀)
    (hsfin : sfIn e₀ = true) (hnl : expArgHasLog e₀ = false) (hn1 : expArgHasXFreeExp e₀ = false)
    (hn2 : xFreeExpArgHasExp e₀ = false)
    {c : RepCertC (FQ k) (FQ (k + nEL e₀))} (hb : buildFQ rep k e₀ = .ok c) :
    ∃ (rn : BRun (FQ (k + nEL e₀))) (bb : BSt (FQ k) (FQ (k + nEL e₀))),
      Reached (cfFQ rep k (nEL e₀)) (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms rn ∧
      rn.scale = [] ∧ rn.lc = [] ∧ rn.splitAt = [] ∧
      (bpass (cfFQ rep k (nEL e₀)) rn (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms
          [] [] (some []) = .go bb ∨
        ∃ b1, bpass (cfFQ rep k (nEL e₀)) rn (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms
            [] [] (some []) = .go b1 ∧
          bpass (cfFQ rep k (nEL e₀)) { rn with shift := shiftsOf (cfFQ rep k (nEL e₀)) b1, charged := [] }
            (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms b1.L b1.epos
            (b1.m0.map (·.2.2)) = .go bb) ∧
      FrInv (liftHom k (nEL e₀)) (e₀.mapC (liftHom k (nEL e₀))).subterms (nEL e₀) bb ∧
      c.ledger = setFlags bb.L bb.anns bb.L := by
  have hι : Function.Injective (liftHom k (nEL e₀)) := (liftHom k (nEL e₀)).injective
  have hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true := sfIn_sub hsfin
  have hnl' := noLogArg_of (J := nEL e₀) hι hnl
  have hexp := exp_args_noEL_mapC (J := nEL e₀) hι (exp_args_noEL hsfin hnl hn1 hn2)
  have hok := logRelOK_FQ rep hrep k (nEL e₀)
  set cf := cfFQ rep k (nEL e₀) with hcf
  have hιc : cf.ι = ⇑(liftHom k (nEL e₀)) := rfl
  set sub := (e₀.mapC cf.ι).subterms with hsubdef
  unfold buildFQ buildC buildCT at hb
  dsimp only at hb
  rcases loopA_spec (cf := cf) (sub := sub) (sub0 := e₀.subterms) (fuelOf e₀) {} false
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
  obtain ⟨hscale, hlc⟩ := reached_scale (φ := liftHom k (nEL e₀)) hι κ (fun _ => rfl)
    (fun y hy => ANZ.of_Pc hy) hdef hsf hch hreach
  have hsp : rn.splitAt = [] :=
    reached_noS (φ := liftHom k (nEL e₀)) hι κ (fun _ => rfl) (fun y hy => ANZ.of_Pc hy) hdef hsf
      hch hnl' hreach
  have hF1 : FrInv (liftHom k (nEL e₀)) sub (nEL e₀) b1 :=
    bpass_FrInv (φ := liftHom k (nEL e₀)) hι κ (fun _ => rfl) (fun y hy => ANZ.of_Pc hy) hdef hsf
      hnl' hexp hιc hok hscale hlc hsp (fun e he => by cases he) ⟨Nat.zero_le _, fun i e he => by simp at he⟩
      ⟨fun i hi => by simp [logBs] at hi, fun x hx => by simp [logBs] at hx⟩ hbp
  have hcert : ∀ bb : BSt (FQ k) (FQ (k + nEL e₀)), (bb.cert cf sub).ledger = setFlags bb.L bb.anns bb.L ∧
      ({ bb.cert cf sub with descent := none } : RepCertC (FQ k) (FQ (k + nEL e₀))).ledger =
        setFlags bb.L bb.anns bb.L := fun bb => ⟨rfl, rfl⟩
  have one : ∀ c', c' = b1.cert cf sub ∨ c' = { b1.cert cf sub with descent := none } →
      ∃ (rn : BRun (FQ (k + nEL e₀))) (bb : BSt (FQ k) (FQ (k + nEL e₀))),
        Reached cf sub e₀.subterms rn ∧ rn.scale = [] ∧ rn.lc = [] ∧ rn.splitAt = [] ∧
        (bpass cf rn sub e₀.subterms [] [] (some []) = .go bb ∨
          ∃ b1, bpass cf rn sub e₀.subterms [] [] (some []) = .go b1 ∧
            bpass cf { rn with shift := shiftsOf cf b1, charged := [] } sub e₀.subterms b1.L b1.epos
              (b1.m0.map (·.2.2)) = .go bb) ∧
        FrInv (liftHom k (nEL e₀)) sub (nEL e₀) bb ∧ c'.ledger = setFlags bb.L bb.anns bb.L := by
    rintro c' (rfl | rfl)
    · exact ⟨rn, b1, hreach, hscale, hlc, hsp, .inl hbp, hF1, (hcert b1).1⟩
    · exact ⟨rn, b1, hreach, hscale, hlc, hsp, .inl hbp, hF1, (hcert b1).2⟩
  split_ifs at hb
  · rcases List.mem_cons.1 (pickC_mem _ _ _ _ hb) with rfl | hm
    · exact one _ (.inl rfl)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      exact one _ (.inr hm)
  · split at hb
    · rename_i b2 hb2
      have hF2 : FrInv (liftHom k (nEL e₀)) sub (nEL e₀) b2 :=
        bpass_FrInv (φ := liftHom k (nEL e₀)) (rn := { rn with shift := shiftsOf cf b1, charged := [] }) hι κ
          (fun _ => rfl) (fun y hy => ANZ.of_Pc hy) hdef hsf hnl' hexp hιc hok hscale hlc hsp
          hF1.2.2.1 hF1.2.2.2.1 hF1.2.2.2.2.1 hb2
      split_ifs at hb
      · have hm := pickC_mem _ _ _ _ hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact ⟨rn, b2, hreach, hscale, hlc, hsp, .inr ⟨b1, hbp, hb2⟩, hF2, (hcert b2).1⟩
        · exact one _ (.inl rfl)
        · exact one _ (.inr rfl)
      · have hm := pickC_mem _ _ _ _ hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact one _ (.inl rfl)
        · exact one _ (.inr rfl)
    · have hm := pickC_mem _ _ _ _ hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact one _ (.inl rfl)
      · exact one _ (.inr rfl)

end FQ

end Risch.S2b
