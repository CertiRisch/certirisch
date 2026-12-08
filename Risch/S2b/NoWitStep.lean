import Risch.S2b.NoWitInv

/-!
# ADR 0051 S2b-P2: every builder step keeps the level-`0` invariant

Mirrors TB-S8a's `bstep_go_sinv` (`Risch/TB/SF.lean`) for `L0Inv`, on runs without a log
combination in their choices (`rn.lc = []`, which TB-S8's `reached_scale` gives in class).
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I Risch.TB.SF

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Risch.S2.ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [Risch.S2.ConstSpan K] {φ : K₀ →+* K}

theorem apply_L0 {cf : BCfg K₀ K} {e : ExprK K} {sub : List (ExprK K)} (hsub : sub = e.subterms)
    (hsf : ∀ y ∈ sub, (sfShape y).2 = true)
    (hnl : ∀ b, ExprK.exp b ∈ sub → xFreeE (ExprK.exp b) = false → hasLogS b = false)
    {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K} {p : ℕ} {a : AnnC K} {L : List (LedgerE K)}
    {a0 : Option (AnnC K₀ × List (LedgerE K₀))} {gen : Option Bool} {ev : List (ℕ × List ℚ × ℕ × ℕ)}
    {epos : List ℕ} {base : List (Piece K × Bool)} (hI : L0Inv sub b.s)
    (h : b.apply cf sub sub0 p a L a0 gen ev epos base = .go b')
    (hxf : ∀ node, sub[p]? = some node → xFreeE node = true → AnnXF a)
    (hc0 : ∀ d c q m, a = .genE d c q m → vecOf c b.s.n = 0) :
    L0Inv sub b'.s :=
  visit_L0Inv hsub hsf hnl hI (apply_fields h).1 hxf hc0

theorem pushF_fold_L0 {cf : BCfg K₀ K} {e : ExprK K} {sub : List (ExprK K)} (hsub : sub = e.subterms)
    (hsf : ∀ y ∈ sub, (sfShape y).2 = true)
    (hnl : ∀ b, ExprK.exp b ∈ sub → xFreeE (ExprK.exp b) = false → hasLogS b = false)
    {sub0 : List (ExprK K₀)} {p : ℕ} {rn : BRun K} :
    ∀ (ws : List (LW K)) (bb0 bb : BSt K₀ K), L0Inv sub bb0.s →
      ws.foldl (pushF cf sub sub0 p rn) (.go bb0) = .go bb → L0Inv sub bb.s
  | [], bb0, bb, hI, h => by cases h; exact hI
  | u :: ws, bb0, bb, hI, h => by
    rw [List.foldl_cons] at h
    cases hst : pushF cf sub sub0 p rn (.go bb0) u with
    | go bb1 =>
      rw [hst] at h
      refine pushF_fold_L0 hsub hsf hnl ws bb1 bb ?_ h
      unfold pushF at hst
      dsimp only at hst
      split_ifs at hst with h0
      · cases hst; exact hI
      split at hst
      · cases hst; exact hI
      split at hst
      · rename_i s' hv
        cases hst
        exact visit_L0Inv hsub hsf hnl hI hv (fun _ _ _ => by simp [AnnXF])
          (fun _ _ _ _ ha => nomatch ha)
      · cases hst
    | _ =>
      rw [hst, pushF_fold_nongo cf sub sub0 p rn ws _ (fun bb h' => by cases h')] at h
      cases h

theorem logRw_L0 {cf : BCfg K₀ K} {e : ExprK K} {sub : List (ExprK K)} (hsub : sub = e.subterms)
    (hsf : ∀ y ∈ sub, (sfShape y).2 = true)
    (hnl : ∀ b, ExprK.exp b ∈ sub → xFreeE (ExprK.exp b) = false → hasLogS b = false)
    {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K} {p : ℕ} {c : ExprK K} (hn : sub[p]? = some (.log c))
    (hS : SInv φ sub b.s) (hI : L0Inv sub b.s) (h : bstep.logRw cf sub sub0 b p c = .go b') :
    L0Inv sub b'.s := by
  unfold bstep.logRw at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals
    exact apply_L0 hsub hsf hnl hI h
      (xf_logRw hsub hS hn ‹b.s.get (posOf sub c) = some _› ‹spanQS _ (_ / _) = some _›
        ‹logConstAnn _ _ _ _ _ = Except.ok _›)
      (fun d c' q m ha => by
        obtain ⟨N', k', m', hrw⟩ := logConstAnn_rwL ‹logConstAnn _ _ _ _ _ = Except.ok _›
        rw [hrw] at ha
        cases ha)

/-- With no log combination in the choices, a genE annotation's combination is `0`. -/
theorem vecOf_cv_zero {rn : BRun K} (hlc : rn.lc = []) (p n : ℕ) (isExp : List Bool)
    (gpos : List ℕ) :
    vecOf ((List.range n).map fun j =>
      if isExp.getD j false then 0 else lookD (lookD rn.lc p []) (gpos.getD j 0) 0) n = 0 :=
  vecOf_zero (fun z hz => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hz
    split_ifs <;> simp [hlc, lookD]) n

/-- **Every builder step keeps the level-`0` invariant**, on runs without a log combination. -/
theorem bstep_go_L0 {cf : BCfg K₀ K} {rn : BRun K} (hlc : rn.lc = []) {e : ExprK K}
    {sub : List (ExprK K)} (hsub : sub = e.subterms) (hsf : ∀ y ∈ sub, (sfShape y).2 = true)
    (hnl : ∀ b, ExprK.exp b ∈ sub → xFreeE (ExprK.exp b) = false → hasLogS b = false)
    (hcst : ∀ c, ExprK.cst c ∈ sub → ∃ c₀, c = φ c₀)
    {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K} {p : ℕ} (hS : SInv φ sub b.s) (hB : BL φ b)
    (hI : L0Inv sub b.s) (h : bstep cf rn sub sub0 b p = .go b') : L0Inv sub b'.s := by
  unfold bstep at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals try have hfold := ‹List.foldl _ _ _ = BR.go _›
  all_goals first
    | exact apply_L0 hsub hsf hnl hI h (fun _ _ _ => trivial) (fun _ _ _ _ ha => nomatch ha)
    | exact logRw_L0 hsub hsf hnl ‹sub[p]? = some (.log _)› hS hI h
    | exact (‹∀ (b' : BSt K₀ K), _ = BR.go b' → False› _ h).elim
    | (rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
        exact (‹∀ (d : ℕ) (cv : List ℤ) (q : K) (m : List ℤ), _ = AnnC.genE d cv q m → False› _ _ _ _ hm).elim)
    | exact apply_L0 hsub hsf hnl hI h
        (fun nd hn hx => (xf_log_none hsub hS ‹sub[p]? = some (.log _)› ‹b.s.get (posOf sub _) = some _›
          ‹spanQS _ (_ / _) = none› nd hn hx).elim) (fun _ _ _ _ ha => nomatch ha)
    | exact apply_L0 hsub hsf hnl hI h
        (xf_exp_some hsub hS ‹sub[p]? = some (.exp _)› ‹b.s.get (posOf sub _) = some _›
          ‹spanQS _ (b.s.T.D _) = some _› _) (fun _ _ _ _ ha => nomatch ha)
    | skip
  -- the single-piece split
  all_goals first
    | exact apply_L0 hsub hsf hnl hI h
        (fun nd hn hx => (xf_log_none hsub hS ‹sub[p]? = some (.log _)›
          ‹b.s.get (posOf sub _) = some _› ‹spanQS _ (_ / _) = none› nd hn hx).elim)
        (fun _ _ _ _ ha => nomatch ha)
    | skip
  -- the split's pushes, then the rewrite
  case h_1 =>
    cases h
    have hap := ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _›
    have htry := ‹(_ <|> _) = some _›
    have hL := apply_L0 hsub hsf hnl hI hap ?g1 ?g2
    case g1 =>
      exact fun nd hn hx => (xf_exp_none hsub hS ‹sub[p]? = some (.exp _)›
        ‹b.s.get (posOf sub _) = some _› ‹spanQS _ _ = none› nd hn hx).elim
    case g2 =>
      intro d c q m ha
      rcases try_genE htry with ⟨m', hm⟩ | ⟨m', hm⟩ <;>
        (rw [hm] at ha; cases ha; exact vecOf_cv_zero hlc _ _ _ _)
    exact hL
  all_goals
    obtain ⟨v₀, k, hk, hvk⟩ := log_arg_F hsub hsf hS ‹sub[p]? = some (.log _)›
      ‹b.s.get (posOf sub _) = some _› ‹spanQS _ (_ / _) = none› (by assumption)
    obtain ⟨g1, wsP, hws, g2⟩ := split_lifts hB (by assumption) hk hvk
    have hfold' : List.foldl (pushF cf sub sub0 p rn) _ _ = _ := hfold
    have hI1 := pushF_fold_L0 hsub hsf hnl _ _ _ (by exact hI) hfold'
    rw [hws] at hfold'
    obtain ⟨f1, -, -⟩ := pushF_fold_sinv hsub hsf hcst b.s.n _ _ _
      (fun u hu => by
        obtain ⟨pc, hpc, rfl⟩ := List.mem_map.mp hu
        exact ⟨pc.1, pc.2, rfl, (g2 pc hpc).1, (g2 pc hpc).2⟩) (by exact le_rfl) (by exact hS) hfold'
    exact logRw_L0 hsub hsf hnl ‹sub[p]? = some (.log _)› f1 hI1 h

end Risch.S2b
