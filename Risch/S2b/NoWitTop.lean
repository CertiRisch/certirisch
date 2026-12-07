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

end Risch.S2b
