import Risch.TB.NL.OrdStep
import Risch.TB.NL.Mono

/-!
# ADR 0063 step 4.3: the symbol order along pass 1

Every state a pass without shifts ends in (finished, refused or re-basing) is in order when it has
no witness generator (`bpass_OI`): a refusal or a restart request keeps the state it was given, or
a split's intermediate state, which is the starting one when no witness was pushed
(`pushF_fold_st`).
-/

namespace Risch.TB.NL

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I CompPoly Risch.TB.SF Risch.TB.R3

set_option linter.unusedSectionVars false

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K]
  [DecidableEq K] [CharZero K] [ConstSpan K] {cf : BCfg K₀ K} {sub : List (ExprK K)}
  {sub0 : List (ExprK K₀)}

/-- A fold of witness pushes ends in its starting state or in one with a witness generator. -/
theorem pushF_fold_st {p : ℕ} {rn : BRun K} : ∀ (ws : List (LW K)) (r : BR K₀ K) (b0 : BSt K₀ K),
    (stOf r = b0 ∨ hasW (stOf r) = true) →
    (stOf (ws.foldl (pushF cf sub sub0 p rn) r) = b0 ∨
      hasW (stOf (ws.foldl (pushF cf sub sub0 p rn) r)) = true)
  | [], _, _, h => h
  | u :: ws, r, b0, h => by
    rw [List.foldl_cons]
    refine pushF_fold_st ws _ b0 ?_
    cases r with
    | go bb =>
      unfold pushF
      dsimp only
      split_ifs
      · exact h
      · split
        · exact h
        · split
          · right
            show List.any (bb.anns ++ [_]) _ = true
            rw [List.any_append]
            simp
          · exact h
    | _ => exact h

theorem pushF_fold_st' {p : ℕ} {rn : BRun K} {ws : List (LW K)} {r r' : BR K₀ K}
    (h : ws.foldl (pushF cf sub sub0 p rn) r = r') : stOf r' = stOf r ∨ hasW (stOf r') = true :=
  h ▸ pushF_fold_st ws r (stOf r) (.inl rfl)

theorem apply_nongo_st {b : BSt K₀ K} {p : ℕ} {a : AnnC K} {L : List (LedgerE K)}
    {a0 : Option (AnnC K₀ × List (LedgerE K₀))} {gen : Option Bool} {ev : List (ℕ × List ℚ × ℕ × ℕ)}
    {epos : List ℕ} {base : List (Piece K × Bool)} {r : BR K₀ K}
    (h : b.apply cf sub sub0 p a L a0 gen ev epos base = r) (hr : ∀ b', r ≠ .go b') : stOf r = b := by
  unfold BSt.apply at h
  split at h
  · subst h; exact absurd rfl (hr _)
  · subst h; rfl

theorem logRw_nongo_st {b : BSt K₀ K} {p : ℕ} {c : ExprK K} {r : BR K₀ K}
    (h : bstep.logRw cf sub sub0 b p c = r) (hr : ∀ b', r ≠ .go b') : stOf r = b := by
  unfold bstep.logRw at h
  dsimp only at h
  repeat' (split at h)
  all_goals first
    | (subst h; rfl)
    | exact apply_nongo_st h hr

section Pass

variable {e₀ : ExprK K₀}

/-- **Every outcome of a step keeps the order** when its state has no witness generator. -/
theorem bstep_OI' (hι : Function.Injective cf.ι) (hσ : ∀ j < cf.J, cf.σ.getD j 0 ≠ 0)
    {rn : BRun K} (hshift : rn.shift = []) {b : BSt K₀ K} {p : ℕ} (hb : OI cf b)
    (hW : hasW (stOf (bstep cf rn (e₀.mapC cf.ι).subterms sub0 b p)) = false) :
    OI cf (stOf (bstep cf rn (e₀.mapC cf.ι).subterms sub0 b p)) := by
  generalize hr : bstep cf rn (e₀.mapC cf.ι).subterms sub0 b p = r at hW ⊢
  by_cases hg : ∃ b', r = .go b'
  · obtain ⟨b', rfl⟩ := hg; exact bstep_OI hι hσ hshift hb hr hW
  have hng : ∀ b', r ≠ .go b' := fun b' h => hg ⟨b', h⟩
  unfold bstep at hr
  dsimp only at hr
  repeat' (split at hr)
  all_goals first
    | (subst hr; exact absurd rfl (hng _))
    | (subst hr; exact hb)
    | (rw [apply_nongo_st hr hng]; exact hb)
    | (rw [logRw_nongo_st hr hng]; exact hb)
    | (subst hr
       rw [apply_nongo_st ‹BSt.apply _ _ _ _ _ _ _ _ _ _ _ _ = _› hng]; exact hb)
    | (have hst := logRw_nongo_st hr hng
       have hf : List.foldl (pushF cf (e₀.mapC cf.ι).subterms sub0 p rn) _ _ = _ :=
         ‹List.foldl _ _ _ = BR.go _›
       obtain ⟨-, hnoW⟩ := pushF_fold_noW _ _ _ hf
       rw [hst] at hW ⊢
       rw [hnoW hW]
       exact hb)
    | (have hf : List.foldl (pushF cf (e₀.mapC cf.ι).subterms sub0 p rn) _ _ = r := hr
       rcases pushF_fold_st' hf with h1 | h1
       · rw [h1]; exact hb
       · rw [h1] at hW; cases hW)

/-- **A pass without shifts keeps the order** to wherever it ends, without a witness generator. -/
theorem pass_OI (hι : Function.Injective cf.ι) (hσ : ∀ j < cf.J, cf.σ.getD j 0 ≠ 0)
    {rn : BRun K} (hshift : rn.shift = []) : ∀ (ps : List ℕ) (b : BSt K₀ K), OI cf b →
      hasW (stOf (bpass.go cf rn (e₀.mapC cf.ι).subterms sub0 ps b)) = false →
      OI cf (stOf (bpass.go cf rn (e₀.mapC cf.ι).subterms sub0 ps b))
  | [], b, h, _ => h
  | p :: ps, b, h, hW => by
    simp only [bpass.go] at hW ⊢
    cases hs : bstep cf rn (e₀.mapC cf.ι).subterms sub0 b p with
    | go b' =>
      rw [hs] at hW
      dsimp only at hW ⊢
      have hE := pass_mono (cf := cf) (rn := rn) (sub := (e₀.mapC cf.ι).subterms) (sub0 := sub0) ps b'
      exact pass_OI hι hσ hshift ps b' (bstep_OI hι hσ hshift h hs (hE.noW hW)) hW
    | _ =>
      all_goals
        rw [hs] at hW
        dsimp only at hW ⊢
        have := bstep_OI' (e₀ := e₀) (sub0 := sub0) hι hσ hshift (p := p) h (by rw [hs]; exact hW)
        rw [hs] at this
        exact this

/-- **Pass 1's states are in order**, whatever the outcome, when they have no witness generator. -/
theorem bpass_OI (hι : Function.Injective cf.ι) (hσ : ∀ j < cf.J, cf.σ.getD j 0 ≠ 0)
    {rn : BRun K} (hshift : rn.shift = [])
    (hW : hasW (BR.st (bpass cf rn (e₀.mapC cf.ι).subterms sub0 [] [] (some []))) = false) :
    OI cf (BR.st (bpass cf rn (e₀.mapC cf.ι).subterms sub0 [] [] (some []))) := by
  unfold bpass at hW ⊢
  rw [← stOf_eq] at hW ⊢
  exact pass_OI hι hσ hshift _ _ ⟨LedOK.nil, Nat.zero_le _, OS.init⟩ hW

end Pass

end Risch.TB.NL
