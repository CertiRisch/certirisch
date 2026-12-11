import Risch.TB.NL.RXVisit
import Risch.TB.NL.Spec
import Risch.TB.L17
import Risch.TB.CrossPassStep

/-!
# ADR 0063 step 2: one builder step keeps the exact realization

In a pass whose choices have no tower scale, no log combination and no shifts, a step that ends
with an empty ledger and no witness generator keeps `RX` (`bstep_go_rx`): every `go` branch is one
checker visit with pass 1's annotations, and a split pushes no witness (`pushF_fold_noW`).
-/

namespace Risch.TB.NL

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I CompPoly Risch.TB.SF Risch.TB.R3 Risch.Analytic
open Risch.Build (ExpLog)
open scoped Differential

set_option linter.unusedSectionVars false

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K] [DecidableEq K]
  [CharZero K] [ConstSpan K] {φ : K₀ →+* K} {z₀ : ℂ} {κ'' : K₀ →+* M z₀} {S : ExpLog (M z₀)}
  {e₀ : ExprK K₀}
  {K₁ : Type} [Field K₁] [DecidableEq K₁] [CharZero K₁] [ConstSpan K₁] {sub0 : List (ExprK K₁)}

/-- The fold of witness pushes extends the annotations; with no witness generator at its end it
pushed nothing. -/
theorem pushF_fold_noW {cf : BCfg K₁ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₁)} {p : ℕ}
    {rn : BRun K} : ∀ (ws : List (LW K)) (b0 bb : BSt K₁ K),
      ws.foldl (pushF cf sub sub0 p rn) (.go b0) = .go bb →
      b0.anns <+: bb.anns ∧ (hasW bb = false → bb = b0)
  | [], b0, bb, h => by
    simp only [List.foldl_nil, BR.go.injEq] at h; subst h
    exact ⟨List.prefix_refl _, fun _ => rfl⟩
  | u :: ws, b0, bb, h => by
    rw [List.foldl_cons] at h
    cases h1 : pushF cf sub sub0 p rn (.go b0) u with
    | go b1 =>
      rw [h1] at h
      obtain ⟨ih1, ih2⟩ := pushF_fold_noW ws b1 bb h
      unfold pushF at h1
      dsimp only at h1
      split_ifs at h1 with hz
      · cases h1; exact ⟨ih1, ih2⟩
      · split at h1
        · cases h1; exact ⟨ih1, ih2⟩
        · split at h1
          · cases h1
            refine ⟨(List.prefix_append _ _).trans ih1, fun hW => ?_⟩
            exfalso
            have hm : (p, AnnC.genW u (lookD rn.shift p 0)) ∈ bb.anns :=
              ih1.subset (List.mem_append_right _ (List.mem_singleton_self _))
            have : hasW bb = true := List.any_eq_true.mpr ⟨_, hm, rfl⟩
            rw [hW] at this; cases this
          · cases h1
    | _ =>
      rw [h1, pushF_fold_nongo cf sub sub0 p rn ws _ (fun _ h' => by cases h')] at h
      cases h

/-- A step through `apply` with an empty ledger at its end keeps `RX`. -/
theorem apply_rx (hι : Function.Injective φ) (hdef : e₀.Defined κ'' S (X z₀)) {cf : BCfg K₁ K}
    {b b' : BSt K₁ K} {p : ℕ} {a : AnnC K} {L : List (LedgerE K)}
    {a0 : Option (AnnC K₁ × List (LedgerE K₁))} {gen : Option Bool} {ev : List (ℕ × List ℚ × ℕ × ℕ)}
    {epos : List ℕ} {base : List (Piece K × Bool)} (I : RX φ κ'' S e₀ b.s) (hsh : ∀ h ∈ b.s.sh, h = 0)
    (h : b.apply cf (e₀.mapC φ).subterms sub0 p a L a0 gen ev epos base = .go b')
    (hL : b'.L = [])
    (hgenE : ∀ d c q m, a = .genE d c q m → d = 1 ∧ ∀ z ∈ c, z = 0)
    (hgenL : ∀ h, a = .genL h → h = 0) (hW : ∀ u hh, a ≠ .genW u hh)
    (hreg : IsRegularTowerK b'.s.T) : Nonempty (RX φ κ'' S e₀ b'.s) ∧ ∀ h ∈ b'.s.sh, h = 0 := by
  obtain ⟨hv, -, hLe⟩ := apply_fields_cs h
  rw [← hLe, hL] at hv
  exact I.visit hι hdef hsh hv hgenE hgenL hW hreg

/-- A log rewrite's annotations extend the state's. -/
theorem logRw_anns {cf : BCfg K₁ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₁)} {b b' : BSt K₁ K}
    {p : ℕ} {c : ExprK K} (h : bstep.logRw cf sub sub0 b p c = .go b') : b.anns <+: b'.anns := by
  unfold bstep.logRw at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals rw [(apply_fields_cs h).2.1]; exact List.prefix_append _ _

/-- **A log rewrite keeps the exact realization.** -/
theorem logRw_rx (hι : Function.Injective φ) (hdef : e₀.Defined κ'' S (X z₀)) {cf : BCfg K₁ K}
    {b b' : BSt K₁ K} {p : ℕ} {c : ExprK K} (I : RX φ κ'' S e₀ b.s) (hsh : ∀ h ∈ b.s.sh, h = 0)
    (h : bstep.logRw cf (e₀.mapC φ).subterms sub0 b p c = .go b') (hL : b'.L = [])
    (hreg : IsRegularTowerK b'.s.T) : Nonempty (RX φ κ'' S e₀ b'.s) ∧ ∀ h ∈ b'.s.sh, h = 0 := by
  unfold bstep.logRw at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals
    try obtain ⟨_, _, _, rfl⟩ := logConstAnn_rwL ‹logConstAnn _ _ _ _ _ = Except.ok _›
    refine apply_rx hι hdef I hsh h hL ?_ ?_ ?_ hreg
    · intro _ _ _ _ ha; cases ha
    · intro _ ha; cases ha
    · intro _ _ ha; cases ha

/-- **A split without witness generators, then the log rewrite, keeps the exact realization.** -/
theorem split_rx (hι : Function.Injective φ) (hdef : e₀.Defined κ'' S (X z₀)) {cf : BCfg K₁ K}
    {rn : BRun K} {p : ℕ} {c : ExprK K} {ws : List (LW K)} {b0 bb b' : BSt K₁ K}
    (hfold : ws.foldl (pushF cf (e₀.mapC φ).subterms sub0 p rn) (.go b0) = .go bb)
    (I : RX φ κ'' S e₀ b0.s) (hsh : ∀ h ∈ b0.s.sh, h = 0)
    (h : bstep.logRw cf (e₀.mapC φ).subterms sub0 bb p c = .go b') (hL : b'.L = [])
    (hW : hasW b' = false) (hreg : IsRegularTowerK b'.s.T) :
    Nonempty (RX φ κ'' S e₀ b'.s) ∧ ∀ h ∈ b'.s.sh, h = 0 := by
  obtain ⟨-, hnoW⟩ := pushF_fold_noW ws b0 bb hfold
  have hWb : hasW bb = false := by
    cases hb : hasW bb with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨x, hx, hxW⟩ := List.any_eq_true.mp hb
      have : hasW b' = true := List.any_eq_true.mpr ⟨x, (logRw_anns h).subset hx, hxW⟩
      rw [hW] at this; cases this
  have hs : bb = b0 := hnoW hWb
  subst hs
  exact logRw_rx hι hdef I hsh h hL hreg

/-- **One builder step keeps the exact realization**, in a pass with no tower scale, no log
combination and no shifts, when the step ends with an empty ledger and no witness generator. -/
theorem bstep_go_rx (hι : Function.Injective φ) (hdef : e₀.Defined κ'' S (X z₀))
    {cf : BCfg K₁ K} {rn : BRun K} (hscale : rn.scale = []) (hlc : rn.lc = [])
    (hshift : rn.shift = []) {b b' : BSt K₁ K} {p : ℕ} (I : RX φ κ'' S e₀ b.s)
    (hsh : ∀ h ∈ b.s.sh, h = 0) (hT : IsRegularTowerK b.s.T)
    (h : bstep cf rn (e₀.mapC φ).subterms sub0 b p = .go b')
    (hL : b'.L = []) (hW : hasW b' = false) :
    Nonempty (RX φ κ'' S e₀ b'.s) ∧ ∀ h ∈ b'.s.sh, h = 0 := by
  have hT' := bstep_go_rinv hT h
  have hsh0 : lookD rn.shift p (0 : K) = 0 := by rw [hshift]; rfl
  unfold bstep at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals try have hfold := ‹List.foldl _ _ _ = BR.go _›
  all_goals first
    | (refine apply_rx hι hdef I hsh h hL ?_ ?_ ?_ hT'
       · intro _ _ _ _ ha; cases ha
       · intro _ ha; cases ha
       · intro _ _ ha; cases ha)
    | (refine apply_rx hι hdef I hsh h hL ?_ ?_ ?_ hT'
       · intro _ _ _ _ ha; cases ha
       · intro _ ha; cases ha; exact hsh0
       · intro _ _ ha; cases ha)
    | exact logRw_rx hι hdef I hsh h hL hT'
    | (cases h
       have hap := ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _›
       refine apply_rx hι hdef I hsh hap hL ?_ ?_ ?_ hT'
       · intro d cv q' m' ha
         rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
           (rw [hm] at ha; exact genE_ann_ok hscale hlc ha)
       · intro _ ha
         rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;> (rw [hm] at ha; cases ha)
       · intro _ _ ha
         rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;> (rw [hm] at ha; cases ha))
    | skip
  all_goals first
    | (rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
        exact (‹∀ (d : ℕ) (cv : List ℤ) (q : K) (m : List ℤ), _ = AnnC.genE d cv q m → False› _ _ _ _ hm).elim)
    | skip
  all_goals try (cases h)
  case h_1.refl =>
    have hap := ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _›
    rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;> subst hm <;>
    · obtain ⟨⟨I'⟩, hs'⟩ := apply_rx hι hdef I hsh hap hL
        (fun _ _ _ _ ha => genE_ann_ok hscale hlc ha) (fun _ ha => by cases ha)
        (fun _ _ ha => by cases ha) hT'
      exact ⟨⟨I'⟩, hs'⟩
  all_goals first
    | exact (‹∀ (b' : BSt K₁ K), _ = BR.go b' → False› _ h).elim
    | skip
  -- the split's pushes (none: no witness generator), then the rewrite
  all_goals
    have hf : List.foldl (pushF cf _ _ p rn) _ _ = _ := hfold
    exact split_rx hι hdef hf (by exact I) (by exact hsh) h hL hW hT'

end Risch.TB.NL
