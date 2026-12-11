import Risch.TB.NL.RXL
import Risch.TB.NL.RXStep

/-!
# ADR 0063 step 4.3: one builder step on a ledger run keeps the exact realization

Step 2's `bstep_go_rx` with the realization taken over `K` (`RX` at `φ = id`, `κ''` reading the
symbols) and the builder's own input and base field kept apart (`sub0`, `K₁`): a step whose end
ledger is realized (`LReal`) keeps `RX` (`bstep_go_rxL`), in a pass with no tower scale, log
combination or shift and no witness generator.
-/

namespace Risch.TB.NL

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I CompPoly Risch.TB.SF Risch.TB.R3 Risch.Analytic
open Risch.Build (ExpLog)
open scoped Differential

set_option linter.unusedSectionVars false

variable {K₁ K : Type} [Field K₁] [DecidableEq K₁] [CharZero K₁] [ConstSpan K₁] [Field K] [DecidableEq K]
  [CharZero K] [ConstSpan K] {z₀ : ℂ} {κ'' : K →+* M z₀} {S : ExpLog (M z₀)}
  {e₀ : ExprK K} {sub0 : List (ExprK K₁)}

theorem _root_.Risch.M2I.ExprK.mapC_id (e : ExprK K) : e.mapC id = e := by
  induction e <;> simp_all [ExprK.mapC]

theorem _root_.Risch.M2I.ExprK.mapC_id' (e : ExprK K) : e.mapC ⇑(RingHom.id K) = e := by
  rw [RingHom.coe_id]; exact ExprK.mapC_id e

/-- A step through `apply` with an empty ledger at its end keeps `RX`. -/
theorem apply_rxL (hC : KC κ'') (hdef : e₀.Defined κ'' S (X z₀)) {cf : BCfg K₁ K}
    {b b' : BSt K₁ K} {p : ℕ} {a : AnnC K} {L : List (LedgerE K)}
    {a0 : Option (AnnC K₁ × List (LedgerE K₁))} {gen : Option Bool} {ev : List (ℕ × List ℚ × ℕ × ℕ)}
    {epos : List ℕ} {base : List (Piece K × Bool)} (I : RX (RingHom.id K) κ'' S e₀ b.s) (hsh : ∀ h ∈ b.s.sh, h = 0)
    (h : b.apply cf e₀.subterms sub0 p a L a0 gen ev epos base = .go b')
    (hLR : LReal κ'' S cf.σ b'.L)
    (hgenE : ∀ d c q m, a = .genE d c q m → d = 1 ∧ ∀ z ∈ c, z = 0)
    (hgenL : ∀ h, a = .genL h → h = 0) (hW : ∀ u hh, a ≠ .genW u hh)
    (hreg : IsRegularTowerK b'.s.T) : Nonempty (RX (RingHom.id K) κ'' S e₀ b'.s) ∧ ∀ h ∈ b'.s.sh, h = 0 := by
  obtain ⟨hv, -, hLe⟩ := apply_fields_cs h
  rw [hLe] at hLR
  have hv' : visitC cf.σ L (e₀.mapC (RingHom.id K)).subterms b.s p a = .ok b'.s := by
    rw [ExprK.mapC_id']; exact hv
  exact I.visitL hC hdef hLR hsh hv' hgenE hgenL hW hreg

/-- **A log rewrite keeps the exact realization.** -/
theorem logRw_rxL (hC : KC κ'') (hdef : e₀.Defined κ'' S (X z₀)) {cf : BCfg K₁ K}
    {b b' : BSt K₁ K} {p : ℕ} {c : ExprK K} (I : RX (RingHom.id K) κ'' S e₀ b.s) (hsh : ∀ h ∈ b.s.sh, h = 0)
    (h : bstep.logRw cf e₀.subterms sub0 b p c = .go b') (hLR : LReal κ'' S cf.σ b'.L)
    (hreg : IsRegularTowerK b'.s.T) : Nonempty (RX (RingHom.id K) κ'' S e₀ b'.s) ∧ ∀ h ∈ b'.s.sh, h = 0 := by
  unfold bstep.logRw at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals
    try obtain ⟨_, _, _, rfl⟩ := logConstAnn_rwL ‹logConstAnn _ _ _ _ _ = Except.ok _›
    refine apply_rxL hC hdef I hsh h hLR ?_ ?_ ?_ hreg
    · intro _ _ _ _ ha; cases ha
    · intro _ ha; cases ha
    · intro _ _ ha; cases ha

/-- **A split without witness generators, then the log rewrite, keeps the exact realization.** -/
theorem split_rxL (hC : KC κ'') (hdef : e₀.Defined κ'' S (X z₀)) {cf : BCfg K₁ K}
    {rn : BRun K} {p : ℕ} {c : ExprK K} {ws : List (LW K)} {b0 bb b' : BSt K₁ K}
    (hfold : ws.foldl (pushF cf e₀.subterms sub0 p rn) (.go b0) = .go bb)
    (I : RX (RingHom.id K) κ'' S e₀ b0.s) (hsh : ∀ h ∈ b0.s.sh, h = 0)
    (h : bstep.logRw cf e₀.subterms sub0 bb p c = .go b') (hLR : LReal κ'' S cf.σ b'.L)
    (hW : hasW b' = false) (hreg : IsRegularTowerK b'.s.T) :
    Nonempty (RX (RingHom.id K) κ'' S e₀ b'.s) ∧ ∀ h ∈ b'.s.sh, h = 0 := by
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
  exact logRw_rxL hC hdef I hsh h hLR hreg

/-- **One builder step keeps the exact realization**, in a pass with no tower scale, no log
combination and no shifts, when the step ends with an empty ledger and no witness generator. -/
theorem bstep_go_rxL (hC : KC κ'') (hdef : e₀.Defined κ'' S (X z₀))
    {cf : BCfg K₁ K} {rn : BRun K} (hscale : rn.scale = []) (hlc : rn.lc = [])
    (hshift : rn.shift = []) {b b' : BSt K₁ K} {p : ℕ} (I : RX (RingHom.id K) κ'' S e₀ b.s)
    (hsh : ∀ h ∈ b.s.sh, h = 0) (hT : IsRegularTowerK b.s.T)
    (h : bstep cf rn e₀.subterms sub0 b p = .go b')
    (hLR : LReal κ'' S cf.σ b'.L) (hW : hasW b' = false) :
    Nonempty (RX (RingHom.id K) κ'' S e₀ b'.s) ∧ ∀ h ∈ b'.s.sh, h = 0 := by
  have hT' := bstep_go_rinv hT h
  have hsh0 : lookD rn.shift p (0 : K) = 0 := by rw [hshift]; rfl
  unfold bstep at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals try have hfold := ‹List.foldl _ _ _ = BR.go _›
  all_goals first
    | (refine apply_rxL hC hdef I hsh h hLR ?_ ?_ ?_ hT'
       · intro _ _ _ _ ha; cases ha
       · intro _ ha; cases ha
       · intro _ _ ha; cases ha)
    | (refine apply_rxL hC hdef I hsh h hLR ?_ ?_ ?_ hT'
       · intro _ _ _ _ ha; cases ha
       · intro _ ha; cases ha; exact hsh0
       · intro _ _ ha; cases ha)
    | exact logRw_rxL hC hdef I hsh h hLR hT'
    | (cases h
       have hap := ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _›
       refine apply_rxL hC hdef I hsh hap hLR ?_ ?_ ?_ hT'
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
    · obtain ⟨⟨I'⟩, hs'⟩ := apply_rxL hC hdef I hsh hap hLR
        (fun _ _ _ _ ha => genE_ann_ok hscale hlc ha) (fun _ ha => by cases ha)
        (fun _ _ ha => by cases ha) hT'
      exact ⟨⟨I'⟩, hs'⟩
  all_goals first
    | exact (‹∀ (b' : BSt K₁ K), _ = BR.go b' → False› _ h).elim
    | skip
  -- the split's pushes (none: no witness generator), then the rewrite
  all_goals
    have hf : List.foldl (pushF cf _ _ p rn) _ _ = _ := hfold
    exact split_rxL hC hdef hf (by exact I) (by exact hsh) h hLR hW hT'

end Risch.TB.NL
