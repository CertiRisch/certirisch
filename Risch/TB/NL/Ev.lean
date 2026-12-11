import Risch.TB.NL.Mono

/-!
# ADR 0063 step 3: an empty ledger records no log constant

`ev` (the log constants pass 1 recorded, which make `buildCT` run pass 2) grows only together with a
new ledger entry. So a pass state with an empty ledger has `ev = []` (`pass_ev`).
-/

namespace Risch.TB.NL

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I

set_option linter.unusedSectionVars false

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K]
  [DecidableEq K] [CharZero K] [ConstSpan K] {cf : BCfg K₀ K} {sub : List (ExprK K)}
  {sub0 : List (ExprK K₀)}

/-- An empty ledger has recorded no log constant. -/
def EvP (b : BSt K₀ K) : Prop := b.L = [] → b.ev = []

theorem logConstAnn_new {b : BSt K₀ K} {N : ℕ} {k : List ℤ} {κ : K} {a : AnnC K}
    {L' : List (LedgerE K)} (h : logConstAnn cf b N k κ = .ok (a, L', true)) : L' ≠ [] := by
  unfold logConstAnn at h
  dsimp only at h
  repeat' (split at h)
  all_goals first
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, h⟩ := h; cases h; done)
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; simp)
    | (cases h; done)
    | skip

theorem apply_ev {b : BSt K₀ K} {p : ℕ} {a : AnnC K} {L : List (LedgerE K)}
    {a0 : Option (AnnC K₀ × List (LedgerE K₀))} {gen : Option Bool} {ev : List (ℕ × List ℚ × ℕ × ℕ)}
    {epos : List ℕ} {base : List (Piece K × Bool)} (hb : EvP b) (hev : L = [] → ev = []) :
    EvP (stOf (b.apply cf sub sub0 p a L a0 gen ev epos base)) := by
  unfold BSt.apply
  split
  · exact hev
  · exact hb

theorem apply_ev_same {b : BSt K₀ K} {p : ℕ} {a : AnnC K} {L : List (LedgerE K)}
    {a0 : Option (AnnC K₀ × List (LedgerE K₀))} {gen : Option Bool}
    {epos : List ℕ} {base : List (Piece K × Bool)} (hb : EvP b) (hL : b.L <+: L) :
    EvP (stOf (b.apply cf sub sub0 p a L a0 gen b.ev epos base)) :=
  apply_ev hb fun h0 => hb (List.prefix_nil.mp (h0 ▸ hL))

theorem logRw_ev {b : BSt K₀ K} {p : ℕ} {c : ExprK K} (hb : EvP b) :
    EvP (stOf (bstep.logRw cf sub sub0 b p c)) := by
  unfold bstep.logRw
  dsimp only
  split
  · exact hb
  split
  · exact hb
  split
  · exact hb
  split
  · exact hb
  rename_i a L' isNew hlc
  refine apply_ev hb ?_
  intro h0
  cases isNew
  · exact hb (List.prefix_nil.mp (h0 ▸ logConstAnn_L hlc))
  · exact absurd h0 (logConstAnn_new hlc)

theorem pushF_ev {p : ℕ} {rn : BRun K} :
    ∀ (ws : List (LW K)) (r : BR K₀ K), EvP (stOf r) →
      EvP (stOf (ws.foldl (pushF cf sub sub0 p rn) r))
  | [], _, h => h
  | u :: ws, r, h => by
    rw [List.foldl_cons]
    refine pushF_ev ws _ ?_
    cases r with
    | go bb =>
      unfold pushF
      dsimp only
      split_ifs
      · exact h
      · split
        · exact h
        · split
          · exact h
          · exact h
    | _ => exact h

theorem pushF_ev' {p : ℕ} {rn : BRun K} {ws : List (LW K)} {r r' : BR K₀ K}
    (h : ws.foldl (pushF cf sub sub0 p rn) r = r') (hr : EvP (stOf r)) : EvP (stOf r') :=
  h ▸ pushF_ev ws r hr

theorem apply_ev_same' {b : BSt K₀ K} {p : ℕ} {a : AnnC K} {L : List (LedgerE K)}
    {a0 : Option (AnnC K₀ × List (LedgerE K₀))} {gen : Option Bool}
    {epos : List ℕ} {base : List (Piece K × Bool)} {b' : BSt K₀ K}
    (h : b.apply cf sub sub0 p a L a0 gen b.ev epos base = .go b') (hb : EvP b) (hL : b.L <+: L) :
    EvP b' := by
  have := apply_ev_same (cf := cf) (sub := sub) (sub0 := sub0) (p := p) (a := a) (a0 := a0)
    (gen := gen) (epos := epos) (base := base) hb hL
  rw [h] at this; exact this

/-- **One step keeps `EvP`.** -/
theorem bstep_ev {rn : BRun K} {b : BSt K₀ K} {p : ℕ} (hb : EvP b) :
    EvP (stOf (bstep cf rn sub sub0 b p)) := by
  unfold bstep
  dsimp only
  repeat' split
  all_goals first
    | exact hb
    | exact apply_ev_same hb (List.prefix_refl _)
    | exact apply_ev_same hb (List.prefix_append _ _)
    | exact logRw_ev hb
    | exact apply_ev_same' ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _› hb
        (List.prefix_refl _)
    | skip
  all_goals first
    | exact pushF_ev _ _ hb
    | (have hf : List.foldl (pushF cf _ _ p rn) _ _ = _ := ‹List.foldl _ _ _ = BR.go _›
       exact logRw_ev (pushF_ev' hf hb))
    | (have h1 := apply_ev_same' ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _› hb
         (List.prefix_refl _)
       exact h1)

/-- **A pass keeps `EvP`.** -/
theorem pass_ev {rn : BRun K} : ∀ (ps : List ℕ) (b : BSt K₀ K), EvP b →
    EvP (stOf (bpass.go cf rn sub sub0 ps b))
  | [], b, h => h
  | p :: ps, b, h => by
    simp only [bpass.go]
    have h1 := bstep_ev (cf := cf) (sub := sub) (sub0 := sub0) (rn := rn) (p := p) h
    cases hs : bstep cf rn sub sub0 b p with
    | go b' => rw [hs] at h1; exact pass_ev ps b' h1
    | _ => rw [hs] at h1; exact h1

/-- Pass 1's final state: an empty ledger means no recorded log constant. -/
theorem bpass_ev {rn : BRun K} {b1 : BSt K₀ K}
    (h : bpass cf rn sub sub0 [] [] (some []) = .go b1) : EvP b1 := by
  have := pass_ev (cf := cf) (sub := sub) (sub0 := sub0) (rn := rn) (List.range sub.length)
    ⟨StC.init, [], [], [], [], [], [], (some ([] : List (LedgerE K₀))).map
      fun L0 => (StC.init, [], L0), []⟩ (fun _ => rfl)
  unfold bpass at h
  rw [h] at this
  exact this

end Risch.TB.NL
