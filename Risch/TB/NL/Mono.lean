import Risch.TB.NL.RXStep

/-!
# ADR 0063 step 2: a pass only extends the ledger and the annotations

Every builder step's result carries a state whose ledger and annotations extend the input's
(`bstep_mono`). So a pass that ends with an empty ledger and no witness generator has both at
every step.
-/

namespace Risch.TB.NL

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I CompPoly Risch.TB.SF Risch.TB.R3

set_option linter.unusedSectionVars false

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K] [DecidableEq K]
  [CharZero K] [ConstSpan K] {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)}

/-- The extension order on states: ledger and annotations. -/
def Ext (b b' : BSt K₀ K) : Prop := b.L <+: b'.L ∧ b.anns <+: b'.anns

theorem Ext.refl (b : BSt K₀ K) : Ext b b := ⟨List.prefix_refl _, List.prefix_refl _⟩

theorem Ext.trans {b b' b'' : BSt K₀ K} (h : Ext b b') (h' : Ext b' b'') : Ext b b'' :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem apply_mono {b : BSt K₀ K} {p : ℕ} {a : AnnC K} {L : List (LedgerE K)}
    {a0 : Option (AnnC K₀ × List (LedgerE K₀))} {gen : Option Bool} {ev : List (ℕ × List ℚ × ℕ × ℕ)}
    {epos : List ℕ} {base : List (Piece K × Bool)} (hL : b.L <+: L) :
    Ext b (stOf (b.apply cf sub sub0 p a L a0 gen ev epos base)) := by
  unfold BSt.apply
  split
  · exact ⟨hL, List.prefix_append _ _⟩
  · exact Ext.refl b

theorem apply_mono' {b : BSt K₀ K} {p : ℕ} {a : AnnC K} {L : List (LedgerE K)}
    {a0 : Option (AnnC K₀ × List (LedgerE K₀))} {gen : Option Bool} {ev : List (ℕ × List ℚ × ℕ × ℕ)}
    {epos : List ℕ} {base : List (Piece K × Bool)} {r : BR K₀ K}
    (h : b.apply cf sub sub0 p a L a0 gen ev epos base = r) (hL : b.L <+: L) : Ext b (stOf r) :=
  h ▸ apply_mono hL

theorem logConstAnn_L {b : BSt K₀ K} {N : ℕ} {k : List ℤ} {κ : K} {a : AnnC K}
    {L' : List (LedgerE K)} {isNew : Bool} (h : logConstAnn cf b N k κ = .ok (a, L', isNew)) :
    b.L <+: L' := by
  unfold logConstAnn at h
  dsimp only at h
  repeat' (split at h)
  all_goals first
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h;
       first | exact List.prefix_refl _ | exact List.prefix_append _ _)
    | (cases h; done)
    | skip

theorem pushF_mono {p : ℕ} {rn : BRun K} :
    ∀ (ws : List (LW K)) (r : BR K₀ K) (b : BSt K₀ K), Ext b (stOf r) →
      Ext b (stOf (ws.foldl (pushF cf sub sub0 p rn) r))
  | [], _, _, h => h
  | u :: ws, r, b, h => by
    rw [List.foldl_cons]
    refine pushF_mono ws _ b (h.trans ?_)
    cases r with
    | go bb =>
      unfold pushF
      dsimp only
      split_ifs
      · exact Ext.refl _
      · split
        · exact Ext.refl _
        · split
          · exact ⟨List.prefix_refl _, List.prefix_append _ _⟩
          · exact Ext.refl _
    | _ => exact Ext.refl _

theorem pushF_mono' {p : ℕ} {rn : BRun K} {ws : List (LW K)} {r r' : BR K₀ K} {b : BSt K₀ K}
    (h : ws.foldl (pushF cf sub sub0 p rn) r = r') (hb : Ext b (stOf r)) : Ext b (stOf r') :=
  h ▸ pushF_mono ws r b hb

theorem logRw_mono {b : BSt K₀ K} {p : ℕ} {c : ExprK K} :
    Ext b (stOf (bstep.logRw cf sub sub0 b p c)) := by
  unfold bstep.logRw
  dsimp only
  repeat' split
  all_goals first
    | exact Ext.refl b
    | exact apply_mono (logConstAnn_L ‹_›)
    | skip

/-- **A builder step only extends the ledger and the annotations.** -/
theorem bstep_mono {rn : BRun K} {b : BSt K₀ K} {p : ℕ} :
    Ext b (stOf (bstep cf rn sub sub0 b p)) := by
  unfold bstep
  dsimp only
  repeat' split
  all_goals first
    | exact Ext.refl b
    | exact apply_mono (List.prefix_refl _)
    | exact apply_mono (List.prefix_append _ _)
    | exact logRw_mono
    | (have h1 := apply_mono' ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _› (List.prefix_refl _)
       exact h1)
    | skip
  -- the split's pushes, then (if it went through) the rewrite
  all_goals first
    | exact pushF_mono _ _ b (Ext.refl b)
    | exact (pushF_mono' ‹List.foldl _ _ _ = BR.go _› (Ext.refl b)).trans logRw_mono

/-- **A pass from a state extends it.** -/
theorem pass_mono {rn : BRun K} : ∀ (ps : List ℕ) (b : BSt K₀ K),
    Ext b (stOf (bpass.go cf rn sub sub0 ps b))
  | [], b => Ext.refl b
  | p :: ps, b => by
    simp only [bpass.go]
    have h1 : Ext b (stOf (bstep cf rn sub sub0 b p)) := bstep_mono
    cases h : bstep cf rn sub sub0 b p with
    | go b' =>
      rw [h] at h1
      exact h1.trans (pass_mono ps b')
    | _ => rw [h] at h1; exact h1

theorem Ext.L_nil {b b' : BSt K₀ K} (h : Ext b b') (h0 : b'.L = []) : b.L = [] :=
  List.eq_nil_of_prefix_nil (h0 ▸ h.1)

theorem Ext.noW {b b' : BSt K₀ K} (h : Ext b b') (h0 : hasW b' = false) : hasW b = false := by
  cases hb : hasW b with
  | false => rfl
  | true =>
    obtain ⟨x, hx, hxW⟩ := List.any_eq_true.mp hb
    have : hasW b' = true := List.any_eq_true.mpr ⟨x, h.2.subset hx, hxW⟩
    rw [h0] at this; cases this

end Risch.TB.NL
