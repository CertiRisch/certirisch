import Risch.TB.NL.NoWit
import Risch.TB.NL.Ev

/-!
# ADR 0063 step 4.2: pass 1's ledger entries index symbols below `J`

Every entry a pass adds is `.expK L.length a` or `.logK L.length 1 κ0 false`, added only when
`L.length < J`. So every state a pass ends in (finished, refused or re-basing) has entries with
indices below `J` (`pass_idx`), and `usedSyms` lies below `J` (`usedSyms_lt`).
-/

namespace Risch.TB.NL

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I

set_option linter.unusedSectionVars false

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K]
  [DecidableEq K] [CharZero K] [ConstSpan K] {cf : BCfg K₀ K} {sub : List (ExprK K)}
  {sub0 : List (ExprK K₀)}

/-- Every ledger entry indexes a symbol below `J`. -/
def IdxP (J : ℕ) (b : BSt K₀ K) : Prop := ∀ ent ∈ b.L, ent.idx < J

theorem idx_snoc {J : ℕ} {L : List (LedgerE K)} (h : ∀ ent ∈ L, ent.idx < J) {e : LedgerE K}
    (he : e.idx < J) : ∀ ent ∈ L ++ [e], ent.idx < J := by
  intro ent hent
  rcases List.mem_append.mp hent with h1 | h1
  · exact h ent h1
  · simp only [List.mem_singleton] at h1; subst h1; exact he

theorem logConstAnn_idx {b : BSt K₀ K} {N : ℕ} {k : List ℤ} {κ : K} {a : AnnC K}
    {L' : List (LedgerE K)} {isNew : Bool} (hb : IdxP cf.J b)
    (h : logConstAnn cf b N k κ = .ok (a, L', isNew)) : ∀ ent ∈ L', ent.idx < cf.J := by
  unfold logConstAnn at h
  dsimp only at h
  repeat' (split at h)
  all_goals first
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact hb)
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
       exact idx_snoc hb (by simpa [LedgerE.idx] using ‹_ < cf.J›))
    | cases h

theorem apply_idx {b : BSt K₀ K} {p : ℕ} {a : AnnC K} {L : List (LedgerE K)}
    {a0 : Option (AnnC K₀ × List (LedgerE K₀))} {gen : Option Bool} {ev : List (ℕ × List ℚ × ℕ × ℕ)}
    {epos : List ℕ} {base : List (Piece K × Bool)} (hb : IdxP cf.J b) (hL : ∀ ent ∈ L, ent.idx < cf.J) :
    IdxP cf.J (stOf (b.apply cf sub sub0 p a L a0 gen ev epos base)) := by
  unfold BSt.apply
  split
  · exact hL
  · exact hb

theorem apply_idx' {b : BSt K₀ K} {p : ℕ} {a : AnnC K} {L : List (LedgerE K)}
    {a0 : Option (AnnC K₀ × List (LedgerE K₀))} {gen : Option Bool} {ev : List (ℕ × List ℚ × ℕ × ℕ)}
    {epos : List ℕ} {base : List (Piece K × Bool)} {b' : BSt K₀ K}
    (h : b.apply cf sub sub0 p a L a0 gen ev epos base = .go b') (hb : IdxP cf.J b)
    (hL : ∀ ent ∈ L, ent.idx < cf.J) : IdxP cf.J b' := by
  have := apply_idx (cf := cf) (sub := sub) (sub0 := sub0) (p := p) (a := a) (a0 := a0)
    (gen := gen) (ev := ev) (epos := epos) (base := base) hb hL
  rw [h] at this; exact this

theorem logRw_idx {b : BSt K₀ K} {p : ℕ} {c : ExprK K} (hb : IdxP cf.J b) :
    IdxP cf.J (stOf (bstep.logRw cf sub sub0 b p c)) := by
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
  exact apply_idx hb (logConstAnn_idx hb hlc)

theorem pushF_idx {p : ℕ} {rn : BRun K} :
    ∀ (ws : List (LW K)) (r : BR K₀ K), IdxP cf.J (stOf r) →
      IdxP cf.J (stOf (ws.foldl (pushF cf sub sub0 p rn) r))
  | [], _, h => h
  | u :: ws, r, h => by
    rw [List.foldl_cons]
    refine pushF_idx ws _ ?_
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

theorem pushF_idx' {p : ℕ} {rn : BRun K} {ws : List (LW K)} {r r' : BR K₀ K}
    (h : ws.foldl (pushF cf sub sub0 p rn) r = r') (hr : IdxP cf.J (stOf r)) : IdxP cf.J (stOf r') :=
  h ▸ pushF_idx ws r hr

/-- **One step keeps `IdxP`.** -/
theorem bstep_idx {rn : BRun K} {b : BSt K₀ K} {p : ℕ} (hb : IdxP cf.J b) :
    IdxP cf.J (stOf (bstep cf rn sub sub0 b p)) := by
  unfold bstep
  dsimp only
  repeat' split
  all_goals first
    | exact hb
    | exact apply_idx hb hb
    | exact apply_idx hb (idx_snoc hb (by simpa [LedgerE.idx] using ‹_ < cf.J›))
    | exact logRw_idx hb
    | exact apply_idx' ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _› hb hb
    | skip
  all_goals first
    | exact pushF_idx _ _ hb
    | (have hf : List.foldl (pushF cf _ _ p rn) _ _ = _ := ‹List.foldl _ _ _ = BR.go _›
       exact logRw_idx (pushF_idx' hf hb))
    | (have h1 := apply_idx' ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _› hb hb
       exact h1)

/-- **A pass keeps `IdxP`.** -/
theorem pass_idx {rn : BRun K} : ∀ (ps : List ℕ) (b : BSt K₀ K), IdxP cf.J b →
    IdxP cf.J (stOf (bpass.go cf rn sub sub0 ps b))
  | [], b, h => h
  | p :: ps, b, h => by
    simp only [bpass.go]
    have h1 := bstep_idx (cf := cf) (sub := sub) (sub0 := sub0) (rn := rn) (p := p) h
    cases hs : bstep cf rn sub sub0 b p with
    | go b' => rw [hs] at h1; exact pass_idx ps b' h1
    | _ => rw [hs] at h1; exact h1

/-- Pass 1's states, whatever the outcome: every entry indexes a symbol below `J`. -/
theorem bpass_idx (rn : BRun K) :
    IdxP cf.J (BR.st (bpass cf rn sub sub0 [] [] (some []))) := by
  have := pass_idx (cf := cf) (sub := sub) (sub0 := sub0) (rn := rn) (List.range sub.length)
    ⟨StC.init, [], [], [], [], [], [], (some ([] : List (LedgerE K₀))).map
      fun L0 => (StC.init, [], L0), []⟩ (fun _ h => by cases h)
  unfold bpass
  rw [← stOf_eq]
  exact this

/-- **The used symbols lie below `J`.** -/
theorem usedSyms_lt {e₀ : ExprK K₀} {i : ℕ} (hi : i ∈ usedSyms cf e₀) : i < cf.J := by
  obtain ⟨rn, -, ent, hent, rfl⟩ := hi
  exact bpass_idx rn ent hent

end Risch.TB.NL
