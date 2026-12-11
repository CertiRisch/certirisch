import Risch.TB.NL.Idx

/-!
# ADR 0063 step 4.3: pass 1's log entries are exact

Every entry a pass adds is `.expK L.length a` or `.logK L.length 1 κ0 false`: the absolute flag is
set only when the certificate is made (`setFlags`). So every state a pass ends in has exact log
entries only (`bpass_ab`), and `LedgerConsistent` reads `E(a) = b` on each of them.
-/

namespace Risch.TB.NL

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I

set_option linter.unusedSectionVars false

/-- The entry is not an absolute log entry. -/
def _root_.Risch.TB.LedgerE.abF {K : Type} : LedgerE K → Prop
  | .logK _ _ _ ab => ab = false
  | .expK _ _ => True

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K]
  [DecidableEq K] [CharZero K] [ConstSpan K] {cf : BCfg K₀ K} {sub : List (ExprK K)}
  {sub0 : List (ExprK K₀)}

/-- Every log entry is exact (`ab = false`). -/
def AbP (b : BSt K₀ K) : Prop := ∀ ent ∈ b.L, ent.abF

theorem ab_snoc {L : List (LedgerE K)} (h : ∀ ent ∈ L, ent.abF) {e : LedgerE K}
    (he : e.abF) : ∀ ent ∈ L ++ [e], ent.abF := by
  intro ent hent
  rcases List.mem_append.mp hent with h1 | h1
  · exact h ent h1
  · simp only [List.mem_singleton] at h1; subst h1; exact he

theorem logConstAnn_ab {b : BSt K₀ K} {N : ℕ} {k : List ℤ} {κ : K} {a : AnnC K}
    {L' : List (LedgerE K)} {isNew : Bool} (hb : AbP b)
    (h : logConstAnn cf b N k κ = .ok (a, L', isNew)) : ∀ ent ∈ L', ent.abF := by
  unfold logConstAnn at h
  dsimp only at h
  repeat' (split at h)
  all_goals first
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact hb)
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
       exact ab_snoc hb (by simp [LedgerE.abF]))
    | cases h

theorem apply_ab {b : BSt K₀ K} {p : ℕ} {a : AnnC K} {L : List (LedgerE K)}
    {a0 : Option (AnnC K₀ × List (LedgerE K₀))} {gen : Option Bool} {ev : List (ℕ × List ℚ × ℕ × ℕ)}
    {epos : List ℕ} {base : List (Piece K × Bool)} (hb : AbP b) (hL : ∀ ent ∈ L, ent.abF) :
    AbP (stOf (b.apply cf sub sub0 p a L a0 gen ev epos base)) := by
  unfold BSt.apply
  split
  · exact hL
  · exact hb

theorem apply_ab' {b : BSt K₀ K} {p : ℕ} {a : AnnC K} {L : List (LedgerE K)}
    {a0 : Option (AnnC K₀ × List (LedgerE K₀))} {gen : Option Bool} {ev : List (ℕ × List ℚ × ℕ × ℕ)}
    {epos : List ℕ} {base : List (Piece K × Bool)} {b' : BSt K₀ K}
    (h : b.apply cf sub sub0 p a L a0 gen ev epos base = .go b') (hb : AbP b)
    (hL : ∀ ent ∈ L, ent.abF) : AbP b' := by
  have := apply_ab (cf := cf) (sub := sub) (sub0 := sub0) (p := p) (a := a) (a0 := a0)
    (gen := gen) (ev := ev) (epos := epos) (base := base) hb hL
  rw [h] at this; exact this

theorem logRw_ab {b : BSt K₀ K} {p : ℕ} {c : ExprK K} (hb : AbP b) :
    AbP (stOf (bstep.logRw cf sub sub0 b p c)) := by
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
  exact apply_ab hb (logConstAnn_ab hb hlc)

theorem pushF_ab {p : ℕ} {rn : BRun K} :
    ∀ (ws : List (LW K)) (r : BR K₀ K), AbP (stOf r) →
      AbP (stOf (ws.foldl (pushF cf sub sub0 p rn) r))
  | [], _, h => h
  | u :: ws, r, h => by
    rw [List.foldl_cons]
    refine pushF_ab ws _ ?_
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

theorem pushF_ab' {p : ℕ} {rn : BRun K} {ws : List (LW K)} {r r' : BR K₀ K}
    (h : ws.foldl (pushF cf sub sub0 p rn) r = r') (hr : AbP (stOf r)) : AbP (stOf r') :=
  h ▸ pushF_ab ws r hr

/-- **One step keeps `IdxP`.** -/
theorem bstep_ab {rn : BRun K} {b : BSt K₀ K} {p : ℕ} (hb : AbP b) :
    AbP (stOf (bstep cf rn sub sub0 b p)) := by
  unfold bstep
  dsimp only
  repeat' split
  all_goals first
    | exact hb
    | exact apply_ab hb hb
    | exact apply_ab hb (ab_snoc hb (by simp [LedgerE.abF]))
    | exact logRw_ab hb
    | exact apply_ab' ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _› hb hb
    | skip
  all_goals first
    | exact pushF_ab _ _ hb
    | (have hf : List.foldl (pushF cf _ _ p rn) _ _ = _ := ‹List.foldl _ _ _ = BR.go _›
       exact logRw_ab (pushF_ab' hf hb))
    | (have h1 := apply_ab' ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _› hb hb
       exact h1)

/-- **A pass keeps `IdxP`.** -/
theorem pass_ab {rn : BRun K} : ∀ (ps : List ℕ) (b : BSt K₀ K), AbP b →
    AbP (stOf (bpass.go cf rn sub sub0 ps b))
  | [], b, h => h
  | p :: ps, b, h => by
    simp only [bpass.go]
    have h1 := bstep_ab (cf := cf) (sub := sub) (sub0 := sub0) (rn := rn) (p := p) h
    cases hs : bstep cf rn sub sub0 b p with
    | go b' => rw [hs] at h1; exact pass_ab ps b' h1
    | _ => rw [hs] at h1; exact h1

/-- Pass 1's states, whatever the outcome: every log entry is exact. -/
theorem bpass_ab (rn : BRun K) :
    AbP (BR.st (bpass cf rn sub sub0 [] [] (some []))) := by
  have := pass_ab (cf := cf) (sub := sub) (sub0 := sub0) (rn := rn) (List.range sub.length)
    ⟨StC.init, [], [], [], [], [], [], (some ([] : List (LedgerE K₀))).map
      fun L0 => (StC.init, [], L0), []⟩ (fun _ h => by cases h)
  unfold bpass
  rw [← stOf_eq]
  exact this

end Risch.TB.NL
