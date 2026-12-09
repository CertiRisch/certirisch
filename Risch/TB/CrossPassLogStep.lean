import Risch.TB.CrossPassBase

/-!
# Known debt 27 (ADR 0051, the restart alternative): the cross-pass step at log positions

Without witness generators, a split's witness pushes all skip (`fold_pushF_noW`), on the original
state and on the re-based one (`pushF_mapRebase_skip`).
-/

namespace Risch.TB

set_option linter.unusedSectionVars false

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I CompPoly

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- Whether a state's annotations have a witness generator (as the builder tests it). -/
abbrev anyW (b : BSt K₀ K) : Bool := b.anns.any fun pa => match pa.2 with | .genW .. => true | _ => false

theorem pushF_cases {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {p : ℕ}
    {rn : BRun K} (b0 : BSt K₀ K) (u : LW K) :
    pushF cf sub sub0 p rn (.go b0) u = .go b0 ∨
      (∃ bb, pushF cf sub sub0 p rn (.go b0) u = .go bb ∧ anyW bb = true) ∨
      ∃ w bb, pushF cf sub sub0 p rn (.go b0) u = .fail w bb := by
  unfold pushF
  dsimp only
  split_ifs with h0
  · exact .inl rfl
  split
  · exact .inl rfl
  split
  · right; left
    refine ⟨_, rfl, ?_⟩
    simp [anyW, List.any_append]
  · right; right; exact ⟨_, _, rfl⟩

theorem fold_fail {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {p : ℕ}
    {rn : BRun K} : ∀ (ws : List (LW K)) (w : RefuseC) (bb : BSt K₀ K),
    ws.foldl (pushF cf sub sub0 p rn) (.fail w bb) = .fail w bb
  | [], _, _ => rfl
  | u :: ws, w, bb => by rw [List.foldl_cons]; exact fold_fail ws w bb

theorem anyW_fold {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {p : ℕ}
    {rn : BRun K} : ∀ (ws : List (LW K)) (b0 bb : BSt K₀ K),
    ws.foldl (pushF cf sub sub0 p rn) (.go b0) = .go bb → anyW b0 = true → anyW bb = true
  | [], b0, bb, h, hw => by cases h; exact hw
  | u :: ws, b0, bb, h, hw => by
    rw [List.foldl_cons] at h
    rcases pushF_cases (cf := cf) (sub := sub) (sub0 := sub0) (p := p) (rn := rn) b0 u with
      he | ⟨b1, he, hw1⟩ | ⟨w, b1, he⟩
    · rw [he] at h; exact anyW_fold ws b0 bb h hw
    · rw [he] at h; exact anyW_fold ws b1 bb h hw1
    · rw [he, fold_fail] at h; cases h

/-- **Without witness generators, every push skips.** -/
theorem fold_pushF_noW {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {p : ℕ}
    {rn : BRun K} : ∀ (ws : List (LW K)) (b0 bb : BSt K₀ K),
    ws.foldl (pushF cf sub sub0 p rn) (.go b0) = .go bb → anyW bb = false →
      bb = b0 ∧ ∀ u ∈ ws, pushF cf sub sub0 p rn (.go b0) u = .go b0
  | [], b0, bb, h, _ => by cases h; exact ⟨rfl, fun u hu => by cases hu⟩
  | u :: ws, b0, bb, h, hw => by
    rw [List.foldl_cons] at h
    rcases pushF_cases (cf := cf) (sub := sub) (sub0 := sub0) (p := p) (rn := rn) b0 u with
      he | ⟨b1, he, hw1⟩ | ⟨w, b1, he⟩
    · rw [he] at h
      obtain ⟨h1, h2⟩ := fold_pushF_noW ws b0 bb h hw
      refine ⟨h1, fun u' hu' => ?_⟩
      rcases List.mem_cons.mp hu' with rfl | hu'
      · exact he
      · exact h2 u' hu'
    · rw [he] at h
      have := anyW_fold ws b1 bb h hw1
      rw [hw] at this; cases this
    · rw [he, fold_fail] at h; cases h

theorem fold_pushF_skip {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {p : ℕ}
    {rn : BRun K} (b0 : BSt K₀ K) : ∀ (ws : List (LW K)),
    (∀ u ∈ ws, pushF cf sub sub0 p rn (.go b0) u = .go b0) →
      ws.foldl (pushF cf sub sub0 p rn) (.go b0) = .go b0
  | [], _ => rfl
  | u :: ws, h => by
    rw [List.foldl_cons, h u List.mem_cons_self]
    exact fold_pushF_skip b0 ws fun u' hu' => h u' (List.mem_cons_of_mem _ hu')

/-- **A skipped push stays skipped after the re-basing.** -/
theorem pushF_mapRebase_skip {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)}
    {p : ℕ} {rn rn' : BRun K} (hl : RebaseLawful cf) {fd : List (ℕ × ℕ)} (b0 : BSt K₀ K)
    (hreg : IsRegularTowerK b0.s.T) (u : LW K)
    (h : pushF cf sub sub0 p rn (.go b0) u = .go b0) :
    pushF cf sub sub0 p rn' (.go (b0.mapRebase cf fd)) (u.mapK (rebaseMap cf fd)) =
      .go (b0.mapRebase cf fd) := by
  have hψ := rebaseRH_coe cf hl fd
  have hf : ∃ φ : K →+* K, ⇑φ = rebaseMap cf fd := ⟨_, hψ⟩
  have he : LW.eval (b0.mapRebase cf fd).s.n (u.mapK (rebaseMap cf fd)) =
      LvlK.mapF (rebaseMap cf fd) b0.s.n (LW.eval b0.s.n u) := by
    rw [← hψ]; exact LW.eval_mapK _ b0.s.n u
  unfold pushF at h ⊢
  dsimp only at h ⊢
  by_cases hc' : LW.eval (b0.mapRebase cf fd).s.n (u.mapK (rebaseMap cf fd)) = 0
  · rw [if_pos hc']
  rw [if_neg hc']
  have h0 : ¬ LW.eval b0.s.n u = 0 := by
    intro h0; apply hc'
    rw [he, h0, ← hψ, ← LvlK.mapRH_coe, map_zero]; rfl
  rw [if_neg h0] at h
  have hsp := rec_spanQS_wlog (rebaseMap cf fd) hf b0.s.T hreg (LW.eval b0.s.n u)
  split
  · rfl
  rename_i hs'
  exfalso
  have hs : spanQS b0.s.T.w (b0.s.T.D (LW.eval b0.s.n u) / LW.eval b0.s.n u) = none := by
    rw [← hsp]; rw [← he]; exact hs'
  rw [hs] at h
  dsimp only at h
  cases hv : visitC cf.σ b0.L sub b0.s p (AnnC.genW u (lookD rn.shift p 0)) with
  | error m => rw [hv] at h; cases h
  | ok s' =>
    rw [hv] at h
    injection h with h'
    have := congrArg (fun x : BSt K₀ K => x.anns.length) h'
    simp at this

end Risch.TB
