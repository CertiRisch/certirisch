import Risch.TB.Exact

/-!
# ADR 0063 step 2: `noLedgerB`'s spec (S2-S5b's core)

`noLedgerB` follows pass 1's restart chain from `{}`; `Reached` is the set of choices that chain
reaches (with any restart flags). `loopStep`'s restart choices do not depend on the flag
(`loopStep_inr_tw`), so `noLedgerGo` does not either (`noLedgerGo_tw`), and every reached choice's
pass ends with an empty ledger and no witness generator (`noLedgerB_reached`).
-/

namespace Risch.TB.NL

set_option linter.unusedSectionVars false

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K]
  [DecidableEq K] [CharZero K] [ConstSpan K] {cf : BCfg K₀ K} {sub : List (ExprK K)}
  {sub0 : List (ExprK K₀)}

/-- A restart's choices and state do not depend on the restart flag. -/
theorem loopStep_inr_tw {rn rn' : BRun K} {tw tw' : Bool} {b : BSt K₀ K} (tw0 : Bool)
    (h : loopStep cf sub sub0 rn tw = .inr (rn', tw', b)) :
    ∃ tw0', loopStep cf sub sub0 rn tw0 = .inr (rn', tw0', b) := by
  unfold loopStep at h ⊢
  cases hb : bpass cf rn sub sub0 [] [] (some []) <;> simp only [hb] at h ⊢
  all_goals first
    | cases h
    | (split_ifs at h ⊢ <;> simp only [Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h ⊢
       <;> obtain ⟨rfl, -, rfl⟩ := h <;> exact ⟨_, rfl, rfl, rfl⟩)

/-- A pass that finishes or refuses does so whatever the restart flag. -/
theorem loopStep_inl_tw {rn : BRun K} {tw : Bool} {x : BR K₀ K × BRun K × Bool} (tw0 : Bool)
    (h : loopStep cf sub sub0 rn tw = .inl x) : ∃ y, loopStep cf sub sub0 rn tw0 = .inl y := by
  cases h0 : loopStep cf sub sub0 rn tw0 with
  | inl y => exact ⟨y, rfl⟩
  | inr z =>
    obtain ⟨rn', tw', b⟩ := z
    obtain ⟨_, h1⟩ := loopStep_inr_tw tw h0
    rw [h1] at h; cases h

/-- `noLedgerGo` does not depend on the restart flag. -/
theorem noLedgerGo_tw : ∀ (f : ℕ) (rn : BRun K) (tw tw0 : Bool),
    noLedgerGo cf sub sub0 f rn tw = noLedgerGo cf sub sub0 f rn tw0
  | 0, _, _, _ => rfl
  | f + 1, rn, tw, tw0 => by
    unfold noLedgerGo
    congr 1
    cases h : loopStep cf sub sub0 rn tw with
    | inl x =>
      obtain ⟨y, hy⟩ := loopStep_inl_tw tw0 h
      rw [hy]
    | inr z =>
      obtain ⟨rn', tw', b⟩ := z
      obtain ⟨tw0', h0⟩ := loopStep_inr_tw tw0 h
      rw [h0]
      exact noLedgerGo_tw f rn' tw' tw0'

/-- The state a pass ends in. -/
def stOf (r : BR K₀ K) : BSt K₀ K :=
  match r with
  | .go b | .fail _ b | .rescale _ _ b | .rescaleE _ _ b | .rescaleS _ b => b

/-- **Along the chain.** If `noLedgerGo` accepts from `{}`, it accepts from every reached choice,
with some fuel left. -/
theorem noLedgerGo_reached {f : ℕ} (hf : noLedgerGo cf sub sub0 f {} false = true) {rn : BRun K}
    (hr : Reached cf sub sub0 rn) : ∃ g, noLedgerGo cf sub sub0 (g + 1) rn false = true := by
  induction hr with
  | init =>
    cases f with
    | zero => simp [noLedgerGo] at hf
    | succ g => exact ⟨g, hf⟩
  | @step rn rn' tw tw' b _ hs ih =>
    obtain ⟨g, hg⟩ := ih
    obtain ⟨tw0', h0⟩ := loopStep_inr_tw false hs
    unfold noLedgerGo at hg
    rw [h0, Bool.and_eq_true] at hg
    cases g with
    | zero => simp [noLedgerGo] at hg
    | succ g' =>
      refine ⟨g', ?_⟩
      have h2 := hg.2
      dsimp only at h2
      rwa [noLedgerGo_tw (g' + 1) rn' tw0' false] at h2

/-- Whether a state has a witness generator among its annotations. -/
def hasW (b : BSt K₀ K) : Bool := b.anns.any fun pa => match pa.2 with | .genW .. => true | _ => false

/-- **S2-S5b's core.** If `noLedgerB` accepts, every reached choice's pass ends with an empty
ledger and no witness generator. -/
theorem noLedgerB_reached {e₀ : ExprK K₀} (h : noLedgerB cf e₀ = true) {rn : BRun K}
    (hr : Reached cf (e₀.mapC cf.ι).subterms e₀.subterms rn) :
    (stOf (bpass cf rn (e₀.mapC cf.ι).subterms e₀.subterms [] [] (some []))).L = [] ∧
      hasW (stOf (bpass cf rn (e₀.mapC cf.ι).subterms e₀.subterms [] [] (some []))) = false := by
  obtain ⟨g, hg⟩ := noLedgerGo_reached h hr
  unfold noLedgerGo at hg
  rw [Bool.and_eq_true] at hg
  have h1 := hg.1
  cases hb : bpass cf rn (e₀.mapC cf.ι).subterms e₀.subterms [] [] (some []) <;>
    simp only [hb, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.isEmpty_iff] at h1 <;>
    exact ⟨h1.1, h1.2⟩

end Risch.TB.NL
