import Risch.TB.NL.Complete

/-!
# ADR 0063 step 4.2: `noWitB` against `NoWitRun` (S4-S7 and its converse), and conservativity (S4-S1a, S4-S1b)

`noWitGo` is `noLedgerGo` without the empty-ledger test, so its spec follows `noLedgerB`'s
(`NL/Spec.lean`, `NL/Complete.lean`) line by line. An empty-ledger witness-free run is witness-free
(S4-S1a) and uses no symbol, so its (empty) family of ledger constants is independent and every
reached ledger is consistent under any reading (S4-S1b).
-/

namespace Risch.TB.NL

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I

set_option linter.unusedSectionVars false

section Generic

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K]
  [DecidableEq K] [CharZero K] [ConstSpan K] {cf : BCfg K₀ K} {sub : List (ExprK K)}
  {sub0 : List (ExprK K₀)}

/-- `noWitGo` does not depend on the restart flag. -/
theorem noWitGo_tw : ∀ (f : ℕ) (rn : BRun K) (tw tw0 : Bool),
    noWitGo cf sub sub0 f rn tw = noWitGo cf sub sub0 f rn tw0
  | 0, _, _, _ => rfl
  | f + 1, rn, tw, tw0 => by
    unfold noWitGo
    congr 1
    cases h : loopStep cf sub sub0 rn tw with
    | inl x =>
      obtain ⟨y, hy⟩ := loopStep_inl_tw tw0 h
      rw [hy]
    | inr z =>
      obtain ⟨rn', tw', b⟩ := z
      obtain ⟨tw0', h0⟩ := loopStep_inr_tw tw0 h
      rw [h0]
      exact noWitGo_tw f rn' tw' tw0'

/-- **Along the chain.** If `noWitGo` accepts from `{}`, it accepts from every reached choice, with
some fuel left. -/
theorem noWitGo_reached {f : ℕ} (hf : noWitGo cf sub sub0 f {} false = true) {rn : BRun K}
    (hr : Reached cf sub sub0 rn) : ∃ g, noWitGo cf sub sub0 (g + 1) rn false = true := by
  induction hr with
  | init =>
    cases f with
    | zero => simp [noWitGo] at hf
    | succ g => exact ⟨g, hf⟩
  | @step rn rn' tw tw' b _ hs ih =>
    obtain ⟨g, hg⟩ := ih
    obtain ⟨tw0', h0⟩ := loopStep_inr_tw false hs
    unfold noWitGo at hg
    rw [h0, Bool.and_eq_true] at hg
    cases g with
    | zero => simp [noWitGo] at hg
    | succ g' =>
      refine ⟨g', ?_⟩
      have h2 := hg.2
      dsimp only at h2
      rwa [noWitGo_tw (g' + 1) rn' tw0' false] at h2

/-- **S4-S7's core.** If `noWitB` accepts, every reached choice's pass ends with no witness
generator. -/
theorem noWitB_reached {e₀ : ExprK K₀} (h : noWitB cf e₀ = true) {rn : BRun K}
    (hr : Reached cf (e₀.mapC cf.ι).subterms e₀.subterms rn) :
    hasW (stOf (bpass cf rn (e₀.mapC cf.ι).subterms e₀.subterms [] [] (some []))) = false := by
  obtain ⟨g, hg⟩ := noWitGo_reached h hr
  unfold noWitGo at hg
  rw [Bool.and_eq_true] at hg
  have h1 := hg.1
  cases hb : bpass cf rn (e₀.mapC cf.ι).subterms e₀.subterms [] [] (some []) <;>
    simp only [hb, Bool.not_eq_eq_eq_not, Bool.not_true] at h1 <;> exact h1

/-- `NoWitRun` in the walk's terms. -/
theorem NoWitRun.reached {e₀ : ExprK K₀} (h : NoWitRun cf e₀) {rn : BRun K}
    (hr : Reached cf (e₀.mapC cf.ι).subterms e₀.subterms rn) :
    hasW (stOf (bpass cf rn (e₀.mapC cf.ι).subterms e₀.subterms [] [] (some []))) = false := by
  rw [stOf_eq]
  exact (all_noW_iff _).mp (h rn hr)

/-- **The converse**, given a passes bound below the fuel. -/
theorem noWitGo_of (B : ℕ) (hM : ∀ rn, Reached cf sub sub0 rn → rn.passes ≤ B)
    (hc : ∀ rn, Reached cf sub sub0 rn → hasW (stOf (bpass cf rn sub sub0 [] [] (some []))) = false) :
    ∀ (f : ℕ) (rn : BRun K) (tw : Bool), Reached cf sub sub0 rn → B < f + rn.passes →
      noWitGo cf sub sub0 f rn tw = true
  | 0, rn, tw, hr, hlt => by have := hM rn hr; omega
  | f + 1, rn, tw, hr, hlt => by
    unfold noWitGo
    have h2 := hc rn hr
    rw [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · have : (!hasW (stOf (bpass cf rn sub sub0 [] [] (some [])))) = true := by rw [h2]; rfl
      exact this
    · cases hs : loopStep cf sub sub0 rn tw with
      | inl x => rfl
      | inr x =>
        obtain ⟨rn', tw', b2⟩ := x
        obtain ⟨-, -, -, -, -, hp⟩ := loopStep_inr hs
        exact noWitGo_of B hM hc f rn' tw' (.step hr hs) (by omega)

end Generic

/-- **S4-S7. `noWitB`'s spec.** -/
theorem _root_.Risch.TB.noWitB_spec {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
    [ConstSpan K₀] [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
    (cf : BCfg K₀ K) (e₀ : ExprK K₀) (h : noWitB cf e₀ = true) : NoWitRun cf e₀ := by
  intro rn hr
  have := noWitB_reached h hr
  rw [stOf_eq] at this
  exact (all_noW_iff _).mpr this

/-- **The converse over `FQ k`**: a witness-free run passes the check (its restart chain ends within
the fuel, TB-S12's bound). -/
theorem noWitB_of_run (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))
    (h : NoWitRun (cfFQ rep k (nEL e₀)) e₀) : noWitB (cfFQ rep k (nEL e₀)) e₀ = true :=
  noWitGo_of _ (reached_passes_le rep k e₀) (fun _ hr => NoWitRun.reached h hr) _ {} false .init
    (by have := passes_bound_lt e₀; simp at this ⊢; omega)

/-- **S4-S1a. Conservativity: an empty-ledger witness-free run is witness-free.** -/
theorem _root_.Risch.TB.noWitRun_of_noLedgerRun {K₀ K : Type} [Field K₀] [DecidableEq K₀]
    [CharZero K₀] [ConstSpan K₀] [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
    (cf : BCfg K₀ K) (e₀ : ExprK K₀) (h : NoLedgerRun cf e₀) : NoWitRun cf e₀ :=
  fun rn hr => (h rn hr).2

/-- On an empty-ledger run no symbol is used. -/
theorem usedSyms_eq_empty {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
    [Field K] [DecidableEq K] [CharZero K] [ConstSpan K] {cf : BCfg K₀ K} {e₀ : ExprK K₀}
    (h : NoLedgerRun cf e₀) : usedSyms cf e₀ = ∅ := by
  ext i
  simp only [usedSyms, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨rn, hr, ent, hent, -⟩
  rw [(h rn hr).1] at hent
  cases hent

/-- **S4-S1b. Conservativity: an empty ledger has independent constants**, at every `κ`, `r` (no
symbol is used: the empty family is independent, and every reached ledger is `[]`). This is step 4's
non-vacuity, with step 3's `log(log x)` (S3-N1; the lead's decision 4). -/
theorem _root_.Risch.TB.ledgerIndep_of_noLedgerRun {K₀ K : Type} [Field K₀] [DecidableEq K₀]
    [CharZero K₀] [ConstSpan K₀] [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
    (cf : BCfg K₀ K) (e₀ : ExprK K₀) (h : NoLedgerRun cf e₀) (κ : K₀ →+* ℂ) (r : ℝ) :
    LedgerIndep cf e₀ κ r := by
  have hU := usedSyms_eq_empty h
  refine ⟨fun _ => 0, ?_, fun κ' _ _ rn hr => ?_⟩
  · have : IsEmpty (usedSyms cf e₀) := by rw [hU]; exact Set.isEmpty_coe_sort.mpr rfl
    exact algebraicIndependent_empty_type
  · rw [(h rn hr).1]
    intro ent hent
    cases hent

end Risch.TB.NL
