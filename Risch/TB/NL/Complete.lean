import Risch.TB.NL.RootN
import Risch.TB.Fuel
import Risch.TB.Interface

/-!
# ADR 0063 step 2: `noLedgerB` against `NoLedgerRun` (S2-S5b and its converse)
-/

namespace Risch.TB.NL

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I

set_option linter.unusedSectionVars false

section Generic

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K]
  [DecidableEq K] [CharZero K] [ConstSpan K] {cf : BCfg K₀ K}

theorem stOf_eq (r : BR K₀ K) : stOf r = BR.st r := by cases r <;> rfl

theorem all_noW_iff (b : BSt K₀ K) :
    b.anns.all (fun pa => match pa.2 with | .genW .. => false | _ => true) = true ↔ hasW b = false := by
  unfold hasW
  rw [Bool.eq_false_iff, Ne, List.any_eq_true, List.all_eq_true]
  constructor
  · rintro h ⟨x, hx, hxW⟩
    have := h x hx
    revert this hxW
    cases x.2 <;> simp
  · intro h x hx
    cases hx2 : x.2 <;> first | rfl | exact absurd ⟨x, hx, by rw [hx2]⟩ h

/-- `NoLedgerRun` in the walk's terms. -/
theorem NoLedgerRun.reached {e₀ : ExprK K₀} (h : NoLedgerRun cf e₀) {rn : BRun K}
    (hr : Reached cf (e₀.mapC cf.ι).subterms e₀.subterms rn) :
    (stOf (bpass cf rn (e₀.mapC cf.ι).subterms e₀.subterms [] [] (some []))).L = [] ∧
      hasW (stOf (bpass cf rn (e₀.mapC cf.ι).subterms e₀.subterms [] [] (some []))) = false := by
  obtain ⟨h1, h2⟩ := h rn hr
  rw [stOf_eq]
  exact ⟨h1, (all_noW_iff _).mp h2⟩

/-- **S2-S5b's generic core**: `noLedgerB` implies `NoLedgerRun`. -/
theorem noLedgerB_run {e₀ : ExprK K₀} (h : noLedgerB cf e₀ = true) : NoLedgerRun cf e₀ := by
  intro rn hr
  obtain ⟨h1, h2⟩ := noLedgerB_reached h hr
  rw [← stOf_eq]
  exact ⟨h1, (all_noW_iff _).mpr h2⟩

/-- **The converse**, given a passes bound below the fuel. -/
theorem noLedgerGo_of {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} (B : ℕ)
    (hM : ∀ rn, Reached cf sub sub0 rn → rn.passes ≤ B)
    (hc : ∀ rn, Reached cf sub sub0 rn →
      (stOf (bpass cf rn sub sub0 [] [] (some []))).L = [] ∧
      hasW (stOf (bpass cf rn sub sub0 [] [] (some []))) = false) :
    ∀ (f : ℕ) (rn : BRun K) (tw : Bool), Reached cf sub sub0 rn → B < f + rn.passes →
      noLedgerGo cf sub sub0 f rn tw = true
  | 0, rn, tw, hr, hlt => by have := hM rn hr; omega
  | f + 1, rn, tw, hr, hlt => by
    unfold noLedgerGo
    obtain ⟨h1, h2⟩ := hc rn hr
    rw [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · have : ((stOf (bpass cf rn sub sub0 [] [] (some []))).L.isEmpty &&
          !hasW (stOf (bpass cf rn sub sub0 [] [] (some [])))) = true := by rw [h1, h2]; rfl
      exact this
    · cases hs : loopStep cf sub sub0 rn tw with
      | inl x => rfl
      | inr x =>
        obtain ⟨rn', tw', b2⟩ := x
        obtain ⟨-, -, -, -, -, hp⟩ := loopStep_inr hs
        exact noLedgerGo_of B hM hc f rn' tw' (.step hr hs) (by omega)

end Generic

/-- **S2-S5b. The check is sound**, for every representative. -/
theorem _root_.Risch.TB.noLedgerB_spec (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))
    (h : noLedgerB (cfFQ rep k (nEL e₀)) e₀ = true) : NoLedgerRun (cfFQ rep k (nEL e₀)) e₀ :=
  noLedgerB_run h

/-- **The converse over `FQ k`**: a run that keeps an empty ledger and no witness generator passes
the check (its restart chain ends within the fuel, TB-S12's bound). -/
theorem noLedgerB_of_run (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))
    (h : NoLedgerRun (cfFQ rep k (nEL e₀)) e₀) : noLedgerB (cfFQ rep k (nEL e₀)) e₀ = true :=
  noLedgerGo_of _ (reached_passes_le rep k e₀) (fun _ hr => NoLedgerRun.reached h hr) _ {} false .init
    (by have := passes_bound_lt e₀; simp at this ⊢; omega)

end Risch.TB.NL
