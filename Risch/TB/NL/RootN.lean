import Risch.TB.NL.ExitN

/-!
# ADR 0063 step 2: no `rootOverLog` in pass 1 of an empty-ledger witness-free run

A pass from choices with no tower scale, log combination or shift, ending with an empty ledger and
no witness generator, neither refuses `rootOverLog` nor asks for a tower rescale (`bpass_nr_nl`). On
the choices pass 1 reaches, the shift is never set (`reached_shift`) and no tower rescale happens
(`reached_scale_nl`), so pass 1 never refuses `rootOverLog` (`loopA_ne_root_nl'`).
-/

namespace Risch.TB.NL

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I CompPoly Risch.TB.SF Risch.TB.R3 Risch.Analytic
  Risch.TB.L5
open Risch.Build (ExpLog)
open scoped Differential

set_option linter.unusedSectionVars false

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K] [DecidableEq K]
  [CharZero K] [ConstSpan K] {φ : K₀ →+* K} {κ : K₀ →+* ℂ} {z₀ : ℂ} {κ'' : K₀ →+* M z₀}
  {S : ExpLog (M z₀)} {e₀ : ExprK K₀}
  {K₁ : Type} [Field K₁] [DecidableEq K₁] [CharZero K₁] [ConstSpan K₁] {sub0 : List (ExprK K₁)}

/-- **One pass, in class**: no `rootOverLog`, no tower rescale. -/
theorem bpass_nr_nl (hι : Function.Injective φ) (hκ : ∀ c, κ'' c = algebraMap ℂ (M z₀) (κ c))
    (hdef : e₀.Defined κ'' S (X z₀)) (hch : ChainTrans (C := ℂ) κ'' S (X z₀) e₀) {cf : BCfg K₁ K}
    {rn : BRun K} (hscale : rn.scale = []) (hlc : rn.lc = []) (hshift : rn.shift = [])
    (hL : (stOf (bpass cf rn (e₀.mapC φ).subterms sub0 [] [] (some []))).L = [])
    (hW : hasW (stOf (bpass cf rn (e₀.mapC φ).subterms sub0 [] [] (some []))) = false)
    {b' : BSt K₁ K} :
    bpass cf rn (e₀.mapC φ).subterms sub0 [] [] (some []) ≠ .fail .rootOverLog b' ∧
      ∀ upd p, bpass cf rn (e₀.mapC φ).subterms sub0 [] [] (some []) ≠ .rescale upd p b' := by
  have hκ' : ∀ c, (κ'' c)′ = 0 := fun c => by rw [hκ]; exact const_deriv z₀ _
  have hinit : XInv φ κ κ'' S e₀ rn 0
      (⟨StC.init, [], [], [], [], [], [], (some ([] : List (LedgerE K₁))).map
        fun L0 => (StC.init, [], L0), []⟩ : BSt K₁ K) :=
    ⟨RX.init hκ', ⟨[], SIn.init rn⟩, fun h hh => absurd hh List.not_mem_nil, IsRegularTowerK.base, rfl⟩
  unfold bpass at hL hW ⊢
  rw [List.range_eq_range'] at hL hW ⊢
  obtain ⟨m, hP, h | h⟩ := walk_all_nl hι hdef hscale hlc hshift _ 0 _ hinit hL hW
  · refine ⟨fun h' => ?_, fun _ _ h' => ?_⟩ <;> rw [h] at h' <;> cases h'
  · rw [h]; exact exit_nl hι hκ hdef hch hP

/-- Pass 1's restarts never set the shift. -/
theorem reached_shift {cf : BCfg K₁ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₁)} {rn : BRun K}
    (hr : Reached cf sub sub0 rn) : rn.shift = [] := by
  induction hr with
  | init => rfl
  | step _ hs ih =>
    unfold loopStep at hs
    dsimp only at hs
    split at hs
    all_goals first
      | (split_ifs at hs; cases hs; exact ih)
      | cases hs

/-- **No tower rescale on the reached choices**, when every reached pass ends with an empty ledger
and no witness generator. -/
theorem reached_scale_nl (hι : Function.Injective φ) (hκ : ∀ c, κ'' c = algebraMap ℂ (M z₀) (κ c))
    (hdef : e₀.Defined κ'' S (X z₀)) (hch : ChainTrans (C := ℂ) κ'' S (X z₀) e₀) {cf : BCfg K₁ K}
    (hnl : ∀ rn, Reached cf (e₀.mapC φ).subterms sub0 rn →
      (stOf (bpass cf rn (e₀.mapC φ).subterms sub0 [] [] (some []))).L = [] ∧
      hasW (stOf (bpass cf rn (e₀.mapC φ).subterms sub0 [] [] (some []))) = false)
    {rn : BRun K} (hr : Reached cf (e₀.mapC φ).subterms sub0 rn) : rn.scale = [] ∧ rn.lc = [] := by
  induction hr with
  | init => exact ⟨rfl, rfl⟩
  | @step rn0 rn1 tw tw' b hr0 hs ih =>
    unfold loopStep at hs
    dsimp only at hs
    split at hs
    · rename_i upd p b0 hb
      obtain ⟨h1, h2⟩ := hnl rn0 hr0
      exact ((bpass_nr_nl hι hκ hdef hch ih.1 ih.2 (reached_shift hr0) h1 h2).2 upd p hb).elim
    all_goals first
      | (split_ifs at hs; cases hs; exact ih)
      | cases hs

/-- **Pass 1 never refuses `rootOverLog`** in class. -/
theorem loopA_ne_root_nl' (hι : Function.Injective φ) (hκ : ∀ c, κ'' c = algebraMap ℂ (M z₀) (κ c))
    (hdef : e₀.Defined κ'' S (X z₀)) (hch : ChainTrans (C := ℂ) κ'' S (X z₀) e₀) {cf : BCfg K₁ K}
    (hnl : ∀ rn, Reached cf (e₀.mapC φ).subterms sub0 rn →
      (stOf (bpass cf rn (e₀.mapC φ).subterms sub0 [] [] (some []))).L = [] ∧
      hasW (stOf (bpass cf rn (e₀.mapC φ).subterms sub0 [] [] (some []))) = false)
    (f : ℕ) (tw : Bool) (b0 b : BSt K₁ K) :
    (loopA cf (e₀.mapC φ).subterms sub0 f {} tw b0).1 ≠ .fail .rootOverLog b := by
  intro h
  obtain ⟨rn', hr, hp⟩ := Ex.loopA_fail _ _ _ _ .init _ _ (by intro m h'; cases h') h
  obtain ⟨h1, h2⟩ := reached_scale_nl hι hκ hdef hch hnl hr
  obtain ⟨hL, hW⟩ := hnl rn' hr
  exact (bpass_nr_nl hι hκ hdef hch h1 h2 (reached_shift hr) hL hW).1 hp

end Risch.TB.NL
