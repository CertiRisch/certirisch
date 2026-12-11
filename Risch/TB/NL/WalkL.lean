import Risch.TB.NL.RXLStep
import Risch.TB.NL.RootN

/-!
# ADR 0063 step 4.3: pass 1 of a realized ledger run

Step 2's pass-level lemmas (`walk_all_nl`, `bpass_nr_nl`, `reached_scale_nl`, `loopA_ne_root_nl'`)
with the empty ledger replaced by a realized one (`LReal`): the realization is taken over `K`
(`RX` at `φ = id`, `κ''` reading the symbols through `κ : K →+* ℂ`), the builder's own input
`sub0` kept apart. Along a pass whose end ledger is realized and which pushes no witness generator,
both invariants hold to where it stops (`walk_allL`); there no `rootOverLog` refusal and no tower
rescale happens (`bpass_nrL`, through step 2's `exit_nl`, L5); so no reached choice has a tower
scale or a log combination (`reached_scaleL`) and pass 1 never refuses `rootOverLog`
(`loopA_ne_rootL`).
-/

namespace Risch.TB.NL

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I CompPoly Risch.TB.SF Risch.TB.R3 Risch.Analytic
  Risch.TB.L5
open Risch.Build (ExpLog)
open scoped Differential

set_option linter.unusedSectionVars false

variable {K₁ K : Type} [Field K₁] [DecidableEq K₁] [CharZero K₁] [ConstSpan K₁] [Field K] [DecidableEq K]
  [CharZero K] [ConstSpan K] {z₀ : ℂ} {κ : K →+* ℂ} {κ'' : K →+* M z₀} {S : ExpLog (M z₀)}
  {e₀ : ExprK K} {sub0 : List (ExprK K₁)}

theorem KC.of_comp (hκ : ∀ c, κ'' c = algebraMap ℂ (M z₀) (κ c)) : KC κ'' := fun c => ⟨κ c, hκ c⟩

/-- **The invariants to where the pass stops**, on a realized ledger. -/
theorem walk_allL (hC : KC κ'') (hdef : e₀.Defined κ'' S (X z₀))
    {cf : BCfg K₁ K} {rn : BRun K} (hscale : rn.scale = []) (hlc : rn.lc = [])
    (hshift : rn.shift = []) :
    ∀ (k a : ℕ) (b : BSt K₁ K), XInv (RingHom.id K) κ κ'' S e₀ rn a b →
      LReal κ'' S cf.σ
        (stOf (bpass.go cf rn (e₀.mapC (RingHom.id K)).subterms sub0 (List.range' a k) b)).L →
      hasW (stOf (bpass.go cf rn (e₀.mapC (RingHom.id K)).subterms sub0 (List.range' a k) b)) = false →
      ∃ m, XInv (RingHom.id K) κ κ'' S e₀ rn m
          (W0.lastGo cf rn (e₀.mapC (RingHom.id K)).subterms sub0 (List.range' a k) b) ∧
        (bpass.go cf rn (e₀.mapC (RingHom.id K)).subterms sub0 (List.range' a k) b =
          .go (W0.lastGo cf rn (e₀.mapC (RingHom.id K)).subterms sub0 (List.range' a k) b) ∨
         bpass.go cf rn (e₀.mapC (RingHom.id K)).subterms sub0 (List.range' a k) b =
          bstep cf rn (e₀.mapC (RingHom.id K)).subterms sub0
            (W0.lastGo cf rn (e₀.mapC (RingHom.id K)).subterms sub0 (List.range' a k) b) m)
  | 0, a, b, h, _, _ => ⟨a, h, Or.inl (by simp [List.range', bpass.go, W0.lastGo])⟩
  | k + 1, a, b, ⟨⟨I⟩, ⟨cls, hS⟩, hsh, hT, hpos⟩, hL, hW => by
    rw [List.range'_succ] at hL hW ⊢
    simp only [W0.lastGo, bpass.go] at hL hW ⊢
    cases h : bstep cf rn (e₀.mapC (RingHom.id K)).subterms sub0 b a with
    | go b' =>
      rw [h] at hL hW
      dsimp only at hL hW ⊢
      have hE := pass_mono (cf := cf) (rn := rn) (sub := (e₀.mapC (RingHom.id K)).subterms)
        (sub0 := sub0) (List.range' (a + 1) k) b'
      have hW' := hE.noW hW
      have h' := h
      rw [ExprK.mapC_id'] at h'
      obtain ⟨⟨I'⟩, hsh'⟩ := bstep_go_rxL hC hdef hscale hlc hshift I hsh hT h' (hL.prefix hE.1) hW'
      obtain ⟨cls', hS'⟩ := bstep_SIn id_injective I hS h hW'
      exact walk_allL hC hdef hscale hlc hshift k (a + 1) b'
        ⟨⟨I'⟩, ⟨cls', hS'⟩, hsh', bstep_go_rinv hT h, by rw [bstep_go_fst h, hpos, List.range_succ]⟩
        hL hW
    | _ => exact ⟨a, ⟨⟨I⟩, ⟨cls, hS⟩, hsh, hT, hpos⟩, Or.inr (by rw [h])⟩

/-- **One pass on a realized ledger**: no `rootOverLog`, no tower rescale. -/
theorem bpass_nrL (hκ : ∀ c, κ'' c = algebraMap ℂ (M z₀) (κ c))
    (hdef : e₀.Defined κ'' S (X z₀)) (hch : ChainTrans (C := ℂ) κ'' S (X z₀) e₀) {cf : BCfg K₁ K}
    {rn : BRun K} (hscale : rn.scale = []) (hlc : rn.lc = []) (hshift : rn.shift = [])
    (hL : LReal κ'' S cf.σ
      (stOf (bpass cf rn (e₀.mapC (RingHom.id K)).subterms sub0 [] [] (some []))).L)
    (hW : hasW (stOf (bpass cf rn (e₀.mapC (RingHom.id K)).subterms sub0 [] [] (some []))) = false)
    {b' : BSt K₁ K} :
    bpass cf rn (e₀.mapC (RingHom.id K)).subterms sub0 [] [] (some []) ≠ .fail .rootOverLog b' ∧
      ∀ upd p, bpass cf rn (e₀.mapC (RingHom.id K)).subterms sub0 [] [] (some []) ≠ .rescale upd p b' := by
  have hC : KC κ'' := KC.of_comp hκ
  have hinit : XInv (RingHom.id K) κ κ'' S e₀ rn 0
      (⟨StC.init, [], [], [], [], [], [], (some ([] : List (LedgerE K₁))).map
        fun L0 => (StC.init, [], L0), []⟩ : BSt K₁ K) :=
    ⟨RX.init hC.deriv, ⟨[], SIn.init rn⟩, fun h hh => absurd hh List.not_mem_nil, IsRegularTowerK.base, rfl⟩
  unfold bpass at hL hW ⊢
  rw [List.range_eq_range'] at hL hW ⊢
  obtain ⟨m, hP, h | h⟩ := walk_allL hC hdef hscale hlc hshift _ 0 _ hinit hL hW
  · refine ⟨fun h' => ?_, fun _ _ h' => ?_⟩ <;> rw [h] at h' <;> cases h'
  · rw [h]; exact exit_nl id_injective hκ hdef hch hP

/-- **No tower rescale on the reached choices**, when every reached pass ends with a realized
ledger and no witness generator. -/
theorem reached_scaleL (hκ : ∀ c, κ'' c = algebraMap ℂ (M z₀) (κ c))
    (hdef : e₀.Defined κ'' S (X z₀)) (hch : ChainTrans (C := ℂ) κ'' S (X z₀) e₀) {cf : BCfg K₁ K}
    (hnl : ∀ rn, Reached cf (e₀.mapC (RingHom.id K)).subterms sub0 rn →
      LReal κ'' S cf.σ (stOf (bpass cf rn (e₀.mapC (RingHom.id K)).subterms sub0 [] [] (some []))).L ∧
      hasW (stOf (bpass cf rn (e₀.mapC (RingHom.id K)).subterms sub0 [] [] (some []))) = false)
    {rn : BRun K} (hr : Reached cf (e₀.mapC (RingHom.id K)).subterms sub0 rn) :
    rn.scale = [] ∧ rn.lc = [] := by
  induction hr with
  | init => exact ⟨rfl, rfl⟩
  | @step rn0 rn1 tw tw' b hr0 hs ih =>
    unfold loopStep at hs
    dsimp only at hs
    split at hs
    · rename_i upd p b0 hb
      obtain ⟨h1, h2⟩ := hnl rn0 hr0
      exact ((bpass_nrL hκ hdef hch ih.1 ih.2 (reached_shift hr0) h1 h2).2 upd p hb).elim
    all_goals first
      | (split_ifs at hs; cases hs; exact ih)
      | cases hs

/-- **Pass 1 never refuses `rootOverLog`** on a realized-ledger witness-free run. -/
theorem loopA_ne_rootL (hκ : ∀ c, κ'' c = algebraMap ℂ (M z₀) (κ c))
    (hdef : e₀.Defined κ'' S (X z₀)) (hch : ChainTrans (C := ℂ) κ'' S (X z₀) e₀) {cf : BCfg K₁ K}
    (hnl : ∀ rn, Reached cf (e₀.mapC (RingHom.id K)).subterms sub0 rn →
      LReal κ'' S cf.σ (stOf (bpass cf rn (e₀.mapC (RingHom.id K)).subterms sub0 [] [] (some []))).L ∧
      hasW (stOf (bpass cf rn (e₀.mapC (RingHom.id K)).subterms sub0 [] [] (some []))) = false)
    (f : ℕ) (tw : Bool) (b0 b : BSt K₁ K) :
    (loopA cf (e₀.mapC (RingHom.id K)).subterms sub0 f {} tw b0).1 ≠ .fail .rootOverLog b := by
  intro h
  obtain ⟨rn', hr, hp⟩ := Ex.loopA_fail _ _ _ _ .init _ _ (by intro m h'; cases h') h
  obtain ⟨h1, h2⟩ := reached_scaleL hκ hdef hch hnl hr
  obtain ⟨hL, hW⟩ := hnl rn' hr
  exact (bpass_nrL hκ hdef hch h1 h2 (reached_shift hr) hL hW).1 hp

end Risch.TB.NL
