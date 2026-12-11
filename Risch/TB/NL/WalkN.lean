import Risch.TB.NL.SInStep

/-!
# ADR 0063 step 2: both invariants along a pass

The exact realization and the split invariant hold together up to a pass's last `go` state
(`walk_nl`), in a pass with no tower scale, log combination or shift that ends with an empty ledger
and no witness generator.
-/

namespace Risch.TB.NL

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I CompPoly Risch.TB.SF Risch.TB.R3 Risch.Analytic
open Risch.Build (ExpLog)
open scoped Differential

set_option linter.unusedSectionVars false

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K] [DecidableEq K]
  [CharZero K] [ConstSpan K] {φ : K₀ →+* K} {κ : K₀ →+* ℂ} {z₀ : ℂ} {κ'' : K₀ →+* M z₀}
  {S : ExpLog (M z₀)} {e₀ : ExprK K₀}
  {K₁ : Type} [Field K₁] [DecidableEq K₁] [CharZero K₁] [ConstSpan K₁] {sub0 : List (ExprK K₁)}

/-- **Both invariants along a pass.** -/
theorem walk_nl (hι : Function.Injective φ) (hdef : e₀.Defined κ'' S (X z₀))
    {cf : BCfg K₁ K} {rn : BRun K} (hscale : rn.scale = []) (hlc : rn.lc = [])
    (hshift : rn.shift = []) :
    ∀ (ps : List ℕ) (b : BSt K₁ K) (cls : List (Option (Piece K))), RX φ κ'' S e₀ b.s →
      SIn φ κ rn b.s.T b.isExp b.gpos b.base cls → (∀ h ∈ b.s.sh, h = 0) →
      IsRegularTowerK b.s.T →
      (stOf (bpass.go cf rn (e₀.mapC φ).subterms sub0 ps b)).L = [] →
      hasW (stOf (bpass.go cf rn (e₀.mapC φ).subterms sub0 ps b)) = false →
      Nonempty (RX φ κ'' S e₀ (W0.lastGo cf rn (e₀.mapC φ).subterms sub0 ps b).s) ∧
        (∃ cls', SIn φ κ rn (W0.lastGo cf rn (e₀.mapC φ).subterms sub0 ps b).s.T
          (W0.lastGo cf rn (e₀.mapC φ).subterms sub0 ps b).isExp
          (W0.lastGo cf rn (e₀.mapC φ).subterms sub0 ps b).gpos
          (W0.lastGo cf rn (e₀.mapC φ).subterms sub0 ps b).base cls') ∧
        (∀ h ∈ (W0.lastGo cf rn (e₀.mapC φ).subterms sub0 ps b).s.sh, h = 0) ∧
        IsRegularTowerK (W0.lastGo cf rn (e₀.mapC φ).subterms sub0 ps b).s.T
  | [], b, cls, I, hS, hsh, hT, _, _ => ⟨⟨I⟩, ⟨cls, hS⟩, hsh, hT⟩
  | p :: ps, b, cls, I, hS, hsh, hT, hL, hW => by
    simp only [W0.lastGo]
    simp only [bpass.go] at hL hW
    cases h : bstep cf rn (e₀.mapC φ).subterms sub0 b p with
    | go b' =>
      rw [h] at hL hW
      dsimp only at hL hW ⊢
      have hE := pass_mono (cf := cf) (rn := rn) (sub := (e₀.mapC φ).subterms) (sub0 := sub0) ps b'
      have hW' := hE.noW hW
      obtain ⟨⟨I'⟩, hsh'⟩ := bstep_go_rx hι hdef hscale hlc hshift I hsh hT h (hE.L_nil hL) hW'
      obtain ⟨cls', hS'⟩ := bstep_SIn hι I hS h hW'
      exact walk_nl hι hdef hscale hlc hshift ps b' cls' I' hS' hsh' (bstep_go_rinv hT h) hL hW
    | _ => exact ⟨⟨I⟩, ⟨cls, hS⟩, hsh, hT⟩

end Risch.TB.NL
