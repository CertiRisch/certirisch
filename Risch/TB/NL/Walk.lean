import Risch.TB.NL.Mono
import Risch.TB.Sound1

/-!
# ADR 0063 step 2: the exact realization along a pass

From the initial state (`RX.init`), every `go` step of a pass with no tower scale, log combination
or shift keeps `RX` and the zero shifts, provided the pass ends with an empty ledger and no witness
generator (`walk_rx`): by `pass_mono`, every intermediate state then has both.
-/

namespace Risch.TB.NL

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I CompPoly Risch.TB.SF Risch.TB.R3 Risch.Analytic
open Risch.Build (ExpLog)
open scoped Differential

set_option linter.unusedSectionVars false

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K] [DecidableEq K]
  [CharZero K] [ConstSpan K] {φ : K₀ →+* K} {z₀ : ℂ} {κ'' : K₀ →+* M z₀} {S : ExpLog (M z₀)}
  {e₀ : ExprK K₀}

/-- **The initial state's exact realization.** -/
theorem RX.init (hκ : ∀ c, (κ'' c)′ = 0) : Nonempty (RX φ κ'' S e₀ StC.init) := by
  obtain ⟨φ₀, hD, hx, hc⟩ := exists_baseC κ'' hκ (X z₀) (X_deriv z₀)
  exact ⟨⟨.base, φ₀, .base, fun j => Fin.elim0 j, fun j => Fin.elim0 j, hD, hx, hc,
    (fun pv h => by cases h), fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩⟩

/-- **The exact realization along a pass**, up to its last `go` state. -/
theorem walk_rx (hι : Function.Injective φ) (hdef : e₀.Defined κ'' S (X z₀))
    {cf : BCfg K₀ K} {rn : BRun K} (hscale : rn.scale = []) (hlc : rn.lc = [])
    (hshift : rn.shift = []) :
    ∀ (ps : List ℕ) (b : BSt K₀ K), RX φ κ'' S e₀ b.s → (∀ h ∈ b.s.sh, h = 0) →
      IsRegularTowerK b.s.T →
      (stOf (bpass.go cf rn (e₀.mapC φ).subterms e₀.subterms ps b)).L = [] →
      hasW (stOf (bpass.go cf rn (e₀.mapC φ).subterms e₀.subterms ps b)) = false →
      Nonempty (RX φ κ'' S e₀ (W0.lastGo cf rn (e₀.mapC φ).subterms e₀.subterms ps b).s) ∧
        (∀ h ∈ (W0.lastGo cf rn (e₀.mapC φ).subterms e₀.subterms ps b).s.sh, h = 0) ∧
        IsRegularTowerK (W0.lastGo cf rn (e₀.mapC φ).subterms e₀.subterms ps b).s.T
  | [], b, I, hsh, hT, _, _ => ⟨⟨I⟩, hsh, hT⟩
  | p :: ps, b, I, hsh, hT, hL, hW => by
    simp only [W0.lastGo]
    simp only [bpass.go] at hL hW
    cases h : bstep cf rn (e₀.mapC φ).subterms e₀.subterms b p with
    | go b' =>
      rw [h] at hL hW
      dsimp only at hL hW ⊢
      have hE := pass_mono (cf := cf) (rn := rn) (sub := (e₀.mapC φ).subterms) (sub0 := e₀.subterms) ps b'
      obtain ⟨⟨I'⟩, hsh'⟩ := bstep_go_rx hι hdef hscale hlc hshift I hsh hT h (hE.L_nil hL) (hE.noW hW)
      exact walk_rx hι hdef hscale hlc hshift ps b' I' hsh' (bstep_go_rinv hT h) hL hW
    | _ => exact ⟨⟨I⟩, hsh, hT⟩

end Risch.TB.NL
