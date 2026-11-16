import Risch.JacK.Phase1
import Risch.JacK.O2Pkg
import Risch.JacK.O2Spec

/-!
# ADR 0027 K5 (T8): phase 1 at a conjugate pair centre

`conj_phase1`: the data `QP2` (`a = f(c)`), `Y₀`, the zero polynomial `W^N` over `𝒪₂` and the `ι` side's
`σ(W)^N`, Lemma S's input and the count `#(disc) = 2 deg W` (each point on one branch; `deg σW = deg W`).
-/

open Polynomial

namespace Risch.JacK.O2

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)
local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

open Risch.Jac.Padic (sh)
open Risch.JacK (branch_dichotomy not_both_branches intPoly_map_zp norm_algebraMap_zp)

/-- **Phase 1 at a conjugate pair centre**. -/
theorem conj_phase1 (hp2 : p ≠ 2) {f A B : ℤ_[p][X]}
    (hAB : A.map red ≠ 0 ∨ B.map red ≠ 0) {U V : 𝕂[X]} (hU : U.Monic) {κ : 𝕂} (hκ : κ ≠ 0)
    {N : ℕ} (hN : 1 ≤ N)
    (hF1 : (A ^ 2 - B ^ 2 * f).map ψ = C κ * U ^ N)
    (hF2 : ∀ α ∈ U.roots, (A.map ψ).eval α + (B.map ψ).eval α * V.eval α = 0)
    (hF3 : ∀ α ∈ U.roots, V.eval α ≠ 0 → ¬((A.map ψ).eval α = 0 ∧ (B.map ψ).eval α = 0))
    (hF4 : ∀ α ∈ U.roots, V.eval α ^ 2 = (f.map ψ).eval α) {ζ : ZMod p}
    (hne : (f.map red).eval ζ ≠ 0) (hns : ¬ IsSquare ((f.map red).eval ζ)) :
    ∃ (c : ℤ_[p]) (Q : QP2 p) (Y₀ : PowerSeries ℤ_[p]) (W : Polynomial Q.R) (h h' : PowerSeries Q.R),
      red c = ζ ∧ Q.a = f.eval c ∧ sh c f = PowerSeries.C Q.a * Y₀ ^ 2 ∧
      PowerSeries.constantCoeff Y₀ = 1 ∧
      W.IsDistinguishedAt (IsLocalRing.maximalIdeal Q.R) ∧ IsUnit h ∧ IsUnit h' ∧
      PowerSeries.map Q.e₂ (sh c A) + PowerSeries.map Q.e₂ (sh c B * Y₀) * PowerSeries.C Q.sR =
        ((W ^ N : Polynomial Q.R) : PowerSeries Q.R) * h ∧
      PowerSeries.map Q.e₂ (sh c A) - PowerSeries.map Q.e₂ (sh c B * Y₀) * PowerSeries.C Q.sR =
        (((W.map Q.sig) ^ N : Polynomial Q.R) : PowerSeries Q.R) * h' ∧
      (X - C ζ) ^ (N * W.natDegree) ∣ A.map red ∧ (X - C ζ) ^ (N * W.natDegree) ∣ B.map red ∧
      (U.roots.filter fun α => ‖α - ψ c‖ < 1).card = 2 * W.natDegree ∧
      (W.map (algebraMap Q.R 𝕂)).roots = (U.roots.filter fun α => ‖α - ψ c‖ < 1 ∧
        ‖V.eval α - Q.s‖ < 1).map (fun α => α - ψ c) ∧
      ((W.map Q.sig).map (algebraMap Q.R 𝕂)).roots = (U.roots.filter fun α => ‖α - ψ c‖ < 1 ∧
        ‖V.eval α + Q.s‖ < 1).map (fun α => α - ψ c) := by
  classical
  obtain ⟨c, Q, Y₀, hc, ha, hY, hY0⟩ := Risch.JacK.exists_conj_branch hp2 hne hns
  have hY0u : IsUnit (PowerSeries.constantCoeff Y₀) := by rw [hY0]; exact isUnit_one
  obtain ⟨W, h, h', hW, hh, hh', hG, hGm, hWr, hVr⟩ :=
    conj_pkg (Q := Q) hp2 hAB hY hY0u hU hκ hN hF1 hF2 hF3 hF4
  have hS := conj_spec_input (Q := Q) (c := c) hY0u hW rfl hG
  rw [hc] at hS
  set y0 := (algebraMap Q.R 𝕂) (Q.e₂ (PowerSeries.constantCoeff Y₀) * Q.sR)
  have hy0 : y0 = Q.s := by
    show ((Q.e₂ (PowerSeries.constantCoeff Y₀) * Q.sR : Q.R) : 𝕂) = Q.s
    rw [hY0, map_one, one_mul]; rfl
  have hy1 : ‖y0‖ = 1 := by rw [hy0]; exact Q.norm_s
  have hc1 : ‖ψ c‖ ≤ 1 := by rw [norm_algebraMap_zp]; exact PadicInt.norm_le_one _
  have hy2 : y0 ^ 2 = (f.map ψ).eval (ψ c) := by
    rw [hy0, Q.hs, ha, eval_map]; exact (eval₂_hom ψ c).symm
  set D := U.roots.filter fun α => ‖α - ψ c‖ < 1
  have hσinj : Function.Injective Q.sig := fun x y hxy => by rw [← Q.sig_sig x, ← Q.sig_sig y, hxy]
  have hψinj : Function.Injective (algebraMap Q.R 𝕂) := Subtype.val_injective
  have hcW : W.natDegree = (D.filter fun α => ‖V.eval α - y0‖ < 1).card := by
    rw [← IsAlgClosed.card_roots_eq_natDegree.trans (natDegree_map_eq_of_injective hψinj W), hWr,
      Multiset.card_map, Multiset.filter_filter]
    exact congrArg Multiset.card (Multiset.filter_congr fun _ _ => and_comm)
  have hcV : W.natDegree = (D.filter fun α => ‖V.eval α + y0‖ < 1).card := by
    rw [← natDegree_map_eq_of_injective hσinj W,
      ← IsAlgClosed.card_roots_eq_natDegree.trans (natDegree_map_eq_of_injective hψinj _), hVr,
      Multiset.card_map, Multiset.filter_filter]
    exact congrArg Multiset.card (Multiset.filter_congr fun _ _ => and_comm)
  have hDsplit : D.filter (fun α => ¬ ‖V.eval α - y0‖ < 1) = D.filter fun α => ‖V.eval α + y0‖ < 1 := by
    refine Multiset.filter_congr fun α hα => ?_
    have hαU := (Multiset.mem_filter.1 hα).1
    have hαc := (Multiset.mem_filter.1 hα).2
    constructor
    · intro hn
      exact (branch_dichotomy (intPoly_map_zp f) hc1 hαc (hF4 α hαU) hy2 hy1).resolve_left hn
    · intro hp' hm
      exact not_both_branches hp2 hy1 hm hp'
  have hcount : D.card = 2 * W.natDegree := by
    have := congrArg Multiset.card (Multiset.filter_add_not (fun α => ‖V.eval α - y0‖ < 1) D)
    rw [Multiset.card_add, hDsplit, ← hcW, ← hcV] at this
    omega
  exact ⟨c, Q, Y₀, W, h, h', hc, ha, hY, hY0, hW, hh, hh', hG, hGm, hS.1, hS.2, hcount,
    by rw [hWr, ← hy0], by rw [hVr, ← hy0]⟩

end Risch.JacK.O2
