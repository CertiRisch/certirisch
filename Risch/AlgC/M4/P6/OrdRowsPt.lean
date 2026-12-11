import Risch.AlgC.M4.P6.OrdRowsConv
import Risch.AlgC.M4.BranchA
import Risch.AlgC.M4.ReducedTube
import Risch.AlgC.M1.OrdRedSound

/-!
# ADR 0062 P6 (C): discharging the point conditions `PtOK`

`PtOK`'s inverses are computed (`oInvP`, `oEvalPt` on the derivative lists). Here they are reduced to geometry:
at every root of `μ̄` the point is on `F̄`, and for `e = 1` `F̄_y ≠ 0`, for `e ≠ 1` `F̄_y = 0` and `F̄_x ≠ 0`
(`ptOK_of`). The derivative lists are the derivatives (`bivL_dY`, `bivL_dX`); `oEvalPt` evaluates (`oEvalPt_spec`);
`oInvP` inverts at every root when the input vanishes at none (`oInvP_spec`, as M1's `oInv_spec`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial CompPoly Risch.GC Risch.AlgC.M1 Risch.AlgC.M4

variable {p : ℕ} [Fact p.Prime]

lemma coeff_bivL (F : List (PF p)) (j : ℕ) : (bivL F).coeff j = CPolynomial.toPoly (F.getD j 0) := by
  classical
  rw [bivL, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  by_cases hj : j < F.length
  · rw [Finset.sum_eq_single j (fun b _ hb => by rw [if_neg (Ne.symm hb), mul_zero])
      (fun h => absurd (Finset.mem_range.2 hj) h), if_pos rfl, mul_one]
  · rw [Finset.sum_eq_zero fun b hb => ?_, List.getD_eq_default _ _ (by omega), CPolynomial.toPoly_zero]
    have hb' := Finset.mem_range.1 hb
    rw [if_neg (by omega), mul_zero]

/-- The y-derivative list is `∂F/∂y`. -/
lemma bivL_dY (F : List (PF p)) : bivL (dYList p F) = derivative (bivL F) := by
  ext1 j
  rw [coeff_bivL, coeff_derivative, coeff_bivL]
  by_cases hj : j < F.length - 1
  · rw [dYList, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range,
      CPolynomial.toPoly_mul, CPolynomial.C_toPoly, mul_comm, ← C_eq_natCast, map_natCast]
    simp
  · rw [List.getD_eq_default _ _ (by simp [dYList]; omega), List.getD_eq_default _ _ (by omega),
      CPolynomial.toPoly_zero, zero_mul]

/-- The x-derivative list is `∂F/∂x`. -/
lemma bivL_dX (F : List (PF p)) : bivL (dXList p F) = dXL (bivL F) := by
  ext1 j
  rw [coeff_bivL, coeff_dXL', coeff_bivL, dXList]
  by_cases hj : j < F.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, CPolynomial.derivative_toPoly,
      List.getD_eq_getElem _ _ hj]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega),
      CPolynomial.toPoly_zero, derivative_zero]

variable {L : Type} [Field L] [Algebra (ZMod p) L]

/-- `oEvalPt` evaluates at the point. -/
lemma oEvalPt_spec (θ : L) (μ : PF p) (hμ : (CPolynomial.toPoly μ).Monic) (hφ : oEv θ μ = 0)
    (G : List (PF p)) (α y₀ : PF p) :
    oEv θ (oEvalPt p μ G α y₀) = evalAt (bivLL (L := L) G) (oEv θ α) (oEv θ y₀) := by
  have hc : ∀ a : PF p, oSer (oEv θ) [a] = PowerSeries.C (oEv θ a) := fun a => by
    ext k; rw [coeff_oSer, PowerSeries.coeff_C]; rcases k with _ | k <;> simp
  rw [oEvalPt, oEvalF_spec θ μ hμ hφ 1 G [α] [y₀] 0 Nat.one_pos, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_evalSerL, hc, hc, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_C]

/-- **The computed inverse.** If `d` vanishes at no root of `μ̄`, `oInvP` inverts it at every root. -/
lemma oInvP_spec [IsAlgClosed L] (μ d : PF p) (hμ : (CPolynomial.toPoly μ).Monic)
    (hroots : ∀ t : L, oEv t μ = 0 → oEv t d ≠ 0) (θ : L) (hθ : oEv θ μ = 0) :
    oEv θ (oInvP p μ d) * oEv θ d = 1 := by
  classical
  have hcop : IsCoprime (CPolynomial.toPoly d) (CPolynomial.toPoly μ) := by
    rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed (ZMod p) L]
    intro t
    by_cases ht : oEv t μ = 0
    · left
      have : aeval t (CPolynomial.toPoly d) = oEv t d := by rw [oEv_apply, aeval_def]
      rw [this]; exact hroots t ht
    · right
      have : aeval t (CPolynomial.toPoly μ) = oEv t μ := by rw [oEv_apply, aeval_def]
      rw [this]; exact ht
  have hb := normXgcd_bezout_one_F d μ hcop
  have h : oEv θ (CPolynomial.normXgcd d μ 0).2.1 * oEv θ d +
      oEv θ (CPolynomial.normXgcd d μ 0).2.2 * oEv θ μ = 1 := by
    rw [← map_mul, ← map_mul, ← map_add, hb, map_one]
  rw [hθ, mul_zero, add_zero] at h
  rw [oInvP, φ_modByMonic _ μ _ hμ hθ]
  exact h

lemma bivLL_dY (F : List (PF p)) : bivLL (L := L) (dYList p F) = derivative (bivLL (L := L) F) := by
  rw [bivLL, bivL_dY, Polynomial.derivative_map]

lemma bivLL_dX (F : List (PF p)) : bivLL (L := L) (dXList p F) = dXL (bivLL (L := L) F) := by
  rw [bivLL, bivL_dX, dXL_mapP]

variable (F : List (PF p)) (w : PlaceW)

local notation "μ̄" => oRedP p w.μ
local notation "ᾱ" => CPolynomial.modByMonic (oRedP p w.α) (oRedP p w.μ)
local notation "ȳ" => CPolynomial.modByMonic (oRedP p (lget w.ys 0)) (oRedP p w.μ)

/-- **`PtOK` from geometry.** At every root of `μ̄` the point is on `F̄`, and `F̄_y ≠ 0` (`e = 1`) or
`F̄_y = 0`, `F̄_x ≠ 0` (`e ≠ 1`). -/
theorem ptOK_of [IsAlgClosed L] (hμ : (CPolynomial.toPoly μ̄).Monic)
    (hgeo : ∀ t : L, oEv t μ̄ = 0 →
      evalAt (bivLL (L := L) F) (oEv t ᾱ) (oEv t ȳ) = 0 ∧
      (w.e = 1 → evalAt (derivative (bivLL (L := L) F)) (oEv t ᾱ) (oEv t ȳ) ≠ 0) ∧
      (w.e ≠ 1 → evalAt (derivative (bivLL (L := L) F)) (oEv t ᾱ) (oEv t ȳ) = 0 ∧
        evalAt (dXL (bivLL (L := L) F)) (oEv t ᾱ) (oEv t ȳ) ≠ 0))
    (θ : L) (hθ : oEv θ μ̄ = 0) : PtOK F w θ := by
  obtain ⟨h0, hy, hx⟩ := hgeo θ hθ
  refine ⟨h0, fun hw => ?_, fun hw => ⟨(hx hw).1, ?_⟩⟩
  · have e := fun (t : L) (ht : oEv t μ̄ = 0) => oEvalPt_spec t μ̄ hμ ht (dYList p F) ᾱ ȳ
    rw [← bivLL_dY, ← e θ hθ]
    refine oInvP_spec μ̄ _ hμ (fun t ht => ?_) θ hθ
    rw [e t ht, bivLL_dY]; exact (hgeo t ht).2.1 hw
  · have e := fun (t : L) (ht : oEv t μ̄ = 0) => oEvalPt_spec t μ̄ hμ ht (dXList p F) ᾱ ȳ
    rw [← bivLL_dX, ← e θ hθ]
    refine oInvP_spec μ̄ _ hμ (fun t ht => ?_) θ hθ
    rw [e t ht, bivLL_dX]; exact ((hgeo t ht).2.2 hw).2

end Risch.AlgC.M4.P6
