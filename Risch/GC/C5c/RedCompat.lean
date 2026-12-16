import Risch.GC.C5c.RedInf

/-!
# ADR 0065 C5c-3, S1 (second part): `t^M·φ(a)` in the lattice at infinity, and its reduction

On an accepted curve, `t^M·φ(Σ uⱼ·wⱼ) = Σ reflect_{M−δⱼ}(uⱼ)(t)·Biⱼ` when `deg uⱼ + δⱼ ≤ M` (`tpow_phi_sum`): `φ(x) = 1/t`
and `φ(wⱼ) = t^{−δⱼ}·Biⱼ`. Reduction commutes with `reflect` (`redK_reflect`), so on `C̄` the same identity holds for
the reductions: `(t^M·φ(a))‾ = t̄^M·φ̄(ā)` (`LamF_inf_eq`, `LamK_inf_eq`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch Risch.GC Risch.GC.C5 Risch.GC.K Polynomial

local notation "tp" => CPolynomial.toPoly

section Generic

variable {F : Type} [Field F] [DecidableEq F] [PerfectField F] {D : Curve F} [Fact (Irreducible D.toPolyK)]
  [Algebra.IsSeparable (RatFunc F) (FF D)] {B Bi : OrderBasis F} {mc mci : MaxCert F} {δ : List ℤ}

/-- `t^N·c(1/t) = reflect_N(c)(t)` for `deg c ≤ N`. -/
lemma tpow_eval_inv (c : F[X]) (N : ℕ) (hc : c.natDegree ≤ N) :
    xF D.atInf ^ N * eval₂ (algebraMap F (FF D.atInf)) (xF D.atInf)⁻¹ c =
      algebraMap F[X] (FF D.atInf) (reflect N c) := by
  have hT : xF D.atInf ≠ 0 := xF_atInf_ne_zero D
  let _ : Invertible (xF D.atInf)⁻¹ := invertibleOfNonzero (inv_ne_zero hT)
  have h := eval₂_reflect_mul_pow (algebraMap F (FF D.atInf)) (xF D.atInf)⁻¹ N c hc
  rw [invOf_eq_inv, inv_inv] at h
  rw [algebraMap_eq_eval₂ (FF D.atInf), ← xF_atInf_eq D, ← h, inv_pow, mul_comm, inv_mul_cancel_right₀ (pow_ne_zero _ hT)]

/-- **`t^M·φ(Σ uⱼ·wⱼ) = Σ reflect_{M−δⱼ}(uⱼ)·Biⱼ`.** -/
theorem tpow_phi_sum (hA : AC.checkAccept D B mc Bi mci δ = true) (M : ℕ) (u : Fin D.n → F[X])
    (hM : ∀ j : Fin D.n, ((u j).natDegree : ℤ) + δ.getD j 0 ≤ M) (hδ : ∀ j : Fin D.n, 0 ≤ δ.getD j 0) :
    xF D.atInf ^ M * K.phiInf D (∑ j, algebraMap F[X] (FF D) (u j) * B.elemR D j) =
      ∑ j : Fin D.n, algebraMap F[X] (FF D.atInf) (reflect (M - δ.getD j 0).toNat (u j)) * Bi.elemR D.atInf j := by
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hT : xF D.atInf ≠ 0 := xF_atInf_ne_zero D
  set N := (M - δ.getD j 0).toNat
  have hN : (N : ℤ) + δ.getD j 0 = M := by simp only [N]; rw [Int.toNat_of_nonneg (by linarith [hM j])]; ring
  have hX : algebraMap (RatFunc F) (FF D.atInf) ((RatFunc.X : RatFunc F) ^ (-(δ.getD j 0))) =
      (xF D.atInf ^ (δ.getD j 0))⁻¹ := by rw [map_zpow₀, zpow_neg]; rfl
  rw [map_mul, phi_poly_eq, phiInf_elem hA j, hX, ← tpow_eval_inv (u j) N (by
    have := hM j; have := hδ j; simp only [N]; omega)]
  have hM' : xF D.atInf ^ M = xF D.atInf ^ N * xF D.atInf ^ (δ.getD j 0) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hT, ← hN]
  rw [hM']
  field_simp

end Generic

section Red

variable {q : ℕ} [Fact q.Prime]

lemma coeff_redK (r : ℚ[X]) (k : ℕ) : (redK q r).coeff k = algebraMap (ZMod q) (Kbar q) ((r.coeff k : ℚ) : ZMod q) := by
  rw [redK, Polynomial.coeff_map, coeff_rPoly]

lemma natDegree_redK_le (r : ℚ[X]) : (redK q r).natDegree ≤ r.natDegree :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => by
    rw [coeff_redK, Polynomial.coeff_eq_zero_of_natDegree_lt hk, Rat.cast_zero, map_zero]

lemma redK_reflect (N : ℕ) (r : ℚ[X]) : redK q (reflect N r) = reflect N (redK q r) := by
  ext k
  rw [coeff_redK, Polynomial.coeff_reflect, Polynomial.coeff_reflect, coeff_redK]

lemma IntP_reflect {r : ℚ[X]} (hr : IntP q r) (N : ℕ) : IntP q (reflect N r) := fun k => by
  rw [Polynomial.coeff_reflect]; exact hr _

end Red

end Risch.GC.C5c
