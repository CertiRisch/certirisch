import Risch.GCInt.NilCheck
import Risch.Hyp.ResInf
import Risch.GC.Div.InfBand

/-!
# ADR 0032 stage GI2: the residue at infinity (Decisions 6), the Laurent-series part

Generic over a field `K` of characteristic 0. With `τ = c₁ sᵉ` (`e ≥ 1`, `c₁ ≠ 0`) and
`Z · τ^S · Den = Num` (`Den` a unit power series), the residue of `Z · ld(τ⁻¹)` (`r dx` with
`x = τ⁻¹`) is `−e · c₁^{−S−1}` times the coefficient of `s^{e + eS}` in `Num / Den`
(`res_at_inf`). Coefficient maps commute with `ld` and `res` (`ld_lmap`, `res_lmap`).
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial

namespace Risch.GCInt

open Risch.Hyp Risch.Hyp.Laurent

section Generic

variable {K : Type*} [Field K]

lemma single_inv' (a : ℤ) {c : K} (hc : c ≠ 0) :
    (HahnSeries.single a c : LaurentSeries K)⁻¹ = HahnSeries.single (-a) c⁻¹ := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [HahnSeries.single_mul_single, add_neg_cancel, mul_inv_cancel₀ hc]; rfl

lemma single_zpow (a : ℤ) {c : K} (hc : c ≠ 0) (S : ℤ) :
    (HahnSeries.single a c : LaurentSeries K) ^ S = HahnSeries.single (a * S) (c ^ S) := by
  rcases Int.eq_nat_or_neg S with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, HahnSeries.single_pow, zpow_natCast, nsmul_eq_mul, mul_comm]
  · rw [zpow_neg, zpow_natCast, HahnSeries.single_pow, single_inv' _ (pow_ne_zero _ hc), zpow_neg,
      zpow_natCast, nsmul_eq_mul]
    congr 1; ring

lemma single_eq_C_mul (j : ℤ) (a : K) :
    (HahnSeries.single j a : LaurentSeries K) = HahnSeries.C a * HahnSeries.single j 1 := by
  rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]

lemma ld_single (a : ℤ) (c : K) :
    ld (HahnSeries.single a c : LaurentSeries K) = HahnSeries.single (a - 1) ((a : K) * c) := by
  ext n
  rw [ld, Laurent.coeff_derivative]
  by_cases hn : n = a - 1
  · subst hn; simp
  · rw [HahnSeries.coeff_single_of_ne hn, HahnSeries.coeff_single_of_ne (by omega), mul_zero]

lemma ofPowerSeries_inv {D : PowerSeries K} (hD : PowerSeries.constantCoeff D ≠ 0) :
    HahnSeries.ofPowerSeries ℤ K D⁻¹ = (HahnSeries.ofPowerSeries ℤ K D)⁻¹ := by
  refine (inv_eq_of_mul_eq_one_right ?_).symm
  rw [← map_mul, PowerSeries.mul_inv_cancel D hD, map_one]

lemma res_single_mul' (j : ℤ) (F : PowerSeries K) :
    res (HahnSeries.single j (1 : K) * HahnSeries.ofPowerSeries ℤ K F) =
      if -1 - j < 0 then 0 else PowerSeries.coeff (-1 - j).natAbs F := by
  rw [Laurent.res, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]

/-- **The residue at a place over `∞`.** -/
lemma res_at_inf [CharZero K] (Z : LaurentSeries K) (e : ℕ) {c₁ : K} (hc : c₁ ≠ 0) (S : ℤ)
    {Num Den : PowerSeries K} (hDen : PowerSeries.constantCoeff Den ≠ 0)
    (h : Z * (HahnSeries.single (e : ℤ) c₁) ^ S * HahnSeries.ofPowerSeries ℤ K Den =
      HahnSeries.ofPowerSeries ℤ K Num) :
    res (Z * ld (HahnSeries.single (e : ℤ) c₁)⁻¹) =
      -(e : K) * c₁⁻¹ * c₁ ^ (-S) *
        (if e + e * S < 0 then 0 else PowerSeries.coeff (e + e * S).natAbs (Num * Den⁻¹)) := by
  have hD0 : HahnSeries.ofPowerSeries ℤ K Den ≠ 0 := by
    intro h0; apply hDen
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ),
      h0]; rfl
  have hτ : (HahnSeries.single (e : ℤ) c₁ : LaurentSeries K) ^ S ≠ 0 :=
    zpow_ne_zero _ (HahnSeries.single_ne_zero hc)
  have hZ : Z = HahnSeries.single (-(e * S)) (c₁ ^ (-S)) * HahnSeries.ofPowerSeries ℤ K (Num * Den⁻¹) := by
    rw [map_mul, ofPowerSeries_inv hDen, ← h, single_zpow _ hc, mul_assoc Z, mul_assoc Z,
      mul_inv_cancel_right₀ hD0, ← mul_assoc, mul_comm _ Z, mul_assoc, HahnSeries.single_mul_single,
      neg_add_cancel, zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ hc)]
    exact (mul_one Z).symm
  rw [hZ, single_inv' _ hc, ld_single, mul_comm, ← mul_assoc, HahnSeries.single_mul_single,
    single_eq_C_mul, mul_assoc, res_smul, res_single_mul']
  have e1 : -1 - (-(e : ℤ) - 1 + -(e * S)) = e + e * S := by ring
  rw [e1]
  push_cast
  ring

/-- Coefficient maps commute with `ld`. -/
lemma ld_lmap {R : Type*} [Field R] (ρ : K →+* R) (F : LaurentSeries K) :
    ld (lmap ρ F) = lmap ρ (ld F) := by
  ext n
  rw [ld, Laurent.coeff_derivative, lmap_coeff, lmap_coeff, ld, Laurent.coeff_derivative, map_mul,
    map_intCast]

lemma res_lmap {R : Type*} [Field R] (ρ : K →+* R) (F : LaurentSeries K) :
    res (lmap ρ F) = ρ (res F) := lmap_coeff ρ F (-1)

end Generic

/-! ## The quotient-series witness (over `ℚ(θ)`) -/

section Witness

open Risch.GC CompPoly

variable {μ : PQ} [Fact (Irreducible (CPolynomial.toPoly μ))]

/-- **The quotient witness:** if `q·den ≡ num` at `t^j` for `j ≤ K` and `q_K ≡ 0` (mod `μ`), with
`num`, `den` approximating `Num`, `Den` (`Den` a unit), then the coefficient of `t^K` in `Num/Den`
is `0`. -/
lemma coeff_quot_eq_zero (hμ : (CPolynomial.toPoly μ).Monic) {q num den : List PQ}
    {Num Den : PowerSeries (Kμ μ)} {N T K : ℕ} (hNT : N ≤ T) (hKN : K < N)
    (hnum : Approx μ N num Num) (hden : Approx μ T den Den) (hDen : PowerSeries.constantCoeff Den ≠ 0)
    (hq : ∀ j < K + 1, nred μ (lget (smul' μ T q den) j - lget num j) = 0)
    (hqK : nred μ (lget q K) = 0) :
    PowerSeries.coeff K (Num * Den⁻¹) = 0 := by
  set qh : PowerSeries (Kμ μ) := PowerSeries.mk fun k => ev μ (lget q k)
  have hqh : Approx μ T q qh := fun k _ => by simp [qh, PowerSeries.coeff_mk]
  have hs := approx_smul' hμ le_rfl hqh hden
  have hlow : ∀ j ≤ K, PowerSeries.coeff j (Num - qh * Den) = 0 := by
    intro j hj
    have h1 := congrArg (ev μ) (hq j (by omega))
    rw [ev_nred hμ, map_sub, map_zero, sub_eq_zero, hs j (by omega), hnum j (by omega)] at h1
    rw [map_sub, h1, sub_self]
  have hsplit : Num * Den⁻¹ = (Num - qh * Den) * Den⁻¹ + qh := by
    rw [sub_mul, mul_assoc, PowerSeries.mul_inv_cancel Den hDen, mul_one, sub_add_cancel]
  rw [hsplit, map_add, PowerSeries.coeff_mul, Finset.sum_eq_zero, zero_add]
  · simp only [qh, PowerSeries.coeff_mk]
    rw [← ev_nred hμ, hqK, map_zero]
  · intro x hx
    rw [hlow x.1 (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx; omega), zero_mul]

end Witness

end Risch.GCInt
