import Risch.AlgC.M3.InfDatum
import Risch.AlgC.M3.RedCompat3
import Risch.AlgC.M3.InfNormal3
import Risch.AlgC.M3.PlaceInf3

/-!
# ADR 0060 stage S4: tests of the infinity datum (Appendix A parts 3 and 4, verbatim)

M3-S13's honest controls and forged data (§11b–§11d: a point missing, `e` off by one, `R` not separable,
`z = y`, not a uniformizer, a branch at the wrong point, off the curve), and M3-D35/M3-S14's (§11f:
honest pairs computed directly, forged pairs, the degenerate `R = 0` rejected by M3-S13, the
leading-coefficient hypothesis load-bearing).
-/
namespace Risch.AlgC.M3D

open CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.G5 Risch.NumField Risch.AlgC.M3

/-! ### M3-S13's tests (v4, §11b; lead 2026-12-04): honest controls and forged data -/

section S13Tests

open Polynomial

/-- The K1 producer's data on `y² = x⁴ + 1`: `g = 2`, `e = 1`, `z = y/x²`, `R = Y² − 1` (points `±1`). -/
theorem infDatumK1_x4 {K : Type*} [Field K] :
    (infDatumK1 2 (X ^ 4 + 1 : K[X])).e = 1 ∧ (infDatumK1 2 (X ^ 4 + 1 : K[X])).a = 1 ∧
      (infDatumK1 2 (X ^ 4 + 1 : K[X])).b = 2 ∧ (infDatumK1 2 (X ^ 4 + 1 : K[X])).R = X ^ 2 - 1 := by
  have hd : (X ^ 4 + 1 : K[X]).natDegree = 4 := by compute_degree!
  have hl : (X ^ 4 + 1 : K[X]).leadingCoeff = 1 := by
    rw [leadingCoeff, hd]; simp [coeff_one]
  simp only [infDatumK1, zExpK1, hd, hl, map_one]
  norm_num

/-- The K1 producer's data on `y³ = x³ + x + 1`: `g = 3`, `e = 1`, `z = y/x`, `R = Y³ − 1`. -/
theorem infDatumK1_x3 {K : Type*} [Field K] :
    (infDatumK1 3 (X ^ 3 + X + 1 : K[X])).e = 1 ∧ (infDatumK1 3 (X ^ 3 + X + 1 : K[X])).a = 1 ∧
      (infDatumK1 3 (X ^ 3 + X + 1 : K[X])).b = 1 ∧ (infDatumK1 3 (X ^ 3 + X + 1 : K[X])).R = X ^ 3 - 1 := by
  have hd : (X ^ 3 + X + 1 : K[X]).natDegree = 3 := by compute_degree!
  have hl : (X ^ 3 + X + 1 : K[X]).leadingCoeff = 1 := by
    rw [leadingCoeff, hd]; simp [coeff_one, coeff_X]
  simp only [infDatumK1, zExpK1, hd, hl, map_one]
  norm_num

/-- **Honest controls** (from M3-S13K1): the producer meets M3-S13 on both curves over `ℚ̄`. -/
theorem spec_x4 : (infDatumK1 2 (X ^ 4 + 1 : (AlgebraicClosure ℚ)[X])).Spec 2 (X ^ 4 + 1) := by
  have hd : (X ^ 4 + 1 : (AlgebraicClosure ℚ)[X]).natDegree = 4 := by compute_degree!
  exact infDatumK1_spec _ _ (by norm_num) (fun h => by rw [h, natDegree_zero] at hd; norm_num at hd)

theorem spec_x3 : (infDatumK1 3 (X ^ 3 + X + 1 : (AlgebraicClosure ℚ)[X])).Spec 3 (X ^ 3 + X + 1) := by
  have hd : (X ^ 3 + X + 1 : (AlgebraicClosure ℚ)[X]).natDegree = 3 := by compute_degree!
  exact infDatumK1_spec _ _ (by norm_num) (fun h => by rw [h, natDegree_zero] at hd; norm_num at hd)

/-- **Forged: a point at infinity missing** (`R = Y − 1`, dropping `−1`): completeness fails. -/
theorem forged_missing {K : Type*} [Field K] :
    ¬ ({ infDatumK1 2 (X ^ 4 + 1 : K[X]) with R := X - 1 } : InfDatum K).Spec 2 (X ^ 4 + 1) := by
  rintro ⟨-, -, hc, -⟩
  obtain ⟨he, -⟩ := infDatumK1_x4 (K := K)
  have h1 : (X - 1 : K[X]).natDegree = 1 := by compute_degree!
  change (infDatumK1 2 (X ^ 4 + 1 : K[X])).e * (X - 1 : K[X]).natDegree = 2 at hc
  rw [he, h1] at hc; norm_num at hc

/-- **Forged: `e` off by one**, both ways (`e = 2`: completeness fails; `e = 0`: `e > 0` fails). -/
theorem forged_e_succ {K : Type*} [Field K] :
    ¬ ({ infDatumK1 2 (X ^ 4 + 1 : K[X]) with e := 2 } : InfDatum K).Spec 2 (X ^ 4 + 1) := by
  rintro ⟨-, -, hc, -⟩
  obtain ⟨-, -, -, hR⟩ := infDatumK1_x4 (K := K)
  have : (X ^ 2 - 1 : K[X]).natDegree = 2 := by compute_degree!
  simp only [hR, this] at hc; norm_num at hc

theorem forged_e_pred {K : Type*} [Field K] :
    ¬ ({ infDatumK1 2 (X ^ 4 + 1 : K[X]) with e := 0 } : InfDatum K).Spec 2 (X ^ 4 + 1) := by
  rintro ⟨h0, -⟩; exact lt_irrefl 0 h0

/-- **Forged: `R` not separable** (`R = (Y − 1)²`; it passes the count `1·2 = 2`, so only separability
rejects it). -/
theorem forged_not_sep {K : Type*} [Field K] :
    ¬ ({ infDatumK1 2 (X ^ 4 + 1 : K[X]) with R := (X - C 1) ^ 2 } : InfDatum K).Spec 2 (X ^ 4 + 1) := by
  rintro ⟨-, hs, -⟩
  have hsq := hs.squarefree
  exact not_isUnit_X_sub_C (1 : K) (hsq (X - C 1) ⟨1, by ring⟩)

theorem forged_not_sep_count {K : Type*} [Field K] :
    (infDatumK1 2 (X ^ 4 + 1 : K[X])).e * ((X - C 1) ^ 2 : K[X]).natDegree = 2 := by
  obtain ⟨he, -⟩ := infDatumK1_x4 (K := K)
  rw [he, natDegree_pow, natDegree_X_sub_C]

/-- **Forged: `z = y`** (`a = 1`, `b = 0`): at `u = 1` the honest branch has `ord x = −1` and
`ord(y·x⁻²) = 0`, so `ord y = −2 ≠ 0`; item 6 fails (from the honest specification, `spec_x4`). -/
theorem forged_z_y :
    ¬ ({ infDatumK1 2 (X ^ 4 + 1 : (AlgebraicClosure ℚ)[X]) with a := 1, b := 0 } :
      InfDatum (AlgebraicClosure ℚ)).Spec 2 (X ^ 4 + 1) := by
  rintro ⟨-, -, -, hpt⟩
  obtain ⟨he, ha, hb, hR⟩ := infDatumK1_x4 (K := AlgebraicClosure ℚ)
  have hr : (infDatumK1 2 (X ^ 4 + 1 : (AlgebraicClosure ℚ)[X])).R.IsRoot 1 := by
    rw [hR]; simp
  obtain ⟨-, -, -, hpt'⟩ := spec_x4
  obtain ⟨-, hX, hz, -⟩ := hpt' 1 hr
  obtain ⟨-, -, hz1, -⟩ := hpt 1 hr
  rw [ha, hb, he] at *
  generalize ((infDatumK1 2 (X ^ 4 + 1 : (AlgebraicClosure ℚ)[X])).br 1) = B at hX hz hz1
  simp only [pow_one, pow_zero, inv_one, mul_one] at hz1
  rw [pow_one] at hz
  have hinv : ((B.1 ^ 2)⁻¹).orderTop = ((2 : ℤ) : WithTop ℤ) := by
    have := Risch.GC.orderTop_zpow hX (-2)
    rw [zpow_neg, zpow_ofNat] at this
    rw [this]; norm_num
  have hm := HahnSeries.orderTop_mul B.2 ((B.1 ^ 2)⁻¹)
  rw [hz, hz1, hinv, zero_add] at hm
  exact absurd hm (by norm_num)

/-- The K1 producer on `y² = x³ + 1`: `g = 1 < n`, `e = 2`, `z = y²/x³`, `R = Y − 1` (one point). -/
theorem infDatumK1_x3n2 {K : Type*} [Field K] :
    (infDatumK1 2 (X ^ 3 + 1 : K[X])).e = 2 ∧ (infDatumK1 2 (X ^ 3 + 1 : K[X])).a = 2 ∧
      (infDatumK1 2 (X ^ 3 + 1 : K[X])).b = 3 ∧ (infDatumK1 2 (X ^ 3 + 1 : K[X])).R = X - 1 := by
  have hd : (X ^ 3 + 1 : K[X]).natDegree = 3 := by compute_degree!
  have hl : (X ^ 3 + 1 : K[X]).leadingCoeff = 1 := by
    rw [leadingCoeff, hd]; simp [coeff_one]
  simp only [infDatumK1, zExpK1, hd, hl, map_one]
  norm_num

/-- `powN 2` has no odd coefficients, so no series in its image has order `1`. -/
lemma orderTop_powN2_ne_one {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] (f : LaurentSeries K) :
    (Risch.Super.powN two_pos f).orderTop ≠ 1 := by
  intro h
  have h1 := HahnSeries.coeff_orderTop_ne (g := (1 : ℤ)) (by exact_mod_cast h)
  exact h1 (Risch.Super.powN_coeff_not_dvd _ _ (by decide))

/-- **Forged: not a uniformizer** (each branch reparametrized `s ↦ s²`, with `e = 2`, `R = Y − 1`: the
curve equation, `ord x = −e`, `z`'s value and the count `2·1 = 2` all hold, but every order is even): item
7 rejects it. -/
theorem forged_not_unif {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] :
    ¬ ({ a := 1, b := 2, e := 2, R := X - 1, br := (fun u =>
          (Risch.Super.powN two_pos ((infDatumK1 2 (X ^ 4 + 1 : K[X])).br u).1,
           Risch.Super.powN two_pos ((infDatumK1 2 (X ^ 4 + 1 : K[X])).br u).2)) } :
        InfDatum K).Spec 2 (X ^ 4 + 1) := by
  rintro ⟨-, -, -, hpt⟩
  obtain ⟨-, -, -, -, α, β, hu⟩ := hpt 1 (by simp)
  apply orderTop_powN2_ne_one ((((infDatumK1 2 (X ^ 4 + 1 : K[X])).br 1).2) ^ α *
    ((((infDatumK1 2 (X ^ 4 + 1 : K[X])).br 1).1) ^ β)⁻¹)
  simpa only [map_mul, map_pow, map_inv₀] using hu

/-- **Forged: a branch at the wrong point** (`br u` is the honest branch at `−u`): at `u = 1`, `z`'s value
is `−1` (item 6's value fails; from the honest specification). -/
theorem forged_swap :
    ¬ ({ infDatumK1 2 (X ^ 4 + 1 : (AlgebraicClosure ℚ)[X]) with
        br := fun u => (infDatumK1 2 (X ^ 4 + 1 : (AlgebraicClosure ℚ)[X])).br (-u) } :
      InfDatum (AlgebraicClosure ℚ)).Spec 2 (X ^ 4 + 1) := by
  rintro ⟨-, -, -, hpt⟩
  obtain ⟨-, -, -, hR⟩ := infDatumK1_x4 (K := AlgebraicClosure ℚ)
  have hr1 : (infDatumK1 2 (X ^ 4 + 1 : (AlgebraicClosure ℚ)[X])).R.IsRoot 1 := by rw [hR]; simp
  have hrm : (infDatumK1 2 (X ^ 4 + 1 : (AlgebraicClosure ℚ)[X])).R.IsRoot (-1) := by rw [hR]; simp
  obtain ⟨-, -, -, hpt'⟩ := spec_x4
  obtain ⟨-, -, -, hv, -⟩ := hpt' (-1) hrm
  obtain ⟨-, -, -, hv1, -⟩ := hpt 1 hr1
  have : (1 : AlgebraicClosure ℚ) = -1 := hv1.symm.trans hv
  have h2 : (2 : AlgebraicClosure ℚ) = 0 := by linear_combination this
  exact two_ne_zero h2

/-- **Forged: off the curve** (`y ↦ y + 1`; `z`'s order and value and the uniformizer survive, since
`x⁻²` has order `2`): the curve equation rejects it (else `2y + 1 = 0`, a constant, against `ord y = −2`). -/
theorem forged_off_curve :
    ¬ ({ infDatumK1 2 (X ^ 4 + 1 : (AlgebraicClosure ℚ)[X]) with
        br := fun u => (((infDatumK1 2 (X ^ 4 + 1 : (AlgebraicClosure ℚ)[X])).br u).1,
          ((infDatumK1 2 (X ^ 4 + 1 : (AlgebraicClosure ℚ)[X])).br u).2 + 1) } :
      InfDatum (AlgebraicClosure ℚ)).Spec 2 (X ^ 4 + 1) := by
  rintro ⟨-, -, -, hpt⟩
  obtain ⟨he, ha, hb, hR⟩ := infDatumK1_x4 (K := AlgebraicClosure ℚ)
  have hr : (infDatumK1 2 (X ^ 4 + 1 : (AlgebraicClosure ℚ)[X])).R.IsRoot 1 := by rw [hR]; simp
  obtain ⟨-, -, -, hpt'⟩ := spec_x4
  obtain ⟨hc, hX, hz, -⟩ := hpt' 1 hr
  obtain ⟨hc1, -⟩ := hpt 1 hr
  rw [ha, hb] at hz
  rw [he] at hX
  rw [pow_one] at hz
  change (((infDatumK1 2 (X ^ 4 + 1 : (AlgebraicClosure ℚ)[X])).br 1).2 + 1) ^ 2 =
    eval₂ HahnSeries.C (((infDatumK1 2 (X ^ 4 + 1 : (AlgebraicClosure ℚ)[X])).br 1).1) (X ^ 4 + 1) at hc1
  generalize ((infDatumK1 2 (X ^ 4 + 1 : (AlgebraicClosure ℚ)[X])).br 1) = B at hX hz hc hc1
  -- `ord y = −2`
  have hinv : ((B.1 ^ 2)⁻¹).orderTop = ((2 : ℤ) : WithTop ℤ) := by
    have := Risch.GC.orderTop_zpow hX (-2)
    rw [zpow_neg, zpow_ofNat] at this
    rw [this]; norm_num
  have hm := HahnSeries.orderTop_mul B.2 ((B.1 ^ 2)⁻¹)
  rw [hz, hinv] at hm
  have hY : B.2.orderTop = ((-2 : ℤ) : WithTop ℤ) := by
    have hne : B.2.orderTop ≠ ⊤ := by
      intro h; rw [h, WithTop.top_add] at hm; exact WithTop.zero_ne_top hm
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 hne
    rw [← hk] at hm ⊢
    have h0 : ((0 : ℤ) : WithTop ℤ) = ((k + 2 : ℤ) : WithTop ℤ) := by rw [WithTop.coe_add]; exact hm
    have := WithTop.coe_injective h0
    congr 1; omega
  -- `2y + 1 = 0`
  have h2 : (2 : LaurentSeries (AlgebraicClosure ℚ)) * B.2 + 1 = 0 := by
    have : (B.2 + 1) ^ 2 - B.2 ^ 2 = 2 * B.2 + 1 := by ring
    rw [← this, hc1, hc, sub_self]
  have hY' : B.2 = HahnSeries.C (Γ := ℤ) (-(1 / 2) : AlgebraicClosure ℚ) := by
    have h2' : (2 : LaurentSeries (AlgebraicClosure ℚ)) = HahnSeries.C (Γ := ℤ) (2 : AlgebraicClosure ℚ) := (map_ofNat (HahnSeries.C (Γ := ℤ) (R := AlgebraicClosure ℚ)) 2).symm
    rw [h2'] at h2
    have hC : HahnSeries.C (Γ := ℤ) (2 : AlgebraicClosure ℚ) * HahnSeries.C (Γ := ℤ) (1 / 2 : AlgebraicClosure ℚ) = 1 := by
      rw [← map_mul]; norm_num
    calc B.2 = HahnSeries.C (Γ := ℤ) (1 / 2 : AlgebraicClosure ℚ) * (HahnSeries.C (Γ := ℤ) (2 : AlgebraicClosure ℚ) * B.2 + 1) -
          HahnSeries.C (Γ := ℤ) (1 / 2 : AlgebraicClosure ℚ) := by
            rw [mul_add, ← mul_assoc, mul_comm (HahnSeries.C (Γ := ℤ) (1 / 2 : AlgebraicClosure ℚ)), hC]; ring
      _ = _ := by rw [h2, mul_zero, zero_sub, map_neg]
  rw [hY'] at hY
  have h0 : (HahnSeries.C (Γ := ℤ) (-(1 / 2) : AlgebraicClosure ℚ) : LaurentSeries (AlgebraicClosure ℚ)).orderTop = 0 :=
    by rw [HahnSeries.C_apply, HahnSeries.orderTop_single (by norm_num)]; rfl
  rw [h0] at hY
  exact absurd hY (by norm_num)

end S13Tests

end Risch.AlgC.M3D


namespace Risch.AlgC.M3D

open Polynomial Risch.JacK Risch.AlgC.M3 Valued

/-! ### M3-D35 / M3-S14's tests (§11f): honest controls, forged pairs, degenerate settings -/

section S14Tests

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- `rd` on integers. -/
lemma rd_intCast' (m : ℤ) : rd ((m : 𝕂)) = (m : 𝓀[𝕂]) := by
  rcases m with m | m
  · simpa using rd_natCast (p := p) m
  · rw [Int.cast_negSucc, Int.cast_negSucc, rd_neg (by exact_mod_cast norm_natCast_le (p := p) (m + 1))]
    push_cast
    rw [show ((m : 𝕂) + 1) = ((m + 1 : ℕ) : 𝕂) by push_cast; ring, rd_natCast]
    push_cast; ring

/-- Integer polynomials are integral and reduce coefficientwise. -/
lemma intPoly_intMap (P : ℤ[X]) : IntPoly (P.map (Int.castRingHom 𝕂)) := fun k => by
  rw [coeff_map, eq_intCast]
  rcases P.coeff k with m | m
  · simpa using norm_natCast_le (p := p) m
  · rw [Int.cast_negSucc, norm_neg]; exact_mod_cast norm_natCast_le (p := p) (m + 1)

lemma redP_intMap (P : ℤ[X]) : redP (P.map (Int.castRingHom 𝕂)) = P.map (Int.castRingHom 𝓀[𝕂]) := by
  ext k
  rw [coeff_redP, coeff_map, coeff_map, eq_intCast, eq_intCast, rd_intCast']

/-- The producer's discrete data on `y² = x⁴ + 1` (any field): `a = 1`, `b = 2`, `e = 1`, `R = Y² − 1`. -/
theorem data_x4 {K : Type*} [Field K] :
    (infDatumK1 2 (X ^ 4 + 1 : K[X])).a = 1 ∧ (infDatumK1 2 (X ^ 4 + 1 : K[X])).b = 2 ∧
      (infDatumK1 2 (X ^ 4 + 1 : K[X])).e = 1 ∧ (infDatumK1 2 (X ^ 4 + 1 : K[X])).R = X ^ 2 - 1 := by
  have hd : (X ^ 4 + 1 : K[X]).natDegree = 4 := by compute_degree!
  have hl : (X ^ 4 + 1 : K[X]).leadingCoeff = 1 := by rw [leadingCoeff, hd]; simp [coeff_one]
  simp only [infDatumK1, zExpK1, hd, hl, map_one]
  norm_num

/-- On `y³ = x³ + x + 1`: `a = 1`, `b = 1`, `e = 1`, `R = Y³ − 1`. -/
theorem data_x3 {K : Type*} [Field K] :
    (infDatumK1 3 (X ^ 3 + X + 1 : K[X])).a = 1 ∧ (infDatumK1 3 (X ^ 3 + X + 1 : K[X])).b = 1 ∧
      (infDatumK1 3 (X ^ 3 + X + 1 : K[X])).e = 1 ∧ (infDatumK1 3 (X ^ 3 + X + 1 : K[X])).R = X ^ 3 - 1 := by
  have hd : (X ^ 3 + X + 1 : K[X]).natDegree = 3 := by compute_degree!
  have hl : (X ^ 3 + X + 1 : K[X]).leadingCoeff = 1 := by rw [leadingCoeff, hd]; simp [coeff_one, coeff_X]
  simp only [infDatumK1, zExpK1, hd, hl, map_one]
  norm_num

/-- On `y² = x³ + 1` (`g = 1 < n`): `a = 2`, `b = 3`, `e = 2`, `R = Y − 1`. -/
theorem data_x3n2 {K : Type*} [Field K] :
    (infDatumK1 2 (X ^ 3 + 1 : K[X])).a = 2 ∧ (infDatumK1 2 (X ^ 3 + 1 : K[X])).b = 3 ∧
      (infDatumK1 2 (X ^ 3 + 1 : K[X])).e = 2 ∧ (infDatumK1 2 (X ^ 3 + 1 : K[X])).R = X - 1 := by
  have hd : (X ^ 3 + 1 : K[X]).natDegree = 3 := by compute_degree!
  have hl : (X ^ 3 + 1 : K[X]).leadingCoeff = 1 := by rw [leadingCoeff, hd]; simp [coeff_one]
  simp only [infDatumK1, zExpK1, hd, hl, map_one]
  norm_num

/-- The constant case (`F = 1`, `n = 2`; §11d): `a = 1`, `b = 0`, `e = 1`, `R = Y² − 1`. -/
theorem data_const {K : Type*} [Field K] :
    (infDatumK1 2 (1 : K[X])).a = 1 ∧ (infDatumK1 2 (1 : K[X])).b = 0 ∧
      (infDatumK1 2 (1 : K[X])).e = 1 ∧ (infDatumK1 2 (1 : K[X])).R = X ^ 2 - 1 := by
  simp only [infDatumK1, zExpK1, natDegree_one, leadingCoeff_one, map_one]
  norm_num

lemma map_X2_sub_one : ((X ^ 2 - 1 : ℤ[X]).map (Int.castRingHom 𝕂)) = (X ^ 2 - 1 : 𝕂[X]) := by simp
lemma map_X2_sub_one' : ((X ^ 2 - 1 : ℤ[X]).map (Int.castRingHom 𝓀[𝕂])) = (X ^ 2 - 1 : 𝓀[𝕂][X]) := by simp

/-- **Honest control, `y² = x⁴ + 1`** (computed, not from M3-S14): the producer over `𝕂` and over `𝓀[𝕂]`
are compatible. -/
theorem honest_x4 : (infDatumK1 2 (X ^ 4 + 1 : 𝕂[X])).RedCompat (infDatumK1 2 (X ^ 4 + 1 : 𝓀[𝕂][X])) := by
  obtain ⟨ha, hb, he, hR⟩ := data_x4 (K := 𝕂)
  obtain ⟨ha', hb', he', hR'⟩ := data_x4 (K := 𝓀[𝕂])
  refine ⟨ha'.trans ha.symm, hb'.trans hb.symm, he'.trans he.symm, ?_, ?_⟩
  · rw [hR, ← map_X2_sub_one]; exact intPoly_intMap _
  · rw [hR, hR', ← map_X2_sub_one, redP_intMap, map_X2_sub_one']

/-- … and `X⁴ + 1` is integral with unit leading coefficient and reduces to `X⁴ + 1`, so this is an
instance of M3-S14. -/
theorem honest_x4_red : redP (X ^ 4 + 1 : 𝕂[X]) = (X ^ 4 + 1 : 𝓀[𝕂][X]) := by
  have := redP_intMap (p := p) (X ^ 4 + 1 : ℤ[X]); simpa using this

/-- **Honest control, `y³ = x³ + x + 1`** (`g = 3`). -/
theorem honest_x3 : (infDatumK1 3 (X ^ 3 + X + 1 : 𝕂[X])).RedCompat (infDatumK1 3 (X ^ 3 + X + 1 : 𝓀[𝕂][X])) := by
  obtain ⟨ha, hb, he, hR⟩ := data_x3 (K := 𝕂)
  obtain ⟨ha', hb', he', hR'⟩ := data_x3 (K := 𝓀[𝕂])
  have h1 : ((X ^ 3 - 1 : ℤ[X]).map (Int.castRingHom 𝕂)) = (X ^ 3 - 1 : 𝕂[X]) := by simp
  have h2 : ((X ^ 3 - 1 : ℤ[X]).map (Int.castRingHom 𝓀[𝕂])) = (X ^ 3 - 1 : 𝓀[𝕂][X]) := by simp
  refine ⟨ha'.trans ha.symm, hb'.trans hb.symm, he'.trans he.symm, ?_, ?_⟩
  · rw [hR, ← h1]; exact intPoly_intMap _
  · rw [hR, hR', ← h1, redP_intMap, h2]

/-- **Honest control, `y² = x³ + 1`** (`e = 2`, one point at infinity). -/
theorem honest_x3n2 : (infDatumK1 2 (X ^ 3 + 1 : 𝕂[X])).RedCompat (infDatumK1 2 (X ^ 3 + 1 : 𝓀[𝕂][X])) := by
  obtain ⟨ha, hb, he, hR⟩ := data_x3n2 (K := 𝕂)
  obtain ⟨ha', hb', he', hR'⟩ := data_x3n2 (K := 𝓀[𝕂])
  have h1 : ((X - 1 : ℤ[X]).map (Int.castRingHom 𝕂)) = (X - 1 : 𝕂[X]) := by simp
  have h2 : ((X - 1 : ℤ[X]).map (Int.castRingHom 𝓀[𝕂])) = (X - 1 : 𝓀[𝕂][X]) := by simp
  refine ⟨ha'.trans ha.symm, hb'.trans hb.symm, he'.trans he.symm, ?_, ?_⟩
  · rw [hR, ← h1]; exact intPoly_intMap _
  · rw [hR, hR', ← h1, redP_intMap, h2]

/-- **Degenerate: the constant case** (`F = 1`) is compatible too. -/
theorem honest_const : (infDatumK1 2 (1 : 𝕂[X])).RedCompat (infDatumK1 2 (1 : 𝓀[𝕂][X])) := by
  obtain ⟨ha, hb, he, hR⟩ := data_const (K := 𝕂)
  obtain ⟨ha', hb', he', hR'⟩ := data_const (K := 𝓀[𝕂])
  refine ⟨ha'.trans ha.symm, hb'.trans hb.symm, he'.trans he.symm, ?_, ?_⟩
  · rw [hR, ← map_X2_sub_one]; exact intPoly_intMap _
  · rw [hR, hR', ← map_X2_sub_one, redP_intMap, map_X2_sub_one']

/-- **Forged: `R` not the reduction** (`R̄ = Y² + 1` against `Y² − 1`, `p ≠ 2`): rejected. -/
theorem forged_R_unreduced (hp2 : p ≠ 2) :
    ¬ (infDatumK1 2 (X ^ 4 + 1 : 𝕂[X])).RedCompat
      ({ infDatumK1 2 (X ^ 4 + 1 : 𝓀[𝕂][X]) with R := X ^ 2 + 1 } : InfDatum 𝓀[𝕂]) := by
  rintro ⟨-, -, -, -, h⟩
  obtain ⟨-, -, -, hR⟩ := data_x4 (K := 𝕂)
  rw [hR, ← map_X2_sub_one, redP_intMap, map_X2_sub_one'] at h
  have h0 := congrArg (fun q : 𝓀[𝕂][X] => q.coeff 0) h
  simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_one] at h0
  norm_num at h0
  have h2 : ((2 : ℕ) : 𝓀[𝕂]) = 0 := by push_cast; linear_combination -h0
  rw [CharP.cast_eq_zero_iff 𝓀[𝕂] p] at h2
  exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 h2)

/-- **Forged: `e` off by one** on the reduced side: rejected. -/
theorem forged_e_off :
    ¬ (infDatumK1 2 (X ^ 4 + 1 : 𝕂[X])).RedCompat
      ({ infDatumK1 2 (X ^ 4 + 1 : 𝓀[𝕂][X]) with e := 2 } : InfDatum 𝓀[𝕂]) := by
  rintro ⟨-, -, h, -⟩
  obtain ⟨-, -, he, -⟩ := data_x4 (K := 𝕂)
  change 2 = _ at h; rw [he] at h; exact absurd h (by norm_num)

/-- **Forged: `z`'s exponents swapped** on the reduced side (`z̄ = y²/x`): rejected. -/
theorem forged_ab_swap :
    ¬ (infDatumK1 2 (X ^ 4 + 1 : 𝕂[X])).RedCompat
      ({ infDatumK1 2 (X ^ 4 + 1 : 𝓀[𝕂][X]) with a := 2, b := 1 } : InfDatum 𝓀[𝕂]) := by
  rintro ⟨h, -⟩
  obtain ⟨ha, -⟩ := data_x4 (K := 𝕂)
  change 2 = _ at h; rw [ha] at h; exact absurd h (by norm_num)

/-- **Forged: `a` alone off** on the reduced side (`z̄ = y²/x²`): rejected. -/
theorem forged_a_off :
    ¬ (infDatumK1 2 (X ^ 4 + 1 : 𝕂[X])).RedCompat
      ({ infDatumK1 2 (X ^ 4 + 1 : 𝓀[𝕂][X]) with a := 2 } : InfDatum 𝓀[𝕂]) := by
  rintro ⟨h, -⟩
  obtain ⟨ha, -⟩ := data_x4 (K := 𝕂)
  change 2 = _ at h; rw [ha] at h; exact absurd h (by norm_num)

/-- **Forged: `b` alone off** (`z̄ = y/x`): rejected. -/
theorem forged_b_off :
    ¬ (infDatumK1 2 (X ^ 4 + 1 : 𝕂[X])).RedCompat
      ({ infDatumK1 2 (X ^ 4 + 1 : 𝓀[𝕂][X]) with b := 1 } : InfDatum 𝓀[𝕂]) := by
  rintro ⟨-, h, -⟩
  obtain ⟨-, hb, -⟩ := data_x4 (K := 𝕂)
  change 1 = _ at h; rw [hb] at h; exact absurd h (by norm_num)

/-- **Forged (adversarial): a non-integral `R`** over `𝕂` (`Y² − p⁻¹`; the exponents and `e` match, so only
integrality rejects it). -/
theorem forged_nonint :
    ¬ ({ infDatumK1 2 (X ^ 4 + 1 : 𝕂[X]) with R := X ^ 2 - C ((p : 𝕂)⁻¹) } : InfDatum 𝕂).RedCompat
      (infDatumK1 2 (X ^ 4 + 1 : 𝓀[𝕂][X])) := by
  rintro ⟨-, -, -, hI, -⟩
  have h := hI 0
  change ‖(X ^ 2 - C ((p : 𝕂)⁻¹) : 𝕂[X]).coeff 0‖ ≤ 1 at h
  simp only [coeff_sub, coeff_X_pow, coeff_C_zero] at h
  norm_num at h
  have hp : ‖(p : 𝕂)‖ = (p : ℝ)⁻¹ := by
    rw [show ((p : ℕ) : 𝕂) = algebraMap ℚ_[p] 𝕂 (p : ℚ_[p]) by simp, norm_algebraMap', Padic.norm_p]
  rw [hp, inv_inv] at h
  have : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  linarith

/-- **Degenerate witness: both `R = 0`.** `RedCompat` alone accepts it (nothing in M3-D35 bounds `R`)… -/
theorem redCompat_zero_R :
    ({ infDatumK1 2 (X ^ 4 + 1 : 𝕂[X]) with R := 0 } : InfDatum 𝕂).RedCompat
      ({ infDatumK1 2 (X ^ 4 + 1 : 𝓀[𝕂][X]) with R := 0 } : InfDatum 𝓀[𝕂]) := by
  obtain ⟨ha, hb, he, -⟩ := data_x4 (K := 𝕂)
  obtain ⟨ha', hb', he', -⟩ := data_x4 (K := 𝓀[𝕂])
  refine ⟨ha'.trans ha.symm, hb'.trans hb.symm, he'.trans he.symm, fun k => by simp, ?_⟩
  ext k; change (redP (0 : 𝕂[X])).coeff k = 0; rw [coeff_redP]; simpa using rd_natCast (p := p) 0

/-- … and the contract's other half, M3-S13 on each side, rejects it (the count `e·deg R = n`). -/
theorem spec_rejects_zero_R {K : Type*} [Field K] :
    ¬ ({ infDatumK1 2 (X ^ 4 + 1 : K[X]) with R := 0 } : InfDatum K).Spec 2 (X ^ 4 + 1) := by
  rintro ⟨-, -, hc, -⟩
  change _ * (0 : K[X]).natDegree = 2 at hc
  simp at hc

/-- **The leading-coefficient hypothesis is load-bearing:** at `F = p·x⁴ + 1` (integral, `lc` not a unit),
`F̄ = 1` and the producer at `F̄` has `b = 0` against `b = 2`: M3-S14's conclusion fails. -/
theorem lc_hyp_needed :
    ¬ (infDatumK1 2 (C (p : 𝕂) * X ^ 4 + 1)).RedCompat (infDatumK1 2 (redP (C (p : 𝕂) * X ^ 4 + 1))) := by
  rintro ⟨-, hb, -⟩
  have hp0 : (p : 𝕂) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hd : (C (p : 𝕂) * X ^ 4 + 1).natDegree = 4 := by
    compute_degree!; exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hred : redP (C (p : 𝕂) * X ^ 4 + 1) = 1 := by
    have h1 : (C (p : 𝕂) * X ^ 4 + 1) = (C (p : ℤ) * X ^ 4 + 1 : ℤ[X]).map (Int.castRingHom 𝕂) := by simp
    have h2 : (C (p : ℤ) * X ^ 4 + 1 : ℤ[X]).map (Int.castRingHom 𝓀[𝕂]) = 1 := by simp
    rw [h1, redP_intMap, h2]
  rw [hred] at hb
  simp only [infDatumK1, zExpK1, natDegree_one, hd] at hb
  norm_num at hb

end S14Tests

end Risch.AlgC.M3D

namespace Risch.AlgC.M3D

open Polynomial Risch.AlgC.M3

/-! ### M3-S13n's tests (§11g; lead 2026-12-04): honest controls, and forged branches that pass M3-S13 -/

section S13nTests

/-- Rescaling every branch (`s ↦ c·s`) keeps M3-S13. -/
theorem spec_lres {K : Type*} [Field K] (n : ℕ) (F : K[X]) (D : InfDatum K) (c : K) (hc : c ≠ 0)
    (h : D.Spec n F) :
    ({ D with br := fun u => (lres c hc (D.br u).1, lres c hc (D.br u).2) } : InfDatum K).Spec n F := by
  obtain ⟨he, hs, hcnt, hpt⟩ := h
  refine ⟨he, hs, hcnt, fun u hu => ?_⟩
  obtain ⟨hcur, hX, hz, hzv, α, β, hun⟩ := hpt u hu
  have hC : ∀ x : LaurentSeries K, lres c hc (F.eval₂ (HahnSeries.C : K →+* LaurentSeries K) x) =
      F.eval₂ (HahnSeries.C : K →+* LaurentSeries K) (lres c hc x) := fun x => by
    rw [Polynomial.hom_eval₂]
    congr 1
    ext a
    simp only [RingHom.comp_apply, lres_C]
  refine ⟨?_, ?_, ?_, ?_, α, β, ?_⟩
  · show (lres c hc (D.br u).2) ^ n = F.eval₂ _ (lres c hc (D.br u).1)
    rw [← map_pow, hcur, hC]
  · show (lres c hc (D.br u).1).orderTop = _
    rw [orderTop_lres]; exact hX
  · show ((lres c hc (D.br u).2) ^ D.a * ((lres c hc (D.br u).1) ^ D.b)⁻¹).orderTop = 0
    rw [← map_pow, ← map_pow, ← map_inv₀, ← map_mul, orderTop_lres]; exact hz
  · show ((lres c hc (D.br u).2) ^ D.a * ((lres c hc (D.br u).1) ^ D.b)⁻¹).coeff 0 = u
    rw [← map_pow, ← map_pow, ← map_inv₀, ← map_mul, lres_coeff_zero]; exact hzv
  · show ((lres c hc (D.br u).2) ^ α * ((lres c hc (D.br u).1) ^ β)⁻¹).orderTop = 1
    rw [← map_pow, ← map_pow, ← map_inv₀, ← map_mul, orderTop_lres]; exact hun

/-- **Honest controls**: K1's producer is normalized on `y² = x⁴ + 1` and `y² = x³ + 1` (by M3-S13nK1),
and its branch there is exactly `s^{−e}` (`e = 1`, `e = 2`). -/
theorem normal_x4 {K : Type*} [Field K] : (infDatumK1 2 (X ^ 4 + 1 : K[X])).Normal := infDatumK1_normal _ _

theorem normal_x3n2 {K : Type*} [Field K] : (infDatumK1 2 (X ^ 3 + 1 : K[X])).Normal := infDatumK1_normal _ _

theorem branch_x4 {K : Type*} [Field K] (u : K) :
    ((infDatumK1 2 (X ^ 4 + 1 : K[X])).br u).1 = HahnSeries.single (-1) 1 := by
  obtain ⟨-, -, he, -⟩ := data_x4 (K := K)
  show HahnSeries.single (-(((infDatumK1 2 (X ^ 4 + 1 : K[X])).e : ℕ) : ℤ)) 1 = _
  rw [he]; rfl

theorem branch_x3n2 {K : Type*} [Field K] (u : K) :
    ((infDatumK1 2 (X ^ 3 + 1 : K[X])).br u).1 = HahnSeries.single (-2) 1 := by
  obtain ⟨-, -, he, -⟩ := data_x3n2 (K := K)
  show HahnSeries.single (-(((infDatumK1 2 (X ^ 3 + 1 : K[X])).e : ℕ) : ℤ)) 1 = _
  rw [he]; rfl

theorem spec_x3n2 : (infDatumK1 2 (X ^ 3 + 1 : (AlgebraicClosure ℚ)[X])).Spec 2 (X ^ 3 + 1) := by
  have hd : (X ^ 3 + 1 : (AlgebraicClosure ℚ)[X]).natDegree = 3 := by compute_degree!
  exact infDatumK1_spec _ _ (by norm_num) (fun h => by rw [h, natDegree_zero] at hd; norm_num at hd)

/-- **Forged, `y² = x⁴ + 1`: every branch rescaled by `s ↦ 2s`**, so `x = ½·s^{−1}` (`λ = ½ ≠ 1`). It passes
M3-S13 (`spec_lres`)… -/
theorem forged_scaled_x4_spec :
    ({ infDatumK1 2 (X ^ 4 + 1 : (AlgebraicClosure ℚ)[X]) with
        br := fun u => (lres 2 two_ne_zero ((infDatumK1 2 (X ^ 4 + 1 : (AlgebraicClosure ℚ)[X])).br u).1,
          lres 2 two_ne_zero ((infDatumK1 2 (X ^ 4 + 1 : (AlgebraicClosure ℚ)[X])).br u).2) } :
      InfDatum (AlgebraicClosure ℚ)).Spec 2 (X ^ 4 + 1) :=
  spec_lres _ _ _ 2 two_ne_zero spec_x4

/-- … and M3-S13n rejects it (at the point `u = 1`). -/
theorem forged_scaled_x4_normal :
    ¬ ({ infDatumK1 2 (X ^ 4 + 1 : (AlgebraicClosure ℚ)[X]) with
        br := fun u => (lres 2 two_ne_zero ((infDatumK1 2 (X ^ 4 + 1 : (AlgebraicClosure ℚ)[X])).br u).1,
          lres 2 two_ne_zero ((infDatumK1 2 (X ^ 4 + 1 : (AlgebraicClosure ℚ)[X])).br u).2) } :
      InfDatum (AlgebraicClosure ℚ)).Normal := by
  intro h
  obtain ⟨-, -, he, hR⟩ := data_x4 (K := AlgebraicClosure ℚ)
  have h1 := h 1 (by show (infDatumK1 2 (X ^ 4 + 1 : (AlgebraicClosure ℚ)[X])).R.IsRoot 1; rw [hR]; simp)
  change lres 2 two_ne_zero ((infDatumK1 2 (X ^ 4 + 1 : (AlgebraicClosure ℚ)[X])).br 1).1 =
    HahnSeries.single (-((infDatumK1 2 (X ^ 4 + 1 : (AlgebraicClosure ℚ)[X])).e : ℤ)) 1 at h1
  rw [branch_x4, lres_single, he] at h1
  have h2 := congrArg (fun f : LaurentSeries (AlgebraicClosure ℚ) => f.coeff (-1)) h1
  simp only [HahnSeries.coeff_single_same, Nat.cast_one] at h2
  norm_num at h2

/-- **Forged, `y² = x³ + 1` (`e = 2`), the same rescaling**: `x = ¼·s^{−2}`. It passes M3-S13… -/
theorem forged_scaled_x3n2_spec :
    ({ infDatumK1 2 (X ^ 3 + 1 : (AlgebraicClosure ℚ)[X]) with
        br := fun u => (lres 2 two_ne_zero ((infDatumK1 2 (X ^ 3 + 1 : (AlgebraicClosure ℚ)[X])).br u).1,
          lres 2 two_ne_zero ((infDatumK1 2 (X ^ 3 + 1 : (AlgebraicClosure ℚ)[X])).br u).2) } :
      InfDatum (AlgebraicClosure ℚ)).Spec 2 (X ^ 3 + 1) :=
  spec_lres _ _ _ 2 two_ne_zero spec_x3n2

/-- … and M3-S13n rejects it. -/
theorem forged_scaled_x3n2_normal :
    ¬ ({ infDatumK1 2 (X ^ 3 + 1 : (AlgebraicClosure ℚ)[X]) with
        br := fun u => (lres 2 two_ne_zero ((infDatumK1 2 (X ^ 3 + 1 : (AlgebraicClosure ℚ)[X])).br u).1,
          lres 2 two_ne_zero ((infDatumK1 2 (X ^ 3 + 1 : (AlgebraicClosure ℚ)[X])).br u).2) } :
      InfDatum (AlgebraicClosure ℚ)).Normal := by
  intro h
  obtain ⟨-, -, he, hR⟩ := data_x3n2 (K := AlgebraicClosure ℚ)
  have h1 := h 1 (by show (infDatumK1 2 (X ^ 3 + 1 : (AlgebraicClosure ℚ)[X])).R.IsRoot 1; rw [hR]; simp)
  change lres 2 two_ne_zero ((infDatumK1 2 (X ^ 3 + 1 : (AlgebraicClosure ℚ)[X])).br 1).1 =
    HahnSeries.single (-((infDatumK1 2 (X ^ 3 + 1 : (AlgebraicClosure ℚ)[X])).e : ℤ)) 1 at h1
  rw [branch_x3n2, lres_single, he] at h1
  have h2 := congrArg (fun f : LaurentSeries (AlgebraicClosure ℚ) => f.coeff (-2)) h1
  simp only [HahnSeries.coeff_single_same, Nat.cast_ofNat] at h2
  norm_num at h2

end S13nTests

end Risch.AlgC.M3D
