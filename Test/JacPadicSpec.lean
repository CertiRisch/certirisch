import Risch

-- ADR 0023 stage J1–J4: controls ported from the spike (`spike/jacobian` `1791087`, `lean/TinyAbel/SpecTests.lean`).

/-!
# Controls for the specialization lemma (`spec_lift`)

Each control satisfies every field of `SpecHyp` but one, and the conclusion fails, so no field can
be dropped. One positive control satisfies every field, with `B ≠ 0`.

| control | `p` | `f` | `Y` | `e` | `A` | `B` | failing field |
|---|---|---|---|---|---|---|---|
| `c∞` | 3 | `X + 1` | 1 | 0 | `X` | 0 | `hinf` (`φ₀` has a pole at `∞`) |
| `cι` | 3 | `X + 1` | 1 | 1 | `X + 1` | `-1` | `hι` (a zero leaks into `ιU`) |
| `cev` | 3 | `X² + 1` | 1 | 0 | `X` | 1 | `f_odd` (even degree: `y - x` is a unit) |
| `c2` | 2 | `X` | 1 | 1 | `X + 1` | 1 | `p_odd` |
| `cW` | 3 | `X` | `X` | 1 | `X` | 1 | `Y_unit` (Weierstrass base point) |
| `pos` | 3 | `X + 1` | 1 | 1 | `X + 3` | 3 | none: conclusion holds |
-/

open Polynomial Risch.Jac.Padic

local notation "red3" => (PadicInt.toZMod : ℤ_[3] →+* ZMod 3)

lemma not_p_mul_coeff {p : ℕ} [Fact p.Prime] {Q : ℤ_[p][X]} {n : ℕ} (h : ‖Q.coeff n‖ = 1) :
    ¬ ∃ Q₁ : ℤ_[p][X], Q = C (p : ℤ_[p]) * Q₁ := by
  rintro ⟨Q₁, rfl⟩
  rw [coeff_C_mul, norm_mul, PadicInt.norm_p] at h
  have h1 := PadicInt.norm_le_one (Q₁.coeff n)
  have h2 : ((p : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have h3 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) p))
  linarith

lemma three_mem : (3 : ℤ_[3]) ∈ Ip 3 := Ideal.subset_span (by simp)

lemma dist_X3 : Dist (X : ℤ_[3][X]) := by simpa using dist_X_sub_C (p := 3) (a := 0) (zero_mem _)

lemma red_one_ne {p : ℕ} [Fact p.Prime] :
    (PadicInt.toZMod : ℤ_[p] →+* ZMod p) (PowerSeries.constantCoeff (1 : PowerSeries ℤ_[p])) ≠ 0 := by
  simp

lemma f_odd_X_add_one : Odd ((X + 1 : ℤ_[3][X]).map red3).natDegree := by
  rw [Polynomial.map_add, map_X, Polynomial.map_one, ← C_1, natDegree_X_add_C]; exact odd_one

/-! ### `c∞`: drop `hinf` -/

lemma cinf_fields :
    (∃ Z : ℤ_[3][X], ∃ u : PowerSeries ℤ_[3], Dist Z ∧ Z.natDegree = 0 ∧
      ((X : ℤ_[3][X]) : PowerSeries ℤ_[3]) + ((0 : ℤ_[3][X]) : PowerSeries ℤ_[3]) * 1 = Z * u) ∧
    (∃ Z : ℤ_[3][X], ∃ u : PowerSeries ℤ_[3], Dist Z ∧ Z.natDegree = 0 ∧
      ((X : ℤ_[3][X]) : PowerSeries ℤ_[3]) - ((0 : ℤ_[3][X]) : PowerSeries ℤ_[3]) * 1 = Z * u) ∧
    ¬ ((X : ℤ_[3][X]) ^ 2 - 0 ^ 2 * (X + 1)).natDegree ≤ 2 * 0 :=
  ⟨⟨1, ((X : ℤ_[3][X]) : PowerSeries ℤ_[3]), dist_one, natDegree_one, by simp⟩,
    ⟨1, ((X : ℤ_[3][X]) : PowerSeries ℤ_[3]), dist_one, natDegree_one, by simp⟩,
    by simp⟩

lemma cinf_concl_fails :
    ¬ ∃ A₁ : ℤ_[3][X], (X : ℤ_[3][X]) = C ((X : ℤ_[3][X]).coeff 0) * X ^ 0 + C ((3 : ℕ) : ℤ_[3]) * A₁ := by
  rintro ⟨A₁, h⟩
  exact not_p_mul_coeff (Q := X) (n := 1) (by simp) ⟨A₁, by simpa using h⟩

/-! ### `cι`: drop `hι` -/

lemma cι_fields :
    (∃ Z : ℤ_[3][X], ∃ u : PowerSeries ℤ_[3], Dist Z ∧ Z.natDegree = 1 ∧
      ((X + 1 : ℤ_[3][X]) : PowerSeries ℤ_[3]) + ((-1 : ℤ_[3][X]) : PowerSeries ℤ_[3]) * 1 = Z * u) ∧
    ((X + 1 : ℤ_[3][X]) ^ 2 - (-1) ^ 2 * (X + 1)).natDegree ≤ 2 * 1 := by
  refine ⟨⟨X, 1, dist_X3, natDegree_X, by simp⟩, ?_⟩
  compute_degree

lemma cι_hι_fails :
    ¬ PowerSeries.X ^ 1 ∣ PowerSeries.map red3
      (((X + 1 : ℤ_[3][X]) : PowerSeries ℤ_[3]) - ((-1 : ℤ_[3][X]) : PowerSeries ℤ_[3]) * 1) := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro h
  have := h 0 (by norm_num)
  simp at this
  revert this; decide

lemma cι_concl_fails : ¬ ∃ B₁ : ℤ_[3][X], (-1 : ℤ_[3][X]) = C ((3 : ℕ) : ℤ_[3]) * B₁ :=
  not_p_mul_coeff (n := 0) (by simp)

/-! ### `cev`: drop `f_odd` (even degree) -/

lemma cev_fields :
    ¬ Odd ((X ^ 2 + 1 : ℤ_[3][X]).map red3).natDegree ∧
    ((X : ℤ_[3][X]) ^ 2 - 1 ^ 2 * (X ^ 2 + 1)).natDegree ≤ 2 * 0 := by
  constructor
  · rw [Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_one]
    rw [← C_1, natDegree_X_pow_add_C]; decide
  · rw [show (X : ℤ_[3][X]) ^ 2 - 1 ^ 2 * (X ^ 2 + 1) = -1 by ring]; simp

lemma cev_concl_fails : ¬ ∃ B₁ : ℤ_[3][X], (1 : ℤ_[3][X]) = C ((3 : ℕ) : ℤ_[3]) * B₁ :=
  not_p_mul_coeff (n := 0) (by simp)

/-! ### `c2`: drop `p_odd` -/

lemma c2_fields :
    Odd ((X : ℤ_[2][X]).map (PadicInt.toZMod : ℤ_[2] →+* ZMod 2)).natDegree ∧
    (∃ Z : ℤ_[2][X], ∃ u : PowerSeries ℤ_[2], Dist Z ∧ Z.natDegree = 1 ∧
      ((X + 1 : ℤ_[2][X]) : PowerSeries ℤ_[2]) + ((1 : ℤ_[2][X]) : PowerSeries ℤ_[2]) * 1 = Z * u) ∧
    (∃ Z : ℤ_[2][X], ∃ u : PowerSeries ℤ_[2], Dist Z ∧ Z.natDegree = 1 ∧
      ((X + 1 : ℤ_[2][X]) : PowerSeries ℤ_[2]) - ((1 : ℤ_[2][X]) : PowerSeries ℤ_[2]) * 1 = Z * u) ∧
    ((X + 1 : ℤ_[2][X]) ^ 2 - 1 ^ 2 * X).natDegree ≤ 2 * 1 := by
  refine ⟨by rw [map_X, natDegree_X]; exact odd_one, ⟨X - C (-2), 1, dist_X_sub_C ?_,
    natDegree_X_sub_C _, ?_⟩, ⟨X, 1, by simpa using dist_X_sub_C (p := 2) (a := 0) (zero_mem _),
    natDegree_X, by simp⟩, by compute_degree⟩
  · exact neg_mem (Ideal.subset_span (by simp))
  · rw [mul_one, mul_one, ← Polynomial.coe_add]
    congr 1
    rw [map_neg, sub_neg_eq_add, show (C (2 : ℤ_[2])) = 2 from map_ofNat C 2]; ring

lemma c2_concl_fails : ¬ ∃ B₁ : ℤ_[2][X], (1 : ℤ_[2][X]) = C ((2 : ℕ) : ℤ_[2]) * B₁ :=
  not_p_mul_coeff (n := 0) (by simp)

/-! ### `cW`: drop `Y_unit` (Weierstrass base point) -/

lemma cW_fields :
    (∃ Z : ℤ_[3][X], ∃ u : PowerSeries ℤ_[3], Dist Z ∧ Z.natDegree = 1 ∧
      (↑(X : ℤ_[3][X]) : PowerSeries ℤ_[3]) + (↑(1 : ℤ_[3][X]) : PowerSeries ℤ_[3]) * PowerSeries.X =
        (Z : PowerSeries ℤ_[3]) * u) ∧
    (∃ Z : ℤ_[3][X], ∃ u : PowerSeries ℤ_[3], Dist Z ∧ Z.natDegree = 1 ∧
      (↑(X : ℤ_[3][X]) : PowerSeries ℤ_[3]) - (↑(1 : ℤ_[3][X]) : PowerSeries ℤ_[3]) * PowerSeries.X =
        (Z : PowerSeries ℤ_[3]) * u) ∧
    ((X : ℤ_[3][X]) ^ 2 - 1 ^ 2 * X).natDegree ≤ 2 * 1 ∧
    red3 (PowerSeries.constantCoeff (PowerSeries.X : PowerSeries ℤ_[3])) = 0 := by
  refine ⟨⟨X, 2, dist_X3, natDegree_X, ?_⟩, ⟨X, 0, dist_X3, natDegree_X, by simp⟩,
    by compute_degree, by simp⟩
  simp only [Polynomial.coe_X, Polynomial.coe_one, one_mul]; ring

lemma cW_concl_fails : ¬ ∃ B₁ : ℤ_[3][X], (1 : ℤ_[3][X]) = C ((3 : ℕ) : ℤ_[3]) * B₁ :=
  not_p_mul_coeff (n := 0) (by simp)

/-! ### Positive control: every field holds, `B = 3 ≠ 0` -/

lemma pos_hyp : SpecHyp (p := 3) (X + 1) (X + C 3) (C 3) 1 1 where
  p_odd := by norm_num
  f_odd := f_odd_X_add_one
  Y_unit := red_one_ne
  hU := ⟨X - C (-6), 1, dist_X_sub_C (neg_mem (Ideal.mem_span_singleton.2 ⟨2, by norm_num⟩)),
    natDegree_X_sub_C _, by
      simp only [Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C, Polynomial.coe_sub,
        map_neg, mul_one, sub_neg_eq_add]
      rw [add_assoc, ← map_add]; norm_num⟩
  hι := ⟨X, 1, dist_X3, natDegree_X, by
      simp only [Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C, mul_one,
        add_sub_cancel_right]⟩
  hinf := by compute_degree

theorem pos_concl : (∃ B₁ : ℤ_[3][X], C (3 : ℤ_[3]) = C ((3 : ℕ) : ℤ_[3]) * B₁) ∧
    ∃ A₁ : ℤ_[3][X], X + C 3 = C ((X + C (3 : ℤ_[3])).coeff 1) * X ^ 1 + C ((3 : ℕ) : ℤ_[3]) * A₁ :=
  spec_lift pos_hyp

#print axioms spec_lift
#print axioms spec_disc
#print axioms tiny_abel_of_spec
#print axioms pos_hyp
