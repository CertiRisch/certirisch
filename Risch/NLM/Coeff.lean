import Risch.NLM.Realize

/-!
# ADR 0028 stage X4a (part 1): the coefficient formula for `Dη` (re-review L-2′)

Laurent sums `lsum f A B = Σ_{m ∈ [A, B]} f(m)·tᵐ` in `ℚ(x)(t)` (`Lvl 1`). Through the injective
`Lvl 1 → RatFunc (Lvl 0)` (`toR1`), after multiplying by `t^K`, they are polynomials, so their
coefficients are unique (`lsum_inj`). A Laurent `F` (`IsLaurentB`) is the Laurent sum of its own
`coeffAt` (`laurent_repr`), and any Laurent sum equal to it has those coefficients
(`coeffAt_of_eq_lsum`). **The coefficient formula** (`Dη_lsum`; Bronstein SI-I Lemma 3.4.2's
computation, p.91): `Dη(Σ v_m tᵐ) = Σ (v_m′ + mα·v_m + (m − n)β·v_{m−n}) tᵐ`.
-/

namespace Risch.NLM.Core

open Risch Risch.Build CompPoly Polynomial
open scoped Differential

/-! ## Laurent sums in `ℚ(x)(t)` -/

/-- `Σ_{m ∈ [A, B]} f(m)·tᵐ` in `Lvl 1`. -/
noncomputable def lsum (f : ℤ → Lvl 0) (A B : ℤ) : Lvl 1 :=
  ∑ m ∈ Finset.Icc A B, Lvl.up (f m) * (Lvl.t 0 : Lvl 1) ^ m

/-- `Lvl 1 → RatFunc (Lvl 0)`. -/
noncomputable abbrev toR1 : Lvl 1 →+* RatFunc (Lvl 0) := Frac.toRFHom

lemma toR1_injective : Function.Injective toR1 := Frac.toRFHom_injective

@[simp] lemma toR1_up (c : Lvl 0) : toR1 (Lvl.up c) = RatFunc.C c := Frac.toRF_C c

@[simp] lemma toR1_t : toR1 (Lvl.t 0) = RatFunc.X := Frac.toRF_X

lemma toR1_lsum (f : ℤ → Lvl 0) (A B : ℤ) :
    toR1 (lsum f A B) = ∑ m ∈ Finset.Icc A B, RatFunc.C (f m) * RatFunc.X ^ m := by
  simp [lsum, map_sum, map_zpow₀]

/-- A Laurent sum shifted into the polynomials. -/
noncomputable def lpoly (f : ℤ → Lvl 0) (A B : ℤ) (K : ℕ) : (Lvl 0)[X] :=
  ∑ m ∈ Finset.Icc A B, monomial (m + K).toNat (f m)

lemma toR1_lsum_mul (f : ℤ → Lvl 0) (A B : ℤ) (K : ℕ) (hK : -A ≤ K) :
    toR1 (lsum f A B) * RatFunc.X ^ (K : ℤ) =
      algebraMap (Lvl 0)[X] (RatFunc (Lvl 0)) (lpoly f A B K) := by
  rw [toR1_lsum, Finset.sum_mul, lpoly, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm0 : 0 ≤ m + K := by have := (Finset.mem_Icc.mp hm).1; omega
  have hj : (((m + K).toNat : ℕ) : ℤ) = m + K := Int.toNat_of_nonneg hm0
  rw [mul_assoc, ← zpow_add₀ RatFunc.X_ne_zero, ← hj, zpow_natCast, ← C_mul_X_pow_eq_monomial,
    map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, Int.toNat_natCast]

lemma lpoly_coeff (f : ℤ → Lvl 0) (A B : ℤ) (K : ℕ) (hK : -A ≤ K) {m : ℤ}
    (hm : m ∈ Finset.Icc A B) : (lpoly f A B K).coeff (m + K).toNat = f m := by
  rw [lpoly, finsetSum_coeff]
  rw [Finset.sum_eq_single m]
  · rw [coeff_monomial, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
  · intro b hb hbm
    rw [coeff_monomial, ite_eq_right_iff]
    intro h
    have h1 := (Finset.mem_Icc.mp hb).1
    have h2 := (Finset.mem_Icc.mp hm).1
    exact absurd (by omega) hbm
  · intro h; exact absurd hm h

/-- **Uniqueness of coefficients.** A Laurent sum that vanishes has zero coefficients. -/
lemma lsum_eq_zero {f : ℤ → Lvl 0} {A B : ℤ} (h : lsum f A B = 0) :
    ∀ m ∈ Finset.Icc A B, f m = 0 := by
  intro m hm
  set K : ℕ := (-A).toNat
  have hK : -A ≤ K := Int.self_le_toNat _
  have h1 := toR1_lsum_mul f A B K hK
  rw [h, map_zero, zero_mul] at h1
  have h2 : lpoly f A B K = 0 :=
    RatFunc.algebraMap_injective _ (by rw [← h1, map_zero])
  rw [← lpoly_coeff f A B K hK hm, h2, coeff_zero]

lemma lsum_sub (f g : ℤ → Lvl 0) (A B : ℤ) :
    lsum f A B - lsum g A B = lsum (fun m => f m - g m) A B := by
  simp only [lsum, ← Finset.sum_sub_distrib, map_sub, sub_mul]

lemma lsum_add (f g : ℤ → Lvl 0) (A B : ℤ) :
    lsum f A B + lsum g A B = lsum (fun m => f m + g m) A B := by
  simp only [lsum, ← Finset.sum_add_distrib, map_add, add_mul]

/-- Widening the range by zeros. -/
lemma lsum_widen {f : ℤ → Lvl 0} {A B A' B' : ℤ} (hA : A' ≤ A) (hB : B ≤ B')
    (hf : ∀ m, m ∉ Finset.Icc A B → f m = 0) : lsum f A' B' = lsum f A B := by
  unfold lsum
  symm
  refine Finset.sum_subset (fun m hm => ?_) (fun m _ hm => ?_)
  · obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rw [hf m hm, map_zero, zero_mul]

/-- **Equal Laurent sums have equal coefficients** (zero outside their ranges). -/
lemma lsum_inj {f g : ℤ → Lvl 0} {A B : ℤ} (hf : ∀ m, m ∉ Finset.Icc A B → f m = 0)
    (hg : ∀ m, m ∉ Finset.Icc A B → g m = 0) (h : lsum f A B = lsum g A B) : ∀ m, f m = g m := by
  intro m
  by_cases hm : m ∈ Finset.Icc A B
  · have := lsum_eq_zero (show lsum (fun m => f m - g m) A B = 0 by rw [← lsum_sub, h, sub_self])
      m hm
    exact sub_eq_zero.mp this
  · rw [hf m hm, hg m hm]


lemma lpoly_coeff' (f : ℤ → Lvl 0) (A B : ℤ) (K : ℕ) (hK : -A ≤ K) (j : ℕ) :
    (lpoly f A B K).coeff j = if (j : ℤ) - K ∈ Finset.Icc A B then f ((j : ℤ) - K) else 0 := by
  split_ifs with hj
  · have := lpoly_coeff f A B K hK hj
    rwa [show ((j : ℤ) - K + K).toNat = j by omega] at this
  · rw [lpoly, finsetSum_coeff]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [coeff_monomial, ite_eq_right_iff]
    intro h
    have h1 := (Finset.mem_Icc.mp hm).1
    exact absurd (show (j : ℤ) - K = m by omega ▸ hm) hj

/-! ## The coefficients of a Laurent `F` -/

lemma isLaurentB_den {F : Lvl 1} (h : IsLaurentB F = true) :
    (F.1.den : (Lvl 0)[X]) = X ^ tPow F := by
  unfold IsLaurentB at h
  have h' := eq_of_beq h
  have hd : (F.1.den : (Lvl 0)[X]) = monomial (CPolynomial.natDegree F.1.den) 1 := by
    conv_lhs => rw [h']
    rw [CPolynomial.monomial_toPoly]
  rw [hd, monomial_one_right_eq_X_pow]
  rfl

lemma toR1_eq (F : Lvl 1) : toR1 F = algebraMap (Lvl 0)[X] (RatFunc (Lvl 0)) (F.1.num : (Lvl 0)[X]) /
    algebraMap (Lvl 0)[X] (RatFunc (Lvl 0)) (F.1.den : (Lvl 0)[X]) := rfl

/-- **The representation of a Laurent `F` by its coefficients.** -/
lemma laurent_repr {F : Lvl 1} (h : IsLaurentB F = true) :
    F = lsum (coeffAt F) (-(tPow F : ℤ)) ((F.1.num.natDegree : ℤ) - tPow F) := by
  apply toR1_injective
  set s := tPow F
  have hX : (RatFunc.X : RatFunc (Lvl 0)) ^ (s : ℤ) ≠ 0 := zpow_ne_zero _ RatFunc.X_ne_zero
  apply mul_right_cancel₀ hX
  rw [toR1_lsum_mul _ _ _ s (by simp), toR1_eq, isLaurentB_den h, map_pow, RatFunc.algebraMap_X,
    zpow_natCast, div_mul_cancel₀ _ (pow_ne_zero _ RatFunc.X_ne_zero)]
  congr 1
  ext j
  rw [lpoly_coeff' _ _ _ s (by simp)]
  split_ifs with hj
  · simp only [coeffAt]
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)), show ((j : ℤ) - s + s).toNat = j by omega, CPolynomial.coeff_toPoly]
  · rw [coeff_eq_zero_of_natDegree_lt]
    rw [← CPolynomial.natDegree_toPoly]
    simp only [Finset.mem_Icc, not_and_or, not_le] at hj
    omega

/-- `coeffAt` vanishes outside `[−s, deg − s]`. -/
lemma coeffAt_out {F : Lvl 1} {m : ℤ}
    (hm : m ∉ Finset.Icc (-(tPow F : ℤ)) ((F.1.num.natDegree : ℤ) - tPow F)) : coeffAt F m = 0 := by
  simp only [coeffAt]
  split_ifs with h
  · rfl
  · rw [CPolynomial.coeff_toPoly, coeff_eq_zero_of_natDegree_lt]
    rw [← CPolynomial.natDegree_toPoly]
    simp only [Finset.mem_Icc, not_and_or, not_le] at hm
    omega

/-- **Coefficients of a Laurent `F` written as any Laurent sum.** -/
lemma coeffAt_of_eq_lsum {F : Lvl 1} (h : IsLaurentB F = true) {f : ℤ → Lvl 0} {A B : ℤ}
    (hf : ∀ m, m ∉ Finset.Icc A B → f m = 0) (hF : F = lsum f A B) : ∀ m, coeffAt F m = f m := by
  set lo := -(tPow F : ℤ)
  set hi := (F.1.num.natDegree : ℤ) - tPow F
  have h1 : lsum (coeffAt F) (min lo A) (max hi B) = lsum f (min lo A) (max hi B) := by
    rw [lsum_widen (min_le_left _ _) (le_max_left _ _) (fun m hm => coeffAt_out hm),
      lsum_widen (min_le_right _ _) (le_max_right _ _) hf, ← laurent_repr h, ← hF]
  refine lsum_inj (fun m hm => coeffAt_out (fun h' => hm ?_)) (fun m hm => hf m (fun h' => hm ?_)) h1
  · obtain ⟨a, b⟩ := Finset.mem_Icc.mp h'
    exact Finset.mem_Icc.mpr ⟨le_trans (min_le_left _ _) a, le_trans b (le_max_left _ _)⟩
  · obtain ⟨a, b⟩ := Finset.mem_Icc.mp h'
    exact Finset.mem_Icc.mpr ⟨le_trans (min_le_right _ _) a, le_trans b (le_max_right _ _)⟩

/-! ## `Dη` on Laurent sums: the coefficient formula (re-review L-2′) -/

section Deriv

/-- `ℚ(x)` with `d/dx` (local, as in `Risch.NLM.Defs`). -/
local instance instDifferentialLvl0Coeff : Differential (Lvl 0) := ⟨Tower.base.D⟩

variable (α β : Lvl 0) (n : ℕ)

lemma Dη_up (c : Lvl 0) : Dη α β n (Lvl.up c) = Lvl.up (Tower.base.D c) :=
  Frac.derivation_C _ c

lemma Dη_t : Dη α β n (Lvl.t 0) = Lvl.up α * Lvl.t 0 + Lvl.up β * (Lvl.t 0) ^ (n + 1) := by
  apply toR1_injective
  change Frac.toRF (Frac.derivation (etaP α β n) Frac.X) = _
  rw [Frac.derivation_X, ← Frac.ofP_eq_mk, Frac.toRF_ofP]
  simp [RatFn.toRatFunc, RatFn.ofPoly, etaP, CPolynomial.toPoly_add, CPolynomial.toPoly_mul,
    CPolynomial.C_toPoly, CPolynomial.X_toPoly, CPolynomial.toPoly_pow]

lemma t_ne_zero1 : (Lvl.t 0 : Lvl 1) ≠ 0 := Frac.X_ne_zero

/-- `Dη(c·tᵐ) = (c′ + mαc)·tᵐ + mβc·t^{m+n}`. -/
lemma Dη_term (c : Lvl 0) (m : ℤ) :
    Dη α β n (Lvl.up c * (Lvl.t 0 : Lvl 1) ^ m) =
      Lvl.up (Tower.base.D c + (m : Lvl 0) * α * c) * (Lvl.t 0 : Lvl 1) ^ m +
      Lvl.up ((m : Lvl 0) * β * c) * (Lvl.t 0 : Lvl 1) ^ (m + n) := by
  have ht := t_ne_zero1
  rw [Derivation.leibniz, Derivation.leibniz_zpow, Dη_up, Dη_t]
  simp only [smul_eq_mul, zsmul_eq_mul, map_add, map_mul, map_intCast]
  have e1 : (Lvl.t 0 : Lvl 1) ^ (m - 1) * Lvl.t 0 = Lvl.t 0 ^ m := by
    rw [zpow_sub_one₀ ht, inv_mul_cancel_right₀ ht]
  have e2 : (Lvl.t 0 : Lvl 1) ^ (m - 1) * Lvl.t 0 ^ (n + 1) = Lvl.t 0 ^ (m + n) := by
    rw [← zpow_natCast, ← zpow_add₀ ht]; congr 1; push_cast; ring
  linear_combination (Lvl.up c * (m : Lvl 1) * Lvl.up α) * e1 + (Lvl.up c * (m : Lvl 1) * Lvl.up β) * e2

/-- The coefficients of `Dη v`. -/
def dcoef (f : ℤ → Lvl 0) (m : ℤ) : Lvl 0 :=
  Tower.base.D (f m) + (m : Lvl 0) * α * f m + ((m - n : ℤ) : Lvl 0) * β * f (m - n)

/-- **The coefficient formula** (Bronstein SI-I Lemma 3.4.2's computation, p.91): for `v` a
Laurent sum supported in `[A, B]`, `Dη v` is the Laurent sum of `v_m′ + mα·v_m + (m − n)β·v_{m−n}`
over `[A, B + n]`. -/
lemma Dη_lsum (f : ℤ → Lvl 0) (A B : ℤ) (hf : ∀ m, m ∉ Finset.Icc A B → f m = 0) :
    Dη α β n (lsum f A B) = lsum (dcoef α β n f) A (B + n) := by
  have hsplit : Dη α β n (lsum f A B) =
      lsum (fun m => Tower.base.D (f m) + (m : Lvl 0) * α * f m) A B +
      ∑ m ∈ Finset.Icc A B, Lvl.up ((m : Lvl 0) * β * f m) * (Lvl.t 0 : Lvl 1) ^ (m + n) := by
    rw [lsum, map_sum, lsum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => Dη_term α β n (f m) m
  have hshift : ∑ m ∈ Finset.Icc A B, Lvl.up ((m : Lvl 0) * β * f m) * (Lvl.t 0 : Lvl 1) ^ (m + n) =
      lsum (fun m => ((m - n : ℤ) : Lvl 0) * β * f (m - n)) (A + n) (B + n) := by
    unfold lsum
    refine Finset.sum_nbij' (· + n) (· - n) (fun m hm => ?_) (fun m hm => ?_) (fun m _ => by ring)
      (fun m _ => by ring) (fun m _ => by simp)
    · simp only [Finset.mem_Icc] at hm ⊢; omega
    · simp only [Finset.mem_Icc] at hm ⊢; omega
  rw [hsplit, hshift]
  rw [← lsum_widen (A' := A) (B' := B + n) le_rfl (by omega)
      (f := fun m => Tower.base.D (f m) + (m : Lvl 0) * α * f m) (fun m hm => by
        rw [hf m hm, map_zero, mul_zero, add_zero]),
    ← lsum_widen (A' := A) (B' := B + n) (by omega) le_rfl
      (f := fun m => ((m - n : ℤ) : Lvl 0) * β * f (m - n)) (fun m hm => by
        rw [hf (m - n) (fun h => hm (by simp only [Finset.mem_Icc] at h ⊢; omega)), mul_zero]),
    lsum_add]
  rfl

end Deriv

end Risch.NLM.Core
