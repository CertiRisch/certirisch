import Risch.Hyp.Explicit

/-!
# ADR 0011 S2: `resInfQ` is the residue at infinity

For `deg P = d = 2m` even, the run's rational `resInfQ P c` (E3, computed by the recursions
`sqrtSeries` and `invSeries`) is, up to the factor `∓1/√lc`, the residue of `c dx/y` at the two
places over `∞` (`x = t⁻¹`). This file proves that the recursions compute the coefficients of
`S = (1 + e)^{1/2}` and `S⁻¹` (`S(0) = 1`).
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Hyp

open Risch Polynomial

/-! ## The recursions -/

lemma sqrtSeries_length (e : ℕ → ℚ) (n : ℕ) : (sqrtSeries e n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sqrtSeries, ih]

lemma invSeries_length (s : List ℚ) (n : ℕ) : (invSeries s n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [invSeries, ih]

lemma sqrtSeries_getD_of_le (e : ℕ → ℚ) {n k : ℕ} (hk : k ≤ n) :
    (sqrtSeries e (n + 1)).getD k 0 = (sqrtSeries e n).getD k 0 := by
  rw [sqrtSeries, List.getD_append _ _ _ _ (by rw [sqrtSeries_length]; omega)]

lemma invSeries_getD_of_le (s : List ℚ) {n k : ℕ} (hk : k ≤ n) :
    (invSeries s (n + 1)).getD k 0 = (invSeries s n).getD k 0 := by
  rw [invSeries, List.getD_append _ _ _ _ (by rw [invSeries_length]; omega)]

/-- The stable coefficients of `sqrtSeries`. -/
def sqC (e : ℕ → ℚ) (k : ℕ) : ℚ := (sqrtSeries e k).getD k 0

lemma sqrtSeries_getD (e : ℕ → ℚ) {n k : ℕ} (hk : k ≤ n) :
    (sqrtSeries e n).getD k 0 = sqC e k := by
  induction n with
  | zero => rw [Nat.le_zero.mp hk]; rfl
  | succ n ih =>
    rcases Nat.lt_or_ge k (n + 1) with h | h
    · rw [sqrtSeries_getD_of_le e (by omega), ih (by omega)]
    · rw [show k = n + 1 by omega]; rfl

lemma sqC_succ (e : ℕ → ℚ) (n : ℕ) :
    sqC e (n + 1) = (e (n + 1) -
      ((List.range n).map fun j => sqC e (j + 1) * sqC e (n - j)).sum) / 2 := by
  rw [sqC, sqrtSeries, List.getD_append_right _ _ _ _ (by rw [sqrtSeries_length])]
  rw [sqrtSeries_length, Nat.sub_self, List.getD_cons_zero]
  congr 2
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  simp only []
  rw [sqrtSeries_getD e (by omega), sqrtSeries_getD e (by omega)]

lemma sqC_zero (e : ℕ → ℚ) : sqC e 0 = 1 := rfl

/-- `invSeries` reads `s` only up to index `n`. -/
lemma invSeries_congr {s s' : List ℚ} {n : ℕ} (h : ∀ i ≤ n, s.getD i 0 = s'.getD i 0) :
    invSeries s n = invSeries s' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [invSeries, invSeries, ih (fun i hi => h i (by omega))]
    rw [List.map_congr_left (g := fun j => s'.getD (j + 1) 0 * (invSeries s' n).getD (n - j) 0)
      (fun j hj => by
        rw [List.mem_range] at hj
        show s.getD (j + 1) 0 * _ = s'.getD (j + 1) 0 * _
        rw [h (j + 1) (by omega)])]

lemma invSeries_getD_stable (s : List ℚ) {n k : ℕ} (hk : k ≤ n) :
    (invSeries s n).getD k 0 = (invSeries s k).getD k 0 := by
  induction n with
  | zero => rw [Nat.le_zero.mp hk]
  | succ n ih =>
    rcases Nat.lt_or_ge k (n + 1) with h | h
    · rw [invSeries_getD_of_le s (by omega), ih (by omega)]
    · rw [show k = n + 1 by omega]

/-- The stable coefficients of the inverse. -/
def tauC (e : ℕ → ℚ) (k : ℕ) : ℚ := (invSeries (sqrtSeries e k) k).getD k 0

lemma invSeries_sqrt_getD (e : ℕ → ℚ) {n k : ℕ} (hk : k ≤ n) :
    (invSeries (sqrtSeries e n) n).getD k 0 = tauC e k := by
  rw [invSeries_getD_stable _ hk, tauC, invSeries_congr (s' := sqrtSeries e k)]
  intro i hi
  rw [sqrtSeries_getD e (by omega), sqrtSeries_getD e hi]

lemma tauC_zero (e : ℕ → ℚ) : tauC e 0 = 1 := rfl

lemma tauC_succ (e : ℕ → ℚ) (n : ℕ) :
    tauC e (n + 1) = -((List.range (n + 1)).map fun j => sqC e (j + 1) * tauC e (n - j)).sum := by
  rw [tauC, invSeries, List.getD_append_right _ _ _ _ (by rw [invSeries_length]),
    invSeries_length, Nat.sub_self, List.getD_cons_zero,
    invSeries_congr (s := sqrtSeries e (n + 1)) (s' := sqrtSeries e n) (fun i hi => by
      rw [sqrtSeries_getD e (by omega), sqrtSeries_getD e hi])]
  rw [List.map_congr_left (g := fun j => sqC e (j + 1) * tauC e (n - j)) (fun j hj => by
    rw [List.mem_range] at hj
    show (sqrtSeries e (n + 1)).getD (j + 1) 0 * (invSeries (sqrtSeries e n) n).getD (n - j) 0 = _
    rw [sqrtSeries_getD e (by omega), invSeries_sqrt_getD e (by omega)])]

lemma list_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-! ## The series over `C` -/

section Series

variable {C : Type u} [Field C] [CharZero C] (e : ℕ → ℚ)

/-- `S = (1 + e)^{1/2}`, from the recursion. -/
noncomputable def Sq : PowerSeries C := PowerSeries.mk fun k => ((sqC e k : ℚ) : C)

/-- `S⁻¹`, from the recursion. -/
noncomputable def Tau : PowerSeries C := PowerSeries.mk fun k => ((tauC e k : ℚ) : C)

lemma coeff_mul_range (φ ψ : PowerSeries C) (n : ℕ) :
    PowerSeries.coeff n (φ * ψ) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k φ * PowerSeries.coeff (n - k) ψ := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

lemma Sq_mul_Tau : Sq (C := C) e * Tau e = 1 := by
  ext n
  rw [coeff_mul_range, PowerSeries.coeff_one]
  rcases n with _ | m
  · simp [Sq, Tau, sqC_zero, tauC_zero]
  · rw [Finset.sum_range_succ', if_neg (by omega)]
    simp only [Sq, Tau, PowerSeries.coeff_mk, sqC_zero, Nat.sub_zero, Rat.cast_one, one_mul]
    rw [tauC_succ, list_sum_range]
    push_cast
    exact add_neg_cancel (∑ x ∈ Finset.range (m + 1), ((sqC e (x + 1) : ℚ) : C) * ((tauC e (m - x) : ℚ) : C))

lemma Sq_sq : Sq (C := C) e ^ 2 =
    PowerSeries.mk fun k => if k = 0 then (1 : C) else ((e k : ℚ) : C) := by
  ext n
  rw [sq, coeff_mul_range, PowerSeries.coeff_mk]
  rcases n with _ | m
  · simp [Sq, sqC_zero]
  · rw [if_neg (by omega), Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Sq, PowerSeries.coeff_mk, sqC_zero, Nat.sub_zero, Rat.cast_one, one_mul, mul_one,
      Nat.sub_self]
    have hs := sqC_succ e m
    rw [list_sum_range] at hs
    have : ∀ k ∈ Finset.range m, ((sqC e (k + 1) : ℚ) : C) * ((sqC e (m + 1 - (k + 1)) : ℚ) : C) =
        ((sqC e (k + 1) * sqC e (m - k) : ℚ) : C) := fun k hk => by
      rw [show m + 1 - (k + 1) = m - k by omega]; push_cast; ring
    rw [Finset.sum_congr rfl this, ← Rat.cast_sum, hs]
    push_cast
    ring

end Series

/-! ## The places over `∞` for even `deg P`, from `Sq` -/

section Even

variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
variable {L : Type u} [Field L] [Differential L] [Algebra C L]
variable {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true) (R : HypRealization inp C L)

/-- The `e` of `resInfQ` for `P`. -/
def eP (P : Lvl 0) : ℕ → ℚ :=
  fun k => if k ≤ pdeg P then pcoeff P (pdeg P - k) / pcoeff P (pdeg P) else 0

lemma Pk_natDegree_eq : (Pk (C := C) inp).natDegree = pdeg inp.P := by
  rw [Pk, natDegree_map_eq_of_injective (algebraMap ℚ C).injective, pdeg_eq]

lemma Pk_coeff (k : ℕ) : (Pk (C := C) inp).coeff k = ((pcoeff inp.P k : ℚ) : C) := by
  rw [Pk, coeff_map, pcoeff_eq]; rfl

include hc in
lemma lc_ne_zero : pcoeff inp.P (pdeg inp.P) ≠ 0 := by
  have h3 : 3 ≤ pdeg inp.P := by
    simp only [checkCurve, Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1.1.1.2
  rw [pcoeff_eq, pdeg_eq] at *
  rw [← leadingCoeff, ne_eq, Polynomial.leadingCoeff_eq_zero]
  intro h0; rw [h0, natDegree_zero] at h3; omega

include hc in
/-- `rev P = lc · (1 + e)` as power series. -/
lemma rev_Pk_eq :
    ((reverse (Pk (C := C) inp) : C[X]) : PowerSeries C) =
      PowerSeries.C ((pcoeff inp.P (pdeg inp.P) : ℚ) : C) * Sq (eP inp.P) ^ 2 := by
  ext n
  rw [Polynomial.coeff_coe, coeff_reverse, Sq_sq, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
    Pk_natDegree_eq]
  have hlc := lc_ne_zero hc
  by_cases hn : n ≤ pdeg inp.P
  · rw [revAt_le hn, Pk_coeff]
    by_cases h0 : n = 0
    · subst h0; simp
    · rw [if_neg h0, eP, if_pos hn]; push_cast; field_simp
  · rw [revAt_eq_self_of_lt (by omega), Pk_coeff, eP, if_neg (by omega), if_neg hn]
    rw [pcoeff_eq, coeff_eq_zero_of_natDegree_lt (by rw [← pdeg_eq]; omega)]
    simp

lemma ofPS_C_mul (a : C) (F : PowerSeries C) :
    HahnSeries.ofPowerSeries ℤ C (PowerSeries.C a * F) =
      algebraMap C (LaurentSeries C) a * HahnSeries.ofPowerSeries ℤ C F := by
  rw [map_mul, HahnSeries.ofPowerSeries_C, algebraMap_laurent]

/-- **The places over `∞`, `deg P` even**, from `Sq`: `x = t⁻¹`, `y = t^{−d/2}·h₀·S(t)` with
`h₀² = lc`. -/
noncomputable def place4' (he : Even (pdeg inp.P)) (h0 : C)
    (hh0 : h0 ^ 2 = ((pcoeff inp.P (pdeg inp.P) : ℚ) : C)) : Place inp C :=
  ⟨T⁻¹, isTransc_inv,
    (T⁻¹) ^ (pdeg inp.P / 2) *
      (algebraMap C (LaurentSeries C) h0 * HahnSeries.ofPowerSeries ℤ C (Sq (eP inp.P))), by
    rw [expand_inv_Pc hc, rev_Pk_eq hc, ofPS_C_mul, map_pow, Pk_natDegree_eq, ← hh0, map_pow]
    obtain ⟨k, hk⟩ := he
    rw [hk, show (k + k) / 2 = k by omega]
    ring⟩

lemma T_inv_pow_eq (k : ℕ) : (T⁻¹ : LaurentSeries C) ^ k = HahnSeries.single (-(k : ℤ)) 1 := by
  have hTi : (T⁻¹ : LaurentSeries C) = HahnSeries.single (-1) 1 := by
    apply inv_eq_of_mul_eq_one_right
    rw [T, HahnSeries.single_mul_single, add_neg_cancel, one_mul]; rfl
  rw [hTi, HahnSeries.single_pow, one_pow]
  congr 1
  simp

lemma T_pow_eq (k : ℕ) : (T : LaurentSeries C) ^ k = HahnSeries.single (k : ℤ) 1 := by
  rw [T, HahnSeries.single_pow, one_pow]
  congr 1
  simp

lemma res_single_mul (j : ℤ) (F : PowerSeries C) :
    Laurent.res (HahnSeries.single j (1 : C) * HahnSeries.ofPowerSeries ℤ C F) =
      if -1 - j < 0 then 0 else PowerSeries.coeff (-1 - j).natAbs F := by
  rw [Laurent.res, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]

lemma res_finset_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentSeries C) :
    Laurent.res (∑ i ∈ s, f i) = ∑ i ∈ s, Laurent.res (f i) := by
  rw [Laurent.res, HahnSeries.coeff_sum]; rfl

include hc in
/-- **The residue at the places over `∞`, `deg P` even**: `res = −resInfQ/h₀` (`h₀² = lc`). -/
lemma res_place4' (he : Even (pdeg inp.P)) (h0 : C)
    (hh0 : h0 ^ 2 = ((pcoeff inp.P (pdeg inp.P) : ℚ) : C)) {cp : Lvl 0} (hp : isPoly cp = true) :
    (place4' hc he h0 hh0).res hc R (R.ev cp / R.y) = -(h0⁻¹ * ((resInfQ inp.P cp : ℚ) : C)) := by
  have hT := T_ne_zero (C := C)
  have hh0' : h0 ≠ 0 := by
    intro h; rw [h, zero_pow two_ne_zero, eq_comm, Rat.cast_eq_zero] at hh0
    exact lc_ne_zero hc hh0
  have hST : HahnSeries.ofPowerSeries ℤ C (Sq (C := C) (eP inp.P)) *
      HahnSeries.ofPowerSeries ℤ C (Tau (C := C) (eP inp.P)) = 1 := by
    rw [← map_mul, Sq_mul_Tau, map_one]
  have hS := left_ne_zero_of_mul_eq_one hST
  have hTa := eq_inv_of_mul_eq_one_right hST
  set N := pdeg cp
  set m := pdeg inp.P / 2
  set cpk := (numQ cp).map (algebraMap ℚ C)
  have hlt : cpk.natDegree < N + 1 := by
    show cpk.natDegree < pdeg cp + 1
    rw [pdeg_eq]; exact Nat.lt_succ_of_le natDegree_map_le
  rw [Place.res, Place.phi_cy]
  simp only [place4']
  rw [ld_T_inv, iota_poly hp, expand_algebraMap, aeval_eq_sum_range' hlt]
  rw [Finset.sum_div, Finset.sum_mul, Finset.sum_congr rfl
    (g := fun i => HahnSeries.C (-(h0⁻¹ * cpk.coeff i)) *
      (T ^ m * (T⁻¹) ^ (i + 2) * HahnSeries.ofPowerSeries ℤ C (Tau (eP inp.P)))) (fun i _ => by
    rw [Algebra.smul_def, hTa, algebraMap_laurent, algebraMap_laurent, map_neg, map_mul, map_inv₀]
    have : HahnSeries.C (Γ := ℤ) h0 ≠ 0 := by
      rw [HahnSeries.C_apply]; exact HahnSeries.single_ne_zero hh0'
    simp only [inv_pow]
    field_simp
    ring), res_finset_sum]
  simp only [Laurent.res_smul]
  have hR : resInfQ inp.P cp = ∑ i ∈ Finset.range (N + 1),
      (if m ≤ i + 1 then pcoeff cp i * tauC (eP inp.P) (i + 1 - m) else 0) := by
    rw [resInfQ, list_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    split_ifs with h
    · congr 1
      exact invSeries_sqrt_getD (eP inp.P) (by omega)
    · rfl
  rw [hR, Rat.cast_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [T_pow_eq, T_inv_pow_eq, HahnSeries.single_mul_single, one_mul, res_single_mul]
  have hc : cpk.coeff i = ((pcoeff cp i : ℚ) : C) := by
    rw [coeff_map, pcoeff_eq]; rfl
  rw [hc]
  by_cases h : m ≤ i + 1
  · rw [if_neg (by omega), if_pos h, Tau, PowerSeries.coeff_mk,
      show (-1 - ((m : ℤ) + -((i + 2 : ℕ) : ℤ))).natAbs = i + 1 - m by omega]
    push_cast; ring
  · rw [if_pos (by omega), if_neg h]; simp

end Even

end Risch.Hyp
