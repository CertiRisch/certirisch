import Risch.AlgC.M4.TopDefs
import Risch.AlgC.M4.Normality

/-!
# ADR 0062: the chart at infinity (for I0 and `SmoothCp`)

For `F ∈ L[x][y]` of class P's shape (`deg F_j ≤ n − j`), `F*(s, u) := Σ_j reflect_{n−j}(F_j)(s)·uʲ` is the
dehomogenization at `x = 1` (`s = z/x`, `u = y/x`). At `(s, u) = (1/ξ, η/ξ)`:
`ξⁿ·F* = F`, `ξ^{n−1}·F*_u = F_y`, `ξⁿ·F*_s = ξ·(n·F − η·F_y − ξ·F_x)`, so a singular point of `F` with `ξ ≠ 0` is a
singular point of `F*`. At `s = 0`, `F*(0, ·) = F_n(1, ·)` and `F*_s(0, ·) = F_{n−1}(1, ·)`.
-/

open Polynomial

namespace Risch.AlgC.M4

/-- `F*(s, u)` (any semiring). -/
noncomputable def Fst {R : Type*} [Semiring R] (n : ℕ) (F : R[X][X]) : R[X][X] :=
  ∑ j ∈ Finset.range (n + 1), monomial j (reflect (n - j) (F.coeff j))

/-- `∂/∂x` over any commutative ring (`dXL` over a field). -/
noncomputable def dXR {R : Type*} [CommRing R] (Q : R[X][X]) : R[X][X] :=
  ∑ i ∈ Q.support, monomial i (derivative (Q.coeff i))

/-- Evaluation at `(a, b)` over any commutative ring (`evalAt` over a field). -/
noncomputable def evR {R : Type*} [CommRing R] (Q : R[X][X]) (a b : R) : R := eval₂ (evalRingHom a) b Q

theorem coeff_dXR {R : Type*} [CommRing R] (Q : R[X][X]) (i : ℕ) : (dXR Q).coeff i = derivative (Q.coeff i) := by
  classical
  rw [dXR, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

theorem dXR_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (Q : R[X][X]) :
    (dXR Q).map (mapRingHom f) = dXR (Q.map (mapRingHom f)) := by
  ext1 i
  rw [coeff_map, coeff_dXR, coeff_dXR, coeff_map, coe_mapRingHom, derivative_map]

theorem Fst_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) (Q : R[X][X]) :
    (Fst n Q).map (mapRingHom f) = Fst n (Q.map (mapRingHom f)) := by
  rw [Fst, Fst, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.map_monomial, coe_mapRingHom, coeff_map, coe_mapRingHom, reflect_map]

theorem evR_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (Q : R[X][X]) (a b : R) :
    f (evR Q a b) = evR (Q.map (mapRingHom f)) (f a) (f b) := by
  rw [evR, evR, hom_eval₂, eval₂_map]
  congr 1
  exact Polynomial.ringHom_ext (fun c => by simp) (by simp)

variable {L : Type} [Field L]

theorem dXR_eq_dXL (Q : L[X][X]) : dXR Q = dXL Q := by
  ext1 i; rw [coeff_dXR, coeff_dXL']

theorem evR_eq_evalAt (Q : L[X][X]) (a b : L) : evR Q a b = evalAt Q a b := by
  rw [evR, evalAt, eval_map]

theorem reflect_finsetSum (N : ℕ) (s : Finset ℕ) (g : ℕ → L[X]) :
    reflect N (∑ i ∈ s, g i) = ∑ i ∈ s, reflect N (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, reflect_add, ih, Finset.sum_insert ha]

/-- `(reflect N f)′(1/ξ)·ξᴺ = ξ·(N·f(ξ) − ξ·f′(ξ))` for `deg f ≤ N`. -/
theorem eval_derivative_reflect (f : L[X]) (N : ℕ) (hf : f.natDegree ≤ N) (ξ : L) (hξ : ξ ≠ 0) :
    (derivative (reflect N f)).eval ξ⁻¹ * ξ ^ N = ξ * (N * f.eval ξ - ξ * (derivative f).eval ξ) := by
  conv_lhs => rw [f.as_sum_range' (N + 1) (by omega)]
  conv_rhs => rw [f.as_sum_range' (N + 1) (by omega)]
  rw [reflect_finsetSum, derivative_sum, eval_finsetSum, Finset.sum_mul, eval_finsetSum, derivative_sum,
    eval_finsetSum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [← C_mul_X_pow_eq_monomial, reflect_C_mul_X_pow, revAt_le hi]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [show i + k - i = k by omega]
  simp only [derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow, eval_mul, eval_C, eval_pow,
    eval_X]
  rcases k with _ | k
  · simp only [Nat.cast_zero, zero_mul, mul_zero, zero_mul, add_zero]
    rcases i with _ | i
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ]; push_cast; ring
  · rcases i with _ | i
    · simp only [Nat.cast_zero, zero_mul, mul_zero, sub_zero, pow_zero, Nat.add_sub_cancel, zero_add]
      rw [inv_pow]
      field_simp
      push_cast
      ring
    · simp only [Nat.add_sub_cancel]
      rw [inv_pow]
      field_simp
      push_cast
      ring


/-- Evaluation at `(a, b)` as a ring hom. -/
theorem evalAt_eq_hom (P : L[X][X]) (a b : L) : evalAt P a b = eval₂ (evalRingHom a) b P := by
  rw [evalAt, eval_map]

theorem evalAt_sum_monomial (s : Finset ℕ) (c : ℕ → L[X]) (a b : L) :
    evalAt (∑ j ∈ s, monomial j (c j)) a b = ∑ j ∈ s, (c j).eval a * b ^ j := by
  rw [evalAt_eq_hom, eval₂_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval₂_monomial, coe_evalRingHom]

theorem evalAt_sum_monomial' (s : Finset ℕ) (e : ℕ → ℕ) (c : ℕ → L[X]) (a b : L) :
    evalAt (∑ j ∈ s, monomial (e j) (c j)) a b = ∑ j ∈ s, (c j).eval a * b ^ (e j) := by
  rw [evalAt_eq_hom, eval₂_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval₂_monomial, coe_evalRingHom]

theorem dXL_sum_monomial (s : Finset ℕ) (c : ℕ → L[X]) :
    dXL (∑ j ∈ s, monomial j (c j)) = ∑ j ∈ s, monomial j (derivative (c j)) := by
  ext1 i
  rw [coeff_dXL', finsetSum_coeff, finsetSum_coeff, derivative_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_monomial, coeff_monomial]
  split_ifs <;> simp

section Shape

variable (n : ℕ) (F : L[X][X]) (hsh : ∀ i j, (F.coeff i).coeff j ≠ 0 → i + j ≤ n)
include hsh

theorem natDegree_coeff_le (j : ℕ) : (F.coeff j).natDegree ≤ n - j := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  by_contra h
  have := hsh j k h
  have : n - j < k := by exact_mod_cast hk
  omega

theorem coeff_eq_zero_gt (j : ℕ) (hj : n < j) : F.coeff j = 0 := by
  ext k
  rw [Polynomial.coeff_zero]
  by_contra h
  have := hsh j k h
  omega

theorem F_eq_sum : F = ∑ j ∈ Finset.range (n + 1), monomial j (F.coeff j) := by
  conv_lhs => rw [F.as_sum_range' (n + 1) (by
    rw [Nat.lt_succ_iff, natDegree_le_iff_coeff_eq_zero]
    intro j hj
    exact coeff_eq_zero_gt n F hsh j (by exact_mod_cast hj))]

theorem reflect_eval_inv (j : ℕ) (ξ : L) (hξ : ξ ≠ 0) :
    (reflect (n - j) (F.coeff j)).eval ξ⁻¹ * ξ ^ (n - j) = (F.coeff j).eval ξ := by
  have : Invertible ξ := invertibleOfNonzero hξ
  have h := eval₂_reflect_mul_pow (RingHom.id L) ξ (n - j) (F.coeff j) (natDegree_coeff_le n F hsh j)
  rw [invOf_eq_inv] at h
  simpa [eval₂_id] using h

/-- `ξⁿ·F*(1/ξ, η/ξ) = F(ξ, η)`. -/
theorem Fst_eval (ξ η : L) (hξ : ξ ≠ 0) :
    evalAt (Fst n F) ξ⁻¹ (η * ξ⁻¹) * ξ ^ n = evalAt F ξ η := by
  conv_rhs => rw [F_eq_sum n F hsh]
  rw [Fst, evalAt_sum_monomial, evalAt_sum_monomial, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [← reflect_eval_inv n F hsh j ξ hξ, show ξ ^ n = ξ ^ (n - j) * ξ ^ j by rw [← pow_add]; congr 1; omega,
    mul_pow, inv_pow]
  field_simp

/-- `ξ^{n−1}·F*_u(1/ξ, η/ξ) = F_y(ξ, η)`. -/
theorem Fst_eval_y (ξ η : L) (hξ : ξ ≠ 0) :
    evalAt (derivative (Fst n F)) ξ⁻¹ (η * ξ⁻¹) * ξ ^ (n - 1) = evalAt (derivative F) ξ η := by
  conv_rhs => rw [F_eq_sum n F hsh]
  rw [Fst, derivative_sum, derivative_sum]
  simp only [derivative_monomial]
  rw [evalAt_sum_monomial', evalAt_sum_monomial', Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rcases j with _ | j
  · simp
  · rw [eval_mul, eval_mul, eval_natCast, eval_natCast, ← reflect_eval_inv n F hsh (j + 1) ξ hξ, Nat.add_sub_cancel,
      show ξ ^ (n - 1) = ξ ^ (n - (j + 1)) * ξ ^ j by rw [← pow_add]; congr 1; omega, mul_pow, inv_pow]
    field_simp

/-- `ξⁿ·F*_s(1/ξ, η/ξ) = ξ·(n·F − η·F_y − ξ·F_x)` at `(ξ, η)`. -/
theorem Fst_eval_s (ξ η : L) (hξ : ξ ≠ 0) :
    evalAt (dXL (Fst n F)) ξ⁻¹ (η * ξ⁻¹) * ξ ^ n =
      ξ * (n * evalAt F ξ η - η * evalAt (derivative F) ξ η - ξ * evalAt (dXL F) ξ η) := by
  have hF := F_eq_sum n F hsh
  have hFy : evalAt (derivative F) ξ η = ∑ j ∈ Finset.range (n + 1), (F.coeff j).eval ξ * j * η ^ (j - 1) := by
    conv_lhs => rw [hF]
    rw [derivative_sum]
    simp only [derivative_monomial]
    rw [evalAt_sum_monomial']
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_mul, eval_natCast]
  have hFx : evalAt (dXL F) ξ η = ∑ j ∈ Finset.range (n + 1), (derivative (F.coeff j)).eval ξ * η ^ j := by
    conv_lhs => rw [hF]
    rw [dXL_sum_monomial, evalAt_sum_monomial]
  have hF0 : evalAt F ξ η = ∑ j ∈ Finset.range (n + 1), (F.coeff j).eval ξ * η ^ j := by
    conv_lhs => rw [hF]
    rw [evalAt_sum_monomial]
  rw [hFy, hFx, hF0, Fst, dXL_sum_monomial, evalAt_sum_monomial, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hd := eval_derivative_reflect (F.coeff j) (n - j) (natDegree_coeff_le n F hsh j) ξ hξ
  rw [show ξ ^ n = ξ ^ (n - j) * ξ ^ j by rw [← pow_add]; congr 1; omega, mul_pow, inv_pow]
  have hxj : ξ ^ j ≠ 0 := pow_ne_zero _ hξ
  rcases j with _ | j
  · simp only [pow_zero, inv_one, mul_one, Nat.cast_zero, mul_zero, zero_mul, sub_zero, Nat.sub_zero] at hd ⊢
    rw [hd]
  · rw [show (eval ξ⁻¹ (derivative (reflect (n - (j + 1)) (F.coeff (j + 1)))) * (η ^ (j + 1) * (ξ ^ (j + 1))⁻¹) *
        (ξ ^ (n - (j + 1)) * ξ ^ (j + 1))) = (eval ξ⁻¹ (derivative (reflect (n - (j + 1)) (F.coeff (j + 1)))) *
        ξ ^ (n - (j + 1))) * η ^ (j + 1) by field_simp, hd, Nat.add_sub_cancel]
    push_cast [Nat.cast_sub hj]
    ring

omit hsh in
/-- `F*(0, ·) = F_n(1, ·)`. -/
theorem Fst_zero : (Fst n F).map (evalRingHom 0) = topF n F := by
  rw [Fst, Polynomial.map_sum, topF]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.map_monomial, coe_evalRingHom, ← coeff_zero_eq_eval_zero, coeff_reflect, revAt_zero]

/-- `F*_s(0, ·) = F_{n−1}(1, ·)`. -/
theorem Fst_s_zero : (dXL (Fst n F)).map (evalRingHom 0) = subTopF n F := by
  rw [Fst, dXL_sum_monomial, Polynomial.map_sum, subTopF, Finset.sum_range_succ]
  have hlast : (monomial n (derivative (reflect (n - n) (F.coeff n)))).map (evalRingHom (0 : L)) = 0 := by
    rw [Polynomial.map_monomial, coe_evalRingHom, ← coeff_zero_eq_eval_zero, coeff_derivative, coeff_reflect,
      Nat.sub_self]
    have : (F.coeff n).coeff (revAt 0 (0 + 1)) = 0 := by
      rw [revAt_eq_self_of_lt (by omega)]
      exact coeff_eq_zero_of_natDegree_lt (by have := natDegree_coeff_le n F hsh n; omega)
    rw [this, zero_mul, monomial_zero_right]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj : j < n := Finset.mem_range.1 hj
  rw [Polynomial.map_monomial, coe_evalRingHom, ← coeff_zero_eq_eval_zero, coeff_derivative, coeff_reflect,
    zero_add, revAt_le (by omega)]
  simp only [Nat.cast_zero, zero_add, mul_one]
  congr 2; omega

end Shape

end Risch.AlgC.M4
