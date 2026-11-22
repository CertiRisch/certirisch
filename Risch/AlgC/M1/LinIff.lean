import Risch.AlgC.M1.GCert
import Risch.Super.Bound

/-!
# ADR 0054 stage P4 (M1⁰): the residue-free branch decides (M1-S24)

The pole and degree arguments behind M1-S24 (`←`), in `Ck(x)`: if
`n·T·W′ + k·T′·W = n·T·c/d` with `T`, `d` squarefree and `k < n`, then `W` is a polynomial
(`poly_of_Dk`; at a pole of order `m` the left side has order `−m + ord T − 1 < ord T − 1`), and
`deg W − 1 = deg c − deg d` (`deg_of_Dk`; at `x = t⁻¹`). These are ADR 0019's H6′ arguments
(`Super/Bound.lean`) with the right side `c/d` in place of `c/T`.
-/

namespace Risch.AlgC.M1

open Risch Risch.Hyp Risch.Super Polynomial Laurent

section Poles

variable {C : Type} [Field C] [IsAlgClosed C] [CharZero C]

local notation "ι" => algebraMap C[X] (RatFunc C)

/-- A squarefree polynomial vanishes to order at most `1` at every point. -/
lemma order_expand_shift_le_one (α : C) {q : C[X]} (hq0 : q ≠ 0) (hqs : Squarefree q) :
    (expand _ (isTransc_shift α) (ι q)).order ≤ 1 := by
  rw [expand_shift_poly]
  by_cases h0 : q.eval α = 0
  · have hsep : q.Separable := (PerfectField.separable_iff_squarefree).2 hqs
    have h1 : q.derivative.eval α ≠ 0 := by
      have := hsep.aeval_derivative_ne_zero (x := α) (by rwa [Polynomial.coe_aeval_eq_eval])
      rwa [Polynomial.coe_aeval_eq_eval] at this
    apply HahnSeries.order_le_of_coeff_ne_zero
    rw [kap_eq, show ((1 : ℤ)) = ((1 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
      Polynomial.coeff_coe, taylor_coeff_one]
    exact h1
  · rw [order_kap_eq_zero (by rwa [taylor_coeff_zero])]; omega

/-- **The pole argument.** If `n·T·W′ + k·T′·W = (n·T·c)/d` with `T`, `d` squarefree and `k < n`,
then `W` is a polynomial. -/
lemma poly_of_Dk (n k : ℕ) (hk : k < n) {Tp c d : C[X]} (hT0 : Tp ≠ 0) (hTs : Squarefree Tp)
    (hd0 : d ≠ 0) (hds : Squarefree d) (W : RatFunc C)
    (heq : (n : RatFunc C) * ι Tp * ratDeriv W + (k : RatFunc C) * ratDeriv (ι Tp) * W =
      ι ((n : C[X]) * Tp * c) / ι d) :
    ∃ q : C[X], W = ι q := by
  refine poly_of_no_finite_poles W fun α hW0 => ?_
  by_contra hneg
  rw [not_le] at hneg
  have hf : expand _ (isTransc_shift α) W ≠ 0 := (_root_.map_ne_zero _).mpr hW0
  have hTι : ι Tp ≠ 0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective C)).mpr hT0
  have hg : expand _ (isTransc_shift α) (ι Tp) ≠ 0 := (_root_.map_ne_zero _).mpr hTι
  have ho1 := order_expand_shift_le_one α hT0 hTs
  have ho0 : 0 ≤ (expand _ (isTransc_shift α) (ι Tp)).order := by
    rcases order_expand_shift_poly_nonneg α (q := Tp) with h | h
    · exact absurd h hg
    · exact h
  set m := (expand _ (isTransc_shift α) W).order
  set o := (expand _ (isTransc_shift α) (ι Tp)).order
  have hcond : (n : ℤ) * m + k * o ≠ 0 := by
    have h1 : (n : ℤ) * m ≤ -(n : ℤ) := by nlinarith
    have h2 : (k : ℤ) * o ≤ k := by nlinarith
    have h3 : (k : ℤ) < n := by exact_mod_cast hk
    omega
  obtain ⟨hX0, hXo⟩ := comboN_order n k hf hg hcond
  have hX := expand_lopK n k _ (isTransc_shift α) (ι Tp) W
  rw [heq, ld_shift, mul_one, map_div₀] at hX
  rw [← hX] at hX0 hXo
  have hdι : expand _ (isTransc_shift α) (ι d) ≠ 0 :=
    (_root_.map_ne_zero _).mpr ((map_ne_zero_iff _ (RatFunc.algebraMap_injective C)).mpr hd0)
  have hnum : expand _ (isTransc_shift α) (ι ((n : C[X]) * Tp * c)) ≠ 0 := by
    intro h0; rw [h0, zero_div, zero_mul] at hX0; exact hX0 rfl
  have hnc : (n : C[X]) * Tp * c ≠ 0 := by
    intro h0; rw [h0, map_zero, map_zero] at hnum; exact hnum rfl
  have hc0 : c ≠ 0 := by intro h0; rw [h0, mul_zero] at hnc; exact hnc rfl
  have hn0 : (n : C[X]) ≠ 0 := by
    rw [show (n : C[X]) = Polynomial.C (n : C) from (map_natCast Polynomial.C _).symm]
    exact Polynomial.C_ne_zero.2 (Nat.cast_ne_zero.2 (by omega))
  -- orders of the right side
  have hordnum : (expand _ (isTransc_shift α) (ι ((n : C[X]) * Tp * c))).order = o +
      (expand _ (isTransc_shift α) (ι c)).order := by
    rw [map_mul, map_mul, map_mul, map_mul, HahnSeries.order_mul, HahnSeries.order_mul]
    · rw [show (n : C[X]) = Polynomial.C (n : C) from (map_natCast Polynomial.C _).symm,
        expand_shift_poly, taylor_C, kap_eq]
      simp only [Polynomial.coe_C]
      rw [HahnSeries.ofPowerSeries_C, HahnSeries.order_C]
      ring
    all_goals
      first
      | exact (_root_.map_ne_zero _).mpr ((map_ne_zero_iff _ (RatFunc.algebraMap_injective C)).mpr hn0)
      | exact (_root_.map_ne_zero _).mpr ((map_ne_zero_iff _ (RatFunc.algebraMap_injective C)).mpr hT0)
      | exact (_root_.map_ne_zero _).mpr ((map_ne_zero_iff _ (RatFunc.algebraMap_injective C)).mpr hc0)
      | exact mul_ne_zero ((_root_.map_ne_zero _).mpr ((map_ne_zero_iff _ (RatFunc.algebraMap_injective C)).mpr hn0))
          ((_root_.map_ne_zero _).mpr ((map_ne_zero_iff _ (RatFunc.algebraMap_injective C)).mpr hT0))
  have hoc : 0 ≤ (expand _ (isTransc_shift α) (ι c)).order := by
    rcases order_expand_shift_poly_nonneg α (q := c) with h | h
    · exact absurd h ((_root_.map_ne_zero _).mpr ((map_ne_zero_iff _ (RatFunc.algebraMap_injective C)).mpr hc0))
    · exact h
  have hod := order_expand_shift_le_one α hd0 hds
  rw [HahnSeries.order_mul (div_ne_zero hnum hdι) Hyp.T_ne_zero, order_T, order_div hnum hdι,
    hordnum] at hXo
  omega

/-- **The degree argument** (at `x = t⁻¹`): for a polynomial `q ≠ 0` with `k ≥ 1` or `deg q ≥ 1`,
`n·T·q′ + k·T′·q = (n·T·c)/d` forces `c ≠ 0` and `deg q − 1 = deg c − deg d`. -/
lemma deg_of_Dk (n k : ℕ) (hn : 0 < n) {Tp c d q : C[X]} (hT0 : Tp ≠ 0) (hTdeg : 1 ≤ Tp.natDegree)
    (hd0 : d ≠ 0) (hq0 : q ≠ 0) (hcond : 1 ≤ k ∨ 1 ≤ q.natDegree)
    (heq : (n : RatFunc C) * ι Tp * ratDeriv (ι q) + (k : RatFunc C) * ratDeriv (ι Tp) * ι q =
      ι ((n : C[X]) * Tp * c) / ι d) :
    c ≠ 0 ∧ (q.natDegree : ℤ) - 1 = c.natDegree - d.natDegree := by
  have hinj := RatFunc.algebraMap_injective C
  have hf : expand T⁻¹ isTransc_inv (ι q) ≠ 0 :=
    (_root_.map_ne_zero _).mpr ((map_ne_zero_iff _ hinj).mpr hq0)
  have hg : expand T⁻¹ isTransc_inv (ι Tp) ≠ 0 :=
    (_root_.map_ne_zero _).mpr ((map_ne_zero_iff _ hinj).mpr hT0)
  have hfo := order_expand_inv_poly (C := C) hq0
  have hgo := order_expand_inv_poly (C := C) hT0
  have hcond' : (n : ℤ) * (expand T⁻¹ isTransc_inv (ι q)).order +
      k * (expand T⁻¹ isTransc_inv (ι Tp)).order ≠ 0 := by
    rw [hfo, hgo]
    rcases hcond with h | h
    · have : (1 : ℤ) ≤ (k : ℤ) * Tp.natDegree := by
        have : (1 : ℤ) ≤ k := by exact_mod_cast h
        have : (1 : ℤ) ≤ Tp.natDegree := by exact_mod_cast hTdeg
        nlinarith
      have : (0 : ℤ) ≤ (n : ℤ) * q.natDegree := by positivity
      nlinarith
    · have : (1 : ℤ) ≤ (n : ℤ) * q.natDegree := by
        have : (1 : ℤ) ≤ n := by exact_mod_cast hn
        have : (1 : ℤ) ≤ q.natDegree := by exact_mod_cast h
        nlinarith
      have : (0 : ℤ) ≤ (k : ℤ) * Tp.natDegree := by positivity
      nlinarith
  obtain ⟨hX0, hXo⟩ := comboN_order n k hf hg hcond'
  have hX := expand_lopK n k T⁻¹ isTransc_inv (ι Tp) (ι q)
  rw [heq, map_div₀] at hX
  rw [← hX] at hX0 hXo
  have hdι : expand T⁻¹ isTransc_inv (ι d) ≠ 0 :=
    (_root_.map_ne_zero _).mpr ((map_ne_zero_iff _ hinj).mpr hd0)
  have hnum : expand T⁻¹ isTransc_inv (ι ((n : C[X]) * Tp * c)) ≠ 0 := by
    intro h0; rw [h0, zero_div, zero_mul, zero_mul] at hX0; exact hX0 rfl
  have hnc : (n : C[X]) * Tp * c ≠ 0 := by
    intro h0; rw [h0, map_zero, map_zero] at hnum; exact hnum rfl
  have hc0 : c ≠ 0 := by intro h0; rw [h0, mul_zero] at hnc; exact hnc rfl
  refine ⟨hc0, ?_⟩
  have hT2 : (ld (T⁻¹ : LaurentSeries C)).order = -2 := by
    rw [ld_T_inv, HahnSeries.order_neg, order_T_inv_pow]; rfl
  have hT2' : ld (T⁻¹ : LaurentSeries C) ≠ 0 := by
    rw [ld_T_inv]; exact neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero Hyp.T_ne_zero))
  rw [HahnSeries.order_mul (mul_ne_zero (div_ne_zero hnum hdι) hT2') Hyp.T_ne_zero,
    HahnSeries.order_mul (div_ne_zero hnum hdι) hT2', order_div hnum hdι,
    order_expand_inv_poly hnc, order_expand_inv_poly hd0, hT2, order_T, hfo, hgo] at hXo
  have hn0 : (n : C) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hdeg : ((n : C[X]) * Tp * c).natDegree = Tp.natDegree + c.natDegree := by
    rw [show (n : C[X]) = Polynomial.C (n : C) from (map_natCast Polynomial.C _).symm, mul_assoc,
      natDegree_C_mul hn0, natDegree_mul hT0 hc0]
  rw [hdeg] at hXo
  push_cast at hXo
  omega

end Poles

end Risch.AlgC.M1
