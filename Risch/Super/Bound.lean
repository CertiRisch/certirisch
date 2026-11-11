import Risch.Super.Units
import Risch.Hyp.Bound

/-!
# ADR 0019 S3: H6′, the pole and degree bound

**H6′** (`antideriv_poly_bound`, signed off): with a checked curve, a polynomial `c` and
`0 < k < n`, if `v′ = (c/T)·y^k` then `v = a + b·y^k` with `a ∈ C`, `b ∈ C[x]`,
`n·T·b′ + k·T′·b = n·c` and `deg b ≤ deg c + 1 − deg T`.
- the components `j ≠ k` of `v′` vanish (the `n`-coordinate decomposition), so `v_j·y^j` is a
  constant: `v_j = 0` for `j ≥ 1`, and `v₀ ∈ C`;
- the pole and degree arguments use stage 2a's coefficient identity with `(2, 1)` replaced by
  `(n, k)` (`comboN_order`): `n·g·E f + k·E g·f` has order `ord f + ord g` when
  `n·ord f + k·ord g ≠ 0`. At `x = α` off the roots of `T` (`ord g = 0`) and at a simple root
  (`ord g = 1`, `0 < k < n`) a pole of `b` would give one of `n·T·b′ + k·T′·b`; at `x = t⁻¹`,
  `deg(n·T·b′ + k·T′·b) = deg b + deg T − 1`.
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Super

open Risch Risch.Run Risch.G0 Risch.Hyp Polynomial Laurent HahnSeries
open scoped Differential

variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]

/-- **The coefficient identity**: `n·g·E f + k·E g·f` has order `ord f + ord g`, when
`n·ord f + k·ord g ≠ 0`. -/
lemma comboN_order (n k : ℕ) {f g : LaurentSeries C} (hf : f ≠ 0) (hg : g ≠ 0)
    (hk : (n : ℤ) * f.order + k * g.order ≠ 0) :
    (n : LaurentSeries C) * g * euler f + (k : LaurentSeries C) * euler g * f ≠ 0 ∧
      ((n : LaurentSeries C) * g * euler f + (k : LaurentSeries C) * euler g * f).order =
        f.order + g.order := by
  set m := f.order
  set o := g.order
  set E1 := euler f - algebraMap C (LaurentSeries C) (m : C) * f
  set E2 := euler g - algebraMap C (LaurentSeries C) (o : C) * g
  have hsplit : (n : LaurentSeries C) * g * euler f + (k : LaurentSeries C) * euler g * f =
      algebraMap C (LaurentSeries C) (((n : ℤ) * m + k * o : ℤ) : C) * (f * g) +
        ((n : LaurentSeries C) * g * E1 + (k : LaurentSeries C) * E2 * f) := by
    simp only [E1, E2, map_intCast]; push_cast; ring
  have hmain : algebraMap C (LaurentSeries C) (((n : ℤ) * m + k * o : ℤ) : C) * (f * g) ≠ 0 :=
    mul_ne_zero ((_root_.map_ne_zero _).mpr (Int.cast_ne_zero.mpr hk)) (mul_ne_zero hf hg)
  have hmo : (algebraMap C (LaurentSeries C) (((n : ℤ) * m + k * o : ℤ) : C) * (f * g)).order =
      m + o := by
    rw [order_C_mul (Int.cast_ne_zero.mpr hk) (mul_ne_zero hf hg), HahnSeries.order_mul hf hg]
  have h1 : (n : LaurentSeries C) * g * E1 = 0 ∨ m + o < ((n : LaurentSeries C) * g * E1).order := by
    by_cases hn : (n : C) = 0
    · left; rw [show (n : LaurentSeries C) = algebraMap C _ (n : C) from (map_natCast _ n).symm,
        hn, map_zero, zero_mul, zero_mul]
    rw [mul_comm ((n : LaurentSeries C) * g)]
    have hng : (n : LaurentSeries C) * g ≠ 0 := by
      rw [show (n : LaurentSeries C) = algebraMap C _ (n : C) from (map_natCast _ n).symm]
      exact mul_ne_zero ((_root_.map_ne_zero _).mpr hn) hg
    exact lt_order_mul_of (euler_sub f) hng (b := o) (by
      rw [show (n : LaurentSeries C) = algebraMap C _ (n : C) from (map_natCast _ n).symm,
        order_C_mul hn hg])
  have h2 : (k : LaurentSeries C) * E2 * f = 0 ∨ m + o < ((k : LaurentSeries C) * E2 * f).order := by
    by_cases hk0 : (k : C) = 0
    · left; rw [show (k : LaurentSeries C) = algebraMap C _ (k : C) from (map_natCast _ k).symm,
        hk0, map_zero, zero_mul, zero_mul]
    have hE2 : (k : LaurentSeries C) * E2 = 0 ∨ o < ((k : LaurentSeries C) * E2).order := by
      have hs2 : E2 = 0 ∨ o < E2.order := euler_sub g
      rcases hs2 with h | h
      · left; rw [h, mul_zero]
      · by_cases hE20 : E2 = 0
        · left; rw [hE20, mul_zero]
        right
        rw [show (k : LaurentSeries C) = algebraMap C _ (k : C) from (map_natCast _ k).symm,
          order_C_mul hk0 hE20]
        exact h
    have := lt_order_mul_of hE2 hf (b := m) rfl
    rcases this with h | h
    · exact Or.inl h
    · right; rw [add_comm]; exact h
  have hrest : (n : LaurentSeries C) * g * E1 + (k : LaurentSeries C) * E2 * f = 0 ∨
      m + o < ((n : LaurentSeries C) * g * E1 + (k : LaurentSeries C) * E2 * f).order := by
    by_cases h0 : (n : LaurentSeries C) * g * E1 + (k : LaurentSeries C) * E2 * f = 0
    · exact Or.inl h0
    right
    have hmin := HahnSeries.min_order_le_order_add h0
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (by rw [h1, h2, add_zero]) h0
    · rw [h1, zero_add]; exact h2
    · rw [h2, add_zero]; exact h1
    · exact lt_of_lt_of_le (lt_min h1 h2) hmin
  rw [hsplit]
  have hrest' : (n : LaurentSeries C) * g * E1 + (k : LaurentSeries C) * E2 * f = 0 ∨
      (algebraMap C (LaurentSeries C) (((n : ℤ) * m + k * o : ℤ) : C) * (f * g)).order <
        ((n : LaurentSeries C) * g * E1 + (k : LaurentSeries C) * E2 * f).order := by
    rw [hmo]; exact hrest
  exact ⟨add_ne_zero_of_lt hmain hrest', by rw [order_add_of_lt hmain hrest', hmo]⟩

/-- `Φ(n·T·b′ + k·T′·b)·s_t·t = n·Φ(T)·E(Φ b) + k·E(Φ T)·Φ(b)`. -/
lemma expand_lopK (n k : ℕ) (s : LaurentSeries C) (hs : IsTransc s) (P b : RatFunc C) :
    expand s hs ((n : RatFunc C) * P * ratDeriv b + (k : RatFunc C) * ratDeriv P * b) * ld s * T =
      (n : LaurentSeries C) * expand s hs P * euler (expand s hs b) +
        (k : LaurentSeries C) * euler (expand s hs P) * expand s hs b := by
  simp only [euler, ld_expand, map_add, map_mul, map_natCast]
  ring

/-! ## H6′ -/

section H6

variable {L : Type u} [Field L] [Differential L] [Algebra C L] {inp : SupInput}

/-- The order of `T` at `x = α`: `0` off the roots, `1` at a (simple) root. -/
lemma order_expand_shift_Tc {c : SupCert} (hc : checkCurve inp c = true) (α : C) :
    0 ≤ (expand _ (isTransc_shift α) (Tc (C := C) inp)).order ∧
      (expand _ (isTransc_shift α) (Tc (C := C) inp)).order ≤ 1 := by
  rw [Tc_eq hc, expand_shift_poly]
  by_cases hα : (Tk (C := C) inp).eval α = 0
  · have hQ := cofacT_eval_ne hc hα
    rw [kap_taylor_Tk_root hc hα, HahnSeries.order_mul Hyp.T_ne_zero (kap_ne_zero ?_), order_T,
      order_kap_eq_zero (by rwa [taylor_coeff_zero])]
    · omega
    · intro h0; exact hQ (by rw [← taylor_coeff_zero, h0, Polynomial.coeff_zero])
  · rw [order_kap_eq_zero (by rwa [taylor_coeff_zero])]; omega

lemma Tk_natDegree_eq : (Tk (C := C) inp).natDegree = pdeg inp.T := by
  rw [Tk, natDegree_map_eq_of_injective (algebraMap ℚ C).injective, ← pdeg_eq]

/-- A monomial `psi(a)·y^j` as a sum over the basis. -/
lemma SupRealization.mono_sum (R : SupRealization inp C L) (a : RatFunc C) {j : ℕ}
    (hj : j < inp.n) :
    R.psi a * R.y ^ j =
      ∑ i ∈ Finset.range inp.n, R.psi (if i = j then a else 0) * R.y ^ i := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij]
  · intro h; exact absurd (Finset.mem_range.mpr hj) h

/-- **H6′** (ADR 0019, signed off; the degree bound). On a checked curve, if `v′ = (cp/T)·y^k`
(`cp` a polynomial, `0 < k < n`), then `v = a + b(x)·y^k` with `a ∈ C`, `b ∈ C[x]`,
`n·T·b′ + k·T′·b = n·cp`, and `deg b ≤ deg cp + 1 − deg T`. -/
theorem antideriv_poly_bound {inp : SupInput} {c : SupCert} (hc : checkCurve inp c = true)
    (R : SupRealization inp C L) {cp : Lvl 0} (hp : isPoly cp = true) {k : ℕ} (hk : k ∈ ks inp)
    {v : L} (hv : v′ = R.ev cp / R.ev inp.T * R.y ^ k) :
    ∃ (a : C) (b : Polynomial C),
      v = algebraMap C L a + (b.eval₂ (algebraMap C L) (R.ev (Lvl.x 0))) * R.y ^ k ∧
      (b = 0 ∨ (b.natDegree : ℤ) ≤ (pdeg cp : ℤ) + 1 - pdeg inp.T) ∧
      (inp.n : Polynomial C) * (Polynomial.map (algebraMap ℚ C) (Frac.toRFEquiv inp.T).num) *
          Polynomial.derivative b
        + (k : Polynomial C) *
          Polynomial.derivative (Polynomial.map (algebraMap ℚ C) (Frac.toRFEquiv inp.T).num) * b
        = (inp.n : Polynomial C) * Polynomial.map (algebraMap ℚ C) (Frac.toRFEquiv cp).num := by
  have hn3 := n_ge hc
  have hk1 : 1 ≤ k ∧ k < inp.n := by simp [ks, List.mem_range'] at hk; omega
  have hT0 := Tc_ne_zero (C := C) hc
  have hTe : R.psi (Tc (C := C) inp) ≠ 0 := (_root_.map_ne_zero R.psi).mpr hT0
  set cpk : C[X] := (numQ cp).map (algebraMap ℚ C)
  have hcp : iota (C := C) cp = algebraMap C[X] (RatFunc C) cpk := iota_poly hp
  set w : ℕ → RatFunc C := R.co hc v
  set D : ℕ → RatFunc C → RatFunc C := fun j a =>
    ratDeriv a + (j : RatFunc C) * ratDeriv (Tc inp) / ((inp.n : RatFunc C) * Tc inp) * a
  -- `v′` and `(cp/T)·y^k` in the basis
  have hv' : v′ = ∑ j ∈ Finset.range inp.n, R.psi (D j (w j)) * R.y ^ j := by
    conv_lhs => rw [R.decomp hc v]
    rw [map_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [R.deriv_mono hc]
  have hcy : R.ev cp / R.ev inp.T * R.y ^ k =
      ∑ j ∈ Finset.range inp.n, R.psi (if j = k then iota cp / Tc inp else 0) * R.y ^ j := by
    rw [← R.mono_sum _ hk1.2, R.ev_eq, R.ev_eq, map_div₀]; rfl
  have hcoef := R.decomp_unique hc (hv'.symm.trans (hv.trans hcy))
  -- the other components: `w j = 0` for `j ≠ k`, `j ≥ 1`; `w 0` constant
  have hconstj : ∀ j < inp.n, j ≠ k → ∃ γ : C, R.psi (w j) * R.y ^ j = algebraMap C L γ := by
    intro j hj hjk
    have h0 : (R.psi (w j) * R.y ^ j)′ = 0 := by
      rw [R.deriv_mono hc]
      have := hcoef j hj
      simp only [D, hjk, if_false] at this
      rw [this, map_zero, zero_mul]
    obtain ⟨γ, hγ⟩ := R.constants _ h0
    exact ⟨γ, hγ.symm⟩
  have hwj : ∀ j < inp.n, j ≠ k → 1 ≤ j → w j = 0 := by
    intro j hj hjk hj1
    obtain ⟨γ, hγ⟩ := hconstj j hj hjk
    rw [R.mono_sum _ hj, ← R.psi_C, ← mul_one (R.psi (RatFunc.C γ)), ← pow_zero R.y,
      R.mono_sum _ (by omega)] at hγ
    have := R.decomp_unique hc hγ j hj
    simpa [show j ≠ 0 by omega] using this
  obtain ⟨a, ha⟩ : ∃ a : C, R.psi (w 0) = algebraMap C L a := by
    obtain ⟨γ, hγ⟩ := hconstj 0 (by omega) (by omega)
    exact ⟨γ, by simpa using hγ⟩
  set b := w k
  have hvb : v = algebraMap C L a + R.psi b * R.y ^ k := by
    conv_lhs => rw [R.decomp hc v]
    have hterm : ∀ j ∈ Finset.range inp.n, R.psi (w j) * R.y ^ j =
        (if j = 0 then algebraMap C L a else 0) + (if j = k then R.psi b * R.y ^ k else 0) := by
      intro j hj
      rw [Finset.mem_range] at hj
      by_cases hj0 : j = 0
      · subst hj0; simp [show (0 : ℕ) ≠ k by omega, ha]
      by_cases hjk : j = k
      · subst hjk; simp [hj0, b]
      · rw [hwj j hj hjk (by omega)]; simp [hj0, hjk]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega)),
      if_pos (Finset.mem_range.mpr hk1.2)]
  -- the equation for `b`
  have hDk : D k b = iota cp / Tc inp := by rw [hcoef k hk1.2, if_pos rfl]
  simp only [D] at hDk
  have heq : (inp.n : RatFunc C) * Tc inp * ratDeriv b + (k : RatFunc C) * ratDeriv (Tc inp) * b =
      (inp.n : RatFunc C) * iota (C := C) cp := by
    have hn0 : (inp.n : RatFunc C) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp at hDk
    linear_combination hDk
  have hn0 : (inp.n : C) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  -- `b` is a polynomial
  obtain ⟨bq, hbq⟩ := poly_of_no_finite_poles b fun α hb0 => by
    by_contra hneg
    rw [not_le] at hneg
    have hf : expand _ (isTransc_shift α) b ≠ 0 := (_root_.map_ne_zero _).mpr hb0
    have hg : expand _ (isTransc_shift α) (Tc (C := C) inp) ≠ 0 := (_root_.map_ne_zero _).mpr hT0
    obtain ⟨ho0, ho1⟩ := order_expand_shift_Tc hc α
    set m := (expand _ (isTransc_shift α) b).order
    set o := (expand _ (isTransc_shift α) (Tc (C := C) inp)).order
    have hcond : (inp.n : ℤ) * m + k * o ≠ 0 := by
      have h1 : (inp.n : ℤ) * m ≤ -(inp.n : ℤ) := by nlinarith
      have h2 : (k : ℤ) * o ≤ k := by nlinarith
      have h3 : (k : ℤ) < inp.n := by exact_mod_cast hk1.2
      omega
    obtain ⟨hX0, hXo⟩ := comboN_order inp.n k hf hg hcond
    have hX := expand_lopK inp.n k _ (isTransc_shift α) (Tc inp) b
    rw [heq, ld_shift, mul_one, hcp, ← map_natCast (algebraMap C[X] (RatFunc C)), ← map_mul] at hX
    rw [← hX] at hX0 hXo
    rcases order_expand_shift_poly_nonneg α (q := (inp.n : C[X]) * cpk) with h0 | h0
    · rw [h0, zero_mul] at hX0; exact hX0 rfl
    · have hne : expand _ (isTransc_shift α)
          (algebraMap C[X] (RatFunc C) ((inp.n : C[X]) * cpk)) ≠ 0 := by
        intro h1; rw [h1, zero_mul] at hX0; exact hX0 rfl
      rw [HahnSeries.order_mul hne Hyp.T_ne_zero, order_T] at hXo
      omega
  rw [hbq] at hvb
  rw [hbq, hcp, Tc_eq hc, ratDeriv_algebraMap, ratDeriv_algebraMap,
    ← map_natCast (algebraMap C[X] (RatFunc C)), ← map_natCast (algebraMap C[X] (RatFunc C)) k,
    ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_add] at heq
  have heq' := RatFunc.algebraMap_injective C heq
  have hTkeq : Polynomial.map (algebraMap ℚ C) (Frac.toRFEquiv inp.T).num = Tk inp := by
    rw [toRFEquiv_eq, toRF_num]; rfl
  have hcpeq : Polynomial.map (algebraMap ℚ C) (Frac.toRFEquiv cp).num = cpk := by
    rw [toRFEquiv_eq, toRF_num]
  refine ⟨a, bq, ?_, ?_, ?_⟩
  · rw [hvb, R.psi_algebraMap, aeval_def]; rfl
  · -- the degree, at `x = t⁻¹`
    by_cases hb0 : bq = 0
    · exact Or.inl hb0
    right
    have hf : expand T⁻¹ isTransc_inv (algebraMap C[X] (RatFunc C) bq) ≠ 0 :=
      (_root_.map_ne_zero _).mpr ((map_ne_zero_iff _ (RatFunc.algebraMap_injective C)).mpr hb0)
    have hg : expand T⁻¹ isTransc_inv (Tc (C := C) inp) ≠ 0 := (_root_.map_ne_zero _).mpr hT0
    have hfo := order_expand_inv_poly (C := C) hb0
    have hgo : (expand T⁻¹ isTransc_inv (Tc (C := C) inp)).order = -(pdeg inp.T : ℤ) := by
      rw [Tc_eq hc, order_expand_inv_poly (Tk_ne_zero hc), Tk_natDegree_eq]
    have hd2 : 2 ≤ pdeg inp.T := by
      simp only [checkCurve, Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1.1.1.2
    have hcond : (inp.n : ℤ) * (expand T⁻¹ isTransc_inv (algebraMap C[X] (RatFunc C) bq)).order +
        k * (expand T⁻¹ isTransc_inv (Tc (C := C) inp)).order ≠ 0 := by
      rw [hfo, hgo]
      have h1 : (0 : ℤ) ≤ (inp.n : ℤ) * bq.natDegree := by positivity
      have h2 : (2 : ℤ) ≤ (k : ℤ) * pdeg inp.T := by
        have : (1 : ℤ) ≤ k := by exact_mod_cast hk1.1
        have : (2 : ℤ) ≤ pdeg inp.T := by exact_mod_cast hd2
        nlinarith
      nlinarith
    obtain ⟨hX0, hXo⟩ := comboN_order inp.n k hf hg hcond
    have hX := expand_lopK inp.n k T⁻¹ isTransc_inv (Tc inp) (algebraMap C[X] (RatFunc C) bq)
    rw [Tc_eq hc, ratDeriv_algebraMap, ratDeriv_algebraMap,
      ← map_natCast (algebraMap C[X] (RatFunc C)), ← map_natCast (algebraMap C[X] (RatFunc C)) k,
      ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_add, heq', ← Tc_eq hc] at hX
    rw [← hX] at hX0 hXo
    have hcpk : (inp.n : C[X]) * cpk ≠ 0 := by
      intro h0; rw [h0, map_zero, map_zero, zero_mul, zero_mul] at hX0; exact hX0 rfl
    have hcpo := order_expand_inv_poly (C := C) hcpk
    have hT2 : (ld (T⁻¹ : LaurentSeries C)).order = -2 := by
      rw [ld_T_inv, HahnSeries.order_neg, order_T_inv_pow]; rfl
    have hT2' : ld (T⁻¹ : LaurentSeries C) ≠ 0 := by
      rw [ld_T_inv]; exact neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero Hyp.T_ne_zero))
    rw [HahnSeries.order_mul (mul_ne_zero ((_root_.map_ne_zero _).mpr
        ((map_ne_zero_iff _ (RatFunc.algebraMap_injective C)).mpr hcpk)) hT2') Hyp.T_ne_zero,
      HahnSeries.order_mul ((_root_.map_ne_zero _).mpr
        ((map_ne_zero_iff _ (RatFunc.algebraMap_injective C)).mpr hcpk)) hT2',
      hcpo, hT2, order_T, hfo, hgo] at hXo
    have hdegn : ((inp.n : C[X]) * cpk).natDegree = pdeg cp := by
      rw [show (inp.n : C[X]) = Polynomial.C (inp.n : C) from (map_natCast Polynomial.C _).symm,
        natDegree_C_mul hn0, natDegree_map_eq_of_injective (algebraMap ℚ C).injective, pdeg_eq]
    rw [hdegn] at hXo
    omega
  · rw [hTkeq, hcpeq]
    exact heq'

end H6

end Risch.Super
