import Risch.Hyp.Liouville

/-!
# ADR 0011 S3: H6, the pole and degree bound

**H6** (`antideriv_poly_bound`, signed off): with a checked curve and a polynomial `c`, if
`v′ = c/y` then `v = a + b·y` with `a ∈ C`, `b ∈ C[x]`, `2P·b′ + P′·b = 2c` and
`deg b ≤ deg c + 1 − deg P`.

The pole and degree arguments all use one coefficient identity in `C((t))`: with the Euler
operator `E f = t·f_t` (`(E f)ₙ = n·fₙ`), for `f, g` of orders `m, k`,
`2g·E f + E g·f` has order `m + k` and leading coefficient `(2m + k)·f_m·g_k` when `2m + k ≠ 0`.
- a pole of order `−m > 0` of `b` at `x = α` with `P(α) ≠ 0` (`k = 0`) or a simple root (`k = 1`)
  gives a pole of `2P·b′ + P′·b` there, which a polynomial does not have;
- at `x = t⁻¹`, `m = −deg b`, `k = −deg P`: `deg(2P·b′ + P′·b) = deg b + deg P − 1`.
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Hyp

open Risch Polynomial Laurent HahnSeries
open scoped Differential

variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]

/-! ## Orders of sums; the Euler operator -/

lemma add_ne_zero_of_lt {x y : LaurentSeries C} (hx : x ≠ 0) (h : y = 0 ∨ x.order < y.order) :
    x + y ≠ 0 := by
  have hy : y.coeff x.order = 0 := by
    rcases h with rfl | h
    · rfl
    · exact HahnSeries.coeff_eq_zero_of_lt_order h
  intro h0
  have := congrArg (fun f => f.coeff x.order) h0
  simp only [HahnSeries.coeff_add, hy, add_zero, HahnSeries.coeff_zero] at this
  exact HahnSeries.coeff_order_eq_zero.not.mpr hx this

lemma order_add_of_lt {x y : LaurentSeries C} (hx : x ≠ 0) (h : y = 0 ∨ x.order < y.order) :
    (x + y).order = x.order := by
  have hy : y.coeff x.order = 0 := by
    rcases h with rfl | h
    · rfl
    · exact HahnSeries.coeff_eq_zero_of_lt_order h
  have hxy : x + y ≠ 0 := by
    intro h0
    have := congrArg (fun f => f.coeff x.order) h0
    simp only [HahnSeries.coeff_add, hy, add_zero, HahnSeries.coeff_zero] at this
    exact HahnSeries.coeff_order_eq_zero.not.mpr hx this
  apply le_antisymm
  · apply HahnSeries.order_le_of_coeff_ne_zero
    rw [HahnSeries.coeff_add, hy, add_zero]
    exact HahnSeries.coeff_order_eq_zero.not.mpr hx
  · apply le_order_of hxy
    intro n hn
    rw [HahnSeries.coeff_add, HahnSeries.coeff_eq_zero_of_lt_order hn, zero_add]
    rcases h with rfl | h
    · exact HahnSeries.coeff_zero
    · exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)

/-- The Euler operator `t·f_t`. -/
noncomputable def euler (f : LaurentSeries C) : LaurentSeries C := T * ld f

lemma euler_coeff (f : LaurentSeries C) (n : ℤ) : (euler f).coeff n = (n : C) * f.coeff n := by
  rw [euler, T, HahnSeries.coeff_single_mul, one_mul, ld, Laurent.coeff_derivative]
  congr 2 <;> ring_nf

/-- `E f − m·f` vanishes below and at the order `m` of `f`. -/
lemma euler_sub (f : LaurentSeries C) :
    euler f - algebraMap C (LaurentSeries C) (f.order : C) * f = 0 ∨
      f.order < (euler f - algebraMap C (LaurentSeries C) (f.order : C) * f).order := by
  by_cases h0 : euler f - algebraMap C (LaurentSeries C) (f.order : C) * f = 0
  · exact Or.inl h0
  right
  have hc : ∀ n ≤ f.order,
      (euler f - algebraMap C (LaurentSeries C) (f.order : C) * f).coeff n = 0 := fun n hn => by
    rw [HahnSeries.coeff_sub, euler_coeff, algebraMap_laurent, HahnSeries.C_apply,
      HahnSeries.coeff_single_mul, sub_zero]
    rcases lt_or_eq_of_le hn with h | rfl
    · rw [HahnSeries.coeff_eq_zero_of_lt_order h]; ring
    · ring
  by_contra hle
  rw [not_lt] at hle
  exact HahnSeries.coeff_order_eq_zero.not.mpr h0 (hc _ hle)

lemma order_C_mul {a : C} (ha : a ≠ 0) {f : LaurentSeries C} (hf : f ≠ 0) :
    (algebraMap C (LaurentSeries C) a * f).order = f.order := by
  rw [algebraMap_laurent, HahnSeries.order_mul _ hf, HahnSeries.order_C, zero_add]
  rw [HahnSeries.C_apply]; exact HahnSeries.single_ne_zero ha

lemma lt_order_mul_of {x y : LaurentSeries C} {a b : ℤ} (hx : x = 0 ∨ a < x.order) (hy : y ≠ 0)
    (hb : b = y.order) : x * y = 0 ∨ a + b < (x * y).order := by
  rcases hx with rfl | hx
  · left; rw [zero_mul]
  by_cases hx0 : x = 0
  · left; rw [hx0, zero_mul]
  right; rw [HahnSeries.order_mul hx0 hy]; omega

/-- **The coefficient identity**: `2g·E f + E g·f` has order `ord f + ord g`, when
`2·ord f + ord g ≠ 0`. -/
lemma combo_order {f g : LaurentSeries C} (hf : f ≠ 0) (hg : g ≠ 0)
    (hk : 2 * f.order + g.order ≠ 0) :
    2 * g * euler f + euler g * f ≠ 0 ∧
      (2 * g * euler f + euler g * f).order = f.order + g.order := by
  set m := f.order
  set k := g.order
  set E1 := euler f - algebraMap C (LaurentSeries C) (m : C) * f
  set E2 := euler g - algebraMap C (LaurentSeries C) (k : C) * g
  have hsplit : 2 * g * euler f + euler g * f =
      algebraMap C (LaurentSeries C) ((2 * m + k : ℤ) : C) * (f * g) + (2 * g * E1 + E2 * f) := by
    simp only [E1, E2, map_intCast]; push_cast; ring
  have hmain : algebraMap C (LaurentSeries C) ((2 * m + k : ℤ) : C) * (f * g) ≠ 0 :=
    mul_ne_zero ((_root_.map_ne_zero _).mpr (Int.cast_ne_zero.mpr hk)) (mul_ne_zero hf hg)
  have hmo : (algebraMap C (LaurentSeries C) ((2 * m + k : ℤ) : C) * (f * g)).order = m + k := by
    rw [order_C_mul (Int.cast_ne_zero.mpr hk) (mul_ne_zero hf hg), HahnSeries.order_mul hf hg]
  have two : (2 : LaurentSeries C) = algebraMap C (LaurentSeries C) 2 := (map_ofNat _ 2).symm
  have two0 : (2 : LaurentSeries C) ≠ 0 := by
    rw [two]; exact (_root_.map_ne_zero _).mpr two_ne_zero
  have h1 : 2 * g * E1 = 0 ∨ m + k < (2 * g * E1).order := by
    rw [mul_comm (2 * g)]
    have := lt_order_mul_of (euler_sub f) (mul_ne_zero two0 hg) (b := k) (by
      rw [two, order_C_mul two_ne_zero hg])
    exact this
  have h2 : E2 * f = 0 ∨ m + k < (E2 * f).order := by
    have := lt_order_mul_of (euler_sub g) hf (b := m) rfl
    rcases this with h | h
    · exact Or.inl h
    · right; rw [add_comm]; exact h
  have hrest : 2 * g * E1 + E2 * f = 0 ∨ m + k < (2 * g * E1 + E2 * f).order := by
    by_cases h0 : 2 * g * E1 + E2 * f = 0
    · exact Or.inl h0
    right
    have hmin := HahnSeries.min_order_le_order_add h0
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (by rw [h1, h2, add_zero]) h0
    · rw [h1, zero_add]; exact h2
    · rw [h2, add_zero]; exact h1
    · exact lt_of_lt_of_le (lt_min h1 h2) hmin
  rw [hsplit]
  have hrest' : 2 * g * E1 + E2 * f = 0 ∨
      (algebraMap C (LaurentSeries C) ((2 * m + k : ℤ) : C) * (f * g)).order <
        (2 * g * E1 + E2 * f).order := by
    rw [hmo]; exact hrest
  exact ⟨add_ne_zero_of_lt hmain hrest', by rw [order_add_of_lt hmain hrest', hmo]⟩

/-! ## Expansions of `2P·b′ + P′·b` -/

lemma order_nonneg_of_ld_eq_zero {f : LaurentSeries C} (h : ld f = 0) : 0 ≤ f.order := by
  apply order_nonneg_of
  intro n hn
  have := congrArg (fun g => g.coeff (n - 1)) h
  simp only [ld, Laurent.coeff_derivative, HahnSeries.coeff_zero, sub_add_cancel] at this
  rcases mul_eq_zero.mp this with h0 | h0
  · exfalso; rw [Int.cast_eq_zero] at h0; omega
  · exact h0

/-- `Φ(2P·b′ + P′·b)·s_t·t = 2·Φ(P)·E(Φ b) + E(Φ P)·Φ(b)`. -/
lemma expand_lop (s : LaurentSeries C) (hs : IsTransc s) (P b : RatFunc C) :
    expand s hs (2 * P * ratDeriv b + ratDeriv P * b) * ld s * T =
      2 * expand s hs P * euler (expand s hs b) + euler (expand s hs P) * expand s hs b := by
  simp only [euler, ld_expand, map_add, map_mul, map_ofNat]
  ring

lemma order_expand_inv_poly {q : C[X]} (hq : q ≠ 0) :
    (expand T⁻¹ isTransc_inv (algebraMap C[X] (RatFunc C) q)).order = -(q.natDegree : ℤ) := by
  rw [expand_algebraMap, aeval_inv, HahnSeries.order_mul (kap_ne_zero ?_)
    (pow_ne_zero _ (inv_ne_zero T_ne_zero)), order_T_inv_pow, order_kap_eq_zero, zero_add]
  · rw [coeff_zero_reverse, ne_eq, Polynomial.leadingCoeff_eq_zero]; exact hq
  · intro h0
    have := coeff_zero_reverse q
    rw [h0, Polynomial.coeff_zero, eq_comm, Polynomial.leadingCoeff_eq_zero] at this
    exact hq this

lemma order_expand_shift_poly_nonneg (α : C) {q : C[X]} :
    expand _ (isTransc_shift α) (algebraMap C[X] (RatFunc C) q) = 0 ∨
      0 ≤ (expand _ (isTransc_shift α) (algebraMap C[X] (RatFunc C) q)).order := by
  right
  rw [expand_shift_poly, kap_eq]
  exact order_ofPowerSeries_nonneg _

/-- A rational function with no pole at any `x = α` is a polynomial. -/
lemma poly_of_no_finite_poles (b : RatFunc C)
    (h : ∀ α : C, b ≠ 0 → 0 ≤ (expand _ (isTransc_shift α) b).order) :
    ∃ q : C[X], b = algebraMap C[X] (RatFunc C) q := by
  by_cases hb : b = 0
  · exact ⟨0, by rw [hb, map_zero]⟩
  set n := b.num
  set d := b.denom
  have hd0 : d ≠ 0 := RatFunc.denom_ne_zero b
  have hn0 : n ≠ 0 := RatFunc.num_ne_zero hb
  have hcop : IsCoprime n d := RatFunc.isCoprime_num_denom b
  have hbe : b = algebraMap C[X] (RatFunc C) n / algebraMap C[X] (RatFunc C) d :=
    (RatFunc.num_div_denom b).symm
  have hd : d.natDegree = 0 := by
    by_contra hdeg
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root d (by
      rw [Polynomial.degree_eq_natDegree hd0]; exact_mod_cast hdeg)
    have hnα : n.eval α ≠ 0 := by
      intro h0
      exact not_isUnit_X_sub_C α (hcop.isUnit_of_dvd' (dvd_iff_isRoot.mpr h0)
        (dvd_iff_isRoot.mpr hα))
    have h1 := h α hb
    rw [hbe, map_div₀, expand_shift_poly, expand_shift_poly] at h1
    have htd : taylor α d ≠ 0 := fun h0 => hd0 (taylor_injective α (by rw [h0, map_zero]))
    have hkn := order_kap_eq_zero (q := taylor α n) (by rwa [taylor_coeff_zero])
    have hkd := order_kap_pos htd (by rw [taylor_coeff_zero]; exact hα)
    rw [order_div (kap_ne_zero fun h0 => hn0 (taylor_injective α (by rw [h0, map_zero])))
      (kap_ne_zero htd), hkn] at h1
    omega
  have hd1 : d = 1 := (RatFunc.monic_denom b).natDegree_eq_zero.mp hd
  exact ⟨n, by rw [hbe, hd1, map_one, div_one]⟩

/-! ## H6 -/

section H6

variable {L : Type u} [Field L] [Differential L] [Algebra C L]

/-- The order of `P` at `x = α`: `0` off the roots, `1` at a (simple) root. -/
lemma order_expand_shift_Pc {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true) (α : C) :
    0 ≤ (expand _ (isTransc_shift α) (Pc (C := C) inp)).order ∧
      (expand _ (isTransc_shift α) (Pc (C := C) inp)).order ≤ 1 := by
  rw [Pc_eq' hc, expand_shift_poly]
  by_cases hα : (Pk (C := C) inp).eval α = 0
  · have hQ := cofac_eval_ne hc hα
    rw [kap_taylor_Pk_root hc hα, HahnSeries.order_mul T_ne_zero (kap_ne_zero ?_), order_T,
      order_kap_eq_zero (by rwa [taylor_coeff_zero])]
    · omega
    · intro h0; exact hQ (by rw [← taylor_coeff_zero, h0, Polynomial.coeff_zero])
  · rw [order_kap_eq_zero (by rwa [taylor_coeff_zero])]; omega

/-- **H6** (ADR 0011, signed off; the pole and degree bound). With a checked curve and a
polynomial `cp`: if `v′ = cp/y` for some `v ∈ L`, then `v = a + b(x)·y` with `a` constant and `b`
a polynomial over `C` with `2P·b′ + P′·b = 2·cp` and `deg b ≤ deg cp + 1 − deg P` (or `b = 0`). -/
theorem antideriv_poly_bound {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true)
    (R : HypRealization inp C L) {cp : Lvl 0} (hp : isPoly cp = true) {v : L}
    (hv : v′ = R.ev cp / R.y) :
    ∃ (a : C) (b : Polynomial C),
      v = algebraMap C L a + (b.eval₂ (algebraMap C L) (R.ev (Lvl.x 0))) * R.y ∧
      (b = 0 ∨ (b.natDegree : ℤ) ≤ (pdeg cp : ℤ) + 1 - pdeg inp.P) ∧
      2 * (Polynomial.map (algebraMap ℚ C) (Frac.toRFEquiv inp.P).num) * Polynomial.derivative b
        + Polynomial.derivative (Polynomial.map (algebraMap ℚ C) (Frac.toRFEquiv inp.P).num) * b
        = 2 * Polynomial.map (algebraMap ℚ C) (Frac.toRFEquiv cp).num := by
  have hP0 := Pc_ne_zero (C := C) hc
  have hy0 : R.y ≠ 0 := by
    intro h0; apply (_root_.map_ne_zero R.psi).mpr hP0; rw [← R.y_sq, h0]; ring
  have hz := R.co_spec hc v
  set a := (R.co hc v).1
  set b := (R.co hc v).2
  set cpk : C[X] := (numQ cp).map (algebraMap ℚ C)
  have hcp : iota (C := C) cp = algebraMap C[X] (RatFunc C) cpk := iota_poly hp
  -- `v′` and `cp/y` in the basis
  have hv' : v′ = R.psi (ratDeriv a) +
      R.psi (ratDeriv b + b * (ratDeriv (Pc inp) / (2 * Pc inp))) * R.y := by
    rw [hz, Derivation.map_add, Derivation.leibniz, R.psi_deriv, R.psi_deriv, R.y_deriv hc,
      smul_eq_mul, smul_eq_mul, map_add, map_mul]
    ring
  have hcy : R.ev cp / R.y = R.psi 0 + R.psi (iota cp / Pc inp) * R.y := by
    have hPe : R.psi (Pc (C := C) inp) ≠ 0 := (_root_.map_ne_zero R.psi).mpr hP0
    rw [R.ev_eq, map_zero, zero_add, map_div₀, ← R.y_sq]
    field_simp
  obtain ⟨ha, hb⟩ := R.decomp_unique hc (hv'.symm.trans (hv.trans hcy))
  have heq : 2 * Pc inp * ratDeriv b + ratDeriv (Pc inp) * b = 2 * iota (C := C) cp := by
    field_simp at hb
    linear_combination hb
  -- `a` is a constant
  obtain ⟨k, hk⟩ := ratFunc_const a
    (fun α _ => order_nonneg_of_ld_eq_zero (by rw [ld_expand, ha, map_zero, zero_mul]))
    (fun _ => order_nonneg_of_ld_eq_zero (by rw [ld_expand, ha, map_zero, zero_mul]))
  -- `b` is a polynomial
  obtain ⟨bq, hbq⟩ := poly_of_no_finite_poles b fun α hb0 => by
    by_contra hneg
    rw [not_le] at hneg
    have hf : expand _ (isTransc_shift α) b ≠ 0 := (_root_.map_ne_zero _).mpr hb0
    have hg : expand _ (isTransc_shift α) (Pc (C := C) inp) ≠ 0 := (_root_.map_ne_zero _).mpr hP0
    obtain ⟨hk0, hk1⟩ := order_expand_shift_Pc hc α
    obtain ⟨hX0, hXo⟩ := combo_order hf hg (by omega)
    have hX := expand_lop _ (isTransc_shift α) (Pc inp) b
    rw [heq, ld_shift, mul_one, hcp, ← map_ofNat (algebraMap C[X] (RatFunc C)) 2, ← map_mul] at hX
    rw [← hX] at hX0 hXo
    rcases order_expand_shift_poly_nonneg α (q := 2 * cpk) with h0 | h0
    · rw [h0, zero_mul] at hX0; exact hX0 rfl
    · have hne : expand _ (isTransc_shift α) (algebraMap C[X] (RatFunc C) (2 * cpk)) ≠ 0 := by
        intro h1; rw [h1, zero_mul] at hX0; exact hX0 rfl
      rw [HahnSeries.order_mul hne T_ne_zero, order_T] at hXo
      omega
  rw [hk, hbq] at hz
  rw [hbq, hcp, Pc_eq' hc, ratDeriv_algebraMap, ratDeriv_algebraMap,
    ← map_ofNat (algebraMap C[X] (RatFunc C)) 2, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
    ← map_add] at heq
  have heq' := RatFunc.algebraMap_injective C heq
  have hPkeq : Polynomial.map (algebraMap ℚ C) (Frac.toRFEquiv inp.P).num = Pk inp := by
    rw [toRFEquiv_eq, toRF_num]; rfl
  have hcpeq : Polynomial.map (algebraMap ℚ C) (Frac.toRFEquiv cp).num = cpk := by
    rw [toRFEquiv_eq, toRF_num]
  refine ⟨k, bq, ?_, ?_, ?_⟩
  · rw [hz, R.psi_C, R.psi_algebraMap, aeval_def]; rfl
  · -- the degree, at `x = t⁻¹`
    by_cases hb0 : bq = 0
    · exact Or.inl hb0
    right
    have hf : expand T⁻¹ isTransc_inv (algebraMap C[X] (RatFunc C) bq) ≠ 0 :=
      (_root_.map_ne_zero _).mpr ((map_ne_zero_iff _ (RatFunc.algebraMap_injective C)).mpr hb0)
    have hg : expand T⁻¹ isTransc_inv (Pc (C := C) inp) ≠ 0 := (_root_.map_ne_zero _).mpr hP0
    have hfo := order_expand_inv_poly (C := C) hb0
    have hgo : (expand T⁻¹ isTransc_inv (Pc (C := C) inp)).order = -(pdeg inp.P : ℤ) := by
      rw [Pc_eq' hc, order_expand_inv_poly (Pk_ne_zero hc), Pk_natDegree_eq]
    have hd3 : 3 ≤ pdeg inp.P := by
      simp only [checkCurve, Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1.1.1.2
    obtain ⟨hX0, hXo⟩ := combo_order hf hg (by rw [hfo, hgo]; omega)
    have hX := expand_lop T⁻¹ isTransc_inv (Pc inp) (algebraMap C[X] (RatFunc C) bq)
    rw [Pc_eq' hc, ratDeriv_algebraMap, ratDeriv_algebraMap,
      ← map_ofNat (algebraMap C[X] (RatFunc C)) 2, ← map_mul, ← map_mul, ← map_mul,
      ← map_add, heq', ← Pc_eq' hc] at hX
    rw [← hX] at hX0 hXo
    have hcpk : 2 * cpk ≠ 0 := by
      intro h0; rw [h0, map_zero, map_zero, zero_mul, zero_mul] at hX0; exact hX0 rfl
    have hcpo := order_expand_inv_poly (C := C) hcpk
    have hT2 : (ld (T⁻¹ : LaurentSeries C)).order = -2 := by
      rw [ld_T_inv, HahnSeries.order_neg, order_T_inv_pow]; rfl
    have hT2' : ld (T⁻¹ : LaurentSeries C) ≠ 0 := by
      rw [ld_T_inv]; exact neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero T_ne_zero))
    rw [HahnSeries.order_mul (mul_ne_zero ((_root_.map_ne_zero _).mpr
        ((map_ne_zero_iff _ (RatFunc.algebraMap_injective C)).mpr hcpk)) hT2') T_ne_zero,
      HahnSeries.order_mul ((_root_.map_ne_zero _).mpr
        ((map_ne_zero_iff _ (RatFunc.algebraMap_injective C)).mpr hcpk)) hT2',
      hcpo, hT2, order_T, hfo, hgo] at hXo
    have hdeg2 : (2 * cpk).natDegree = pdeg cp := by
      rw [show (2 : C[X]) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm,
        natDegree_C_mul two_ne_zero, natDegree_map_eq_of_injective (algebraMap ℚ C).injective,
        pdeg_eq]
    rw [hdeg2] at hXo
    omega
  · rw [hPkeq, hcpeq]
    exact heq'

end H6

end Risch.Hyp
