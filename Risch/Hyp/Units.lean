import Risch.Hyp.ResInf

/-!
# ADR 0011 S2: no zeros or poles at the explicit places ⇒ constant

`w = a + b·y` with `ord φ_p(w) = 0` at every explicit place `p` and its sign change is a constant
(decision 6, review R5 b: the two places over `∞` for even `deg P` are used separately):
- `a = (φ_p w + φ_{p̄} w)/2` and `b·y = (φ_p w − φ_{p̄} w)/2` have no poles;
- a rational function with no poles at any `x = α` and at `∞` is a constant (`ratFunc_const`);
- `b²P` is then a constant, and `ord_α(b²P)` is odd at a root `α` of `P`, so `b = 0`.
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Hyp

open Risch Polynomial Laurent HahnSeries

variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]

/-! ## Orders -/

lemma le_order_of {f : LaurentSeries C} (hf : f ≠ 0) {a : ℤ} (h : ∀ n : ℤ, n < a → f.coeff n = 0) :
    a ≤ f.order := by
  by_contra hlt
  exact HahnSeries.coeff_order_eq_zero.not.mpr hf (h _ (not_le.mp hlt))

lemma order_T_inv_pow (k : ℕ) : ((T⁻¹ : LaurentSeries C) ^ k).order = -(k : ℤ) := by
  rw [T_inv_pow_eq, HahnSeries.order_single one_ne_zero]

lemma order_T : (T : LaurentSeries C).order = 1 := by
  rw [T, HahnSeries.order_single one_ne_zero]

lemma order_kap_eq_zero {q : C[X]} (hq : q.coeff 0 ≠ 0) : (kap q).order = 0 := by
  rw [kap_eq]; apply order_ofPowerSeries_eq_zero; rwa [ofPS_coe_constantCoeff]

lemma order_kap_pos {q : C[X]} (hq0 : q ≠ 0) (hq : q.coeff 0 = 0) : 1 ≤ (kap q).order := by
  obtain ⟨r, rfl⟩ : X ∣ q := X_dvd_iff.mpr hq
  have hr : r ≠ 0 := by rintro rfl; simp at hq0
  rw [map_mul, kap, aeval_X, ← kap, HahnSeries.order_mul T_ne_zero (kap_ne_zero hr), order_T]
  have := order_ofPowerSeries_nonneg (C := C) (r : PowerSeries C)
  rw [← kap_eq] at this
  omega

lemma order_sq2 {f : LaurentSeries C} (hf : f ≠ 0) : (sq2 f).order = 2 * f.order := by
  have hf2 : sq2 f ≠ 0 := (_root_.map_ne_zero _).mpr hf
  apply le_antisymm
  · apply HahnSeries.order_le_of_coeff_ne_zero
    change (HahnSeries.embDomain _ f).coeff (2 * f.order) ≠ 0
    rw [show 2 * f.order = (⟨⟨AddMonoidHom.mulLeft (2 : ℤ), mul_right_injective₀ two_ne_zero⟩,
      fun {a b} => by simp only [Function.Embedding.coeFn_mk, AddMonoidHom.coe_mulLeft]; omega⟩ :
        ℤ ↪o ℤ) f.order from rfl, HahnSeries.embDomain_coeff]
    exact HahnSeries.coeff_order_eq_zero.not.mpr hf
  · apply le_order_of hf2
    intro n hn
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ho
    · change (HahnSeries.embDomain _ f).coeff (k + k) = 0
      rw [show k + k = (⟨⟨AddMonoidHom.mulLeft (2 : ℤ), mul_right_injective₀ two_ne_zero⟩,
        fun {a b} => by simp only [Function.Embedding.coeFn_mk, AddMonoidHom.coe_mulLeft]; omega⟩ :
          ℤ ↪o ℤ) k by simp; ring, HahnSeries.embDomain_coeff]
      exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
    · exact sq2_coeff_odd f ho

lemma order_inv {f : LaurentSeries C} (hf : f ≠ 0) : (f⁻¹).order = -f.order := by
  have h := HahnSeries.order_mul hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf, HahnSeries.order_one] at h
  omega

lemma order_div {f g : LaurentSeries C} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f / g).order = f.order - g.order := by
  rw [div_eq_mul_inv, HahnSeries.order_mul hf (inv_ne_zero hg), order_inv hg]; ring

/-! ## A rational function without poles is a constant -/

lemma expand_shift_poly (α : C) (q : C[X]) :
    expand _ (isTransc_shift α) (algebraMap C[X] (RatFunc C) q) = kap (taylor α q) := by
  rw [expand_algebraMap, aeval_shift]

/-- A rational function with no pole at any `x = α` and at `∞` is a constant. -/
lemma ratFunc_const (a : RatFunc C)
    (hfin : ∀ α : C, a ≠ 0 → 0 ≤ (expand _ (isTransc_shift α) a).order)
    (hinf : a ≠ 0 → 0 ≤ (expand T⁻¹ isTransc_inv a).order) : ∃ c, a = RatFunc.C c := by
  by_cases ha : a = 0
  · exact ⟨0, by rw [ha, map_zero]⟩
  set n := a.num
  set d := a.denom
  have hd0 : d ≠ 0 := RatFunc.denom_ne_zero a
  have hn0 : n ≠ 0 := RatFunc.num_ne_zero ha
  have hcop : IsCoprime n d := RatFunc.isCoprime_num_denom a
  have hae : a = algebraMap C[X] (RatFunc C) n / algebraMap C[X] (RatFunc C) d :=
    (RatFunc.num_div_denom a).symm
  -- no finite poles: `d` has no root
  have hd : d.natDegree = 0 := by
    by_contra hdeg
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root d (by
      rw [Polynomial.degree_eq_natDegree hd0]; exact_mod_cast hdeg)
    have hnα : n.eval α ≠ 0 := by
      intro h0
      have h1 : X - Polynomial.C α ∣ n := dvd_iff_isRoot.mpr h0
      have h2 : X - Polynomial.C α ∣ d := dvd_iff_isRoot.mpr hα
      exact not_isUnit_X_sub_C α (hcop.isUnit_of_dvd' h1 h2)
    have h := hfin α ha
    rw [hae, map_div₀, expand_shift_poly, expand_shift_poly] at h
    have htd : taylor α d ≠ 0 := fun h0 => hd0 (taylor_injective α (by rw [h0, map_zero]))
    have hkn := order_kap_eq_zero (q := taylor α n) (by rwa [taylor_coeff_zero])
    have hkd := order_kap_pos htd (by rw [taylor_coeff_zero]; exact hα)
    rw [order_div (kap_ne_zero fun h0 => hn0 (taylor_injective α (by rw [h0, map_zero])))
      (kap_ne_zero htd), hkn] at h
    omega
  have hd1 : d = 1 := (RatFunc.monic_denom a).natDegree_eq_zero.mp hd
  rw [hd1, map_one, div_one] at hae
  -- no pole at `∞`: `n` is a constant
  have hn : n.natDegree = 0 := by
    by_contra hdeg
    have h := hinf ha
    rw [hae, expand_algebraMap, aeval_inv, HahnSeries.order_mul (kap_ne_zero ?_)
      (pow_ne_zero _ (inv_ne_zero T_ne_zero)), order_T_inv_pow, order_kap_eq_zero] at h
    · omega
    · rw [coeff_zero_reverse, ne_eq, Polynomial.leadingCoeff_eq_zero]; exact hn0
    · intro h0
      have := coeff_zero_reverse n
      rw [h0, Polynomial.coeff_zero, eq_comm, Polynomial.leadingCoeff_eq_zero] at this
      exact hn0 this
  refine ⟨n.coeff 0, ?_⟩
  rw [hae, Polynomial.eq_C_of_natDegree_eq_zero hn, RatFunc.algebraMap_C]
  simp

/-- `b²P` constant forces `b = 0`: at a root of `P` the order of `b²P` is odd. -/
lemma eq_zero_of_sq_mul_P {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true)
    {b : RatFunc C} {k : C} (h : b ^ 2 * Pc inp = RatFunc.C k) : b = 0 := by
  by_contra hb
  have hP0 := Pc_ne_zero (C := C) hc
  have hk : k ≠ 0 := by
    rintro rfl; rw [map_zero] at h
    exact mul_ne_zero (pow_ne_zero 2 hb) hP0 h
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (Pk (C := C) inp) (by
    rw [Polynomial.degree_eq_natDegree (Pk_ne_zero hc)]
    have := Pk_natDegree (C := C) hc; exact_mod_cast (by omega : (Pk (C := C) inp).natDegree ≠ 0))
  have hb' : expand _ (isTransc_shift α) b ≠ 0 := (_root_.map_ne_zero _).mpr hb
  have hQ := cofac_eval_ne hc hα
  have hPo : (expand _ (isTransc_shift α) (Pc inp)).order = 1 := by
    rw [Pc_eq' hc, expand_shift_poly, kap_taylor_Pk_root hc hα,
      HahnSeries.order_mul T_ne_zero (kap_ne_zero ?_), order_T,
      order_kap_eq_zero (by rwa [taylor_coeff_zero])]
    · ring
    · intro h0; exact hQ (by rw [← taylor_coeff_zero, h0, Polynomial.coeff_zero])
  have hPne : expand _ (isTransc_shift α) (Pc (C := C) inp) ≠ 0 := (_root_.map_ne_zero _).mpr hP0
  have h2 := congrArg (fun g => (expand _ (isTransc_shift α) g).order) h
  simp only [map_mul, map_pow] at h2
  have hkC : (algebraMap C (LaurentSeries C) k).order = 0 := by
    rw [algebraMap_laurent, HahnSeries.order_C]
  rw [HahnSeries.order_mul (pow_ne_zero 2 hb') hPne, hPo, sq, HahnSeries.order_mul hb' hb',
    expand_C, hkC] at h2
  omega

/-! ## The explicit places, and constants -/

section Main

variable {L : Type u} [Field L] [Differential L] [Algebra C L]
variable {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true) (R : HypRealization inp C L)

lemma place1_s_hs (α : C) (hα : (Pk (C := C) inp).eval α ≠ 0) :
    expand (place1 hc α hα).s (place1 hc α hα).hs = expand _ (isTransc_shift α) := rfl

lemma place2_s_hs (α : C) (hα : (Pk (C := C) inp).eval α = 0) :
    expand (place2 hc α hα).s (place2 hc α hα).hs =
      expand _ (isTransc_sq2 (isTransc_shift α)) := rfl

lemma place3_s_hs : expand (place3 hc).s (place3 (C := C) hc).hs =
    expand _ (isTransc_sq2 isTransc_inv) := rfl

lemma place4'_s_hs (he : Even (pdeg inp.P)) (h0 : C)
    (hh0 : h0 ^ 2 = ((pcoeff inp.P (pdeg inp.P) : ℚ) : C)) :
    expand (place4' hc he h0 hh0).s (place4' hc he h0 hh0).hs = expand _ isTransc_inv := rfl

/-- The explicit places of `y² = P` (decision 6), up to sign: over every `x = α`, and over `∞`. -/
def IsExplicit (p : Place inp C) : Prop :=
  (∃ α hα, p = place1 hc α hα) ∨ (∃ α hα, p = place2 hc α hα) ∨
    (Odd (Pk (C := C) inp).natDegree ∧ p = place3 hc) ∨
    (∃ he h0 hh0, p = place4' hc he h0 hh0)

include hc in
/-- A rational function with no poles at the explicit places is a constant. -/
lemma const_of_places (f : RatFunc C)
    (h : ∀ p : Place inp C, IsExplicit hc p →
      expand p.s p.hs f ≠ 0 → 0 ≤ (expand p.s p.hs f).order) : ∃ k, f = RatFunc.C k := by
  have hf2 : ∀ (s : LaurentSeries C) (hs : IsTransc s),
      (expand (sq2 s) (isTransc_sq2 hs) f ≠ 0 → 0 ≤ (expand (sq2 s) (isTransc_sq2 hs) f).order) →
      f ≠ 0 → 0 ≤ (expand s hs f).order := fun s hs hh hf0 => by
    have hne : expand s hs f ≠ 0 := (_root_.map_ne_zero _).mpr hf0
    have := hh ((_root_.map_ne_zero _).mpr hf0)
    rw [expand_sq2 hs, order_sq2 hne] at this
    omega
  apply ratFunc_const
  · intro α hf0
    by_cases hα : (Pk (C := C) inp).eval α = 0
    · have h2 := h (place2 hc α hα) (Or.inr (Or.inl ⟨α, hα, rfl⟩))
      rw [place2_s_hs] at h2
      exact hf2 _ (isTransc_shift α) h2 hf0
    · have h1 := h (place1 hc α hα) (Or.inl ⟨α, hα, rfl⟩)
      rw [place1_s_hs] at h1
      exact h1 ((_root_.map_ne_zero _).mpr hf0)
  · intro hf0
    rcases Nat.even_or_odd (Pk (C := C) inp).natDegree with he | ho
    · obtain ⟨h0, hh0⟩ := IsAlgClosed.exists_pow_nat_eq
        ((pcoeff inp.P (pdeg inp.P) : ℚ) : C) two_pos
      have he' : Even (pdeg inp.P) := by rwa [← Pk_natDegree_eq (C := C)]
      have h4 := h (place4' hc he' h0 hh0) (Or.inr (Or.inr (Or.inr ⟨he', h0, hh0, rfl⟩)))
      rw [place4'_s_hs] at h4
      exact h4 ((_root_.map_ne_zero _).mpr hf0)
    · have h3 := h (place3 hc) (Or.inr (Or.inr (Or.inl ⟨ho, rfl⟩)))
      rw [place3_s_hs] at h3
      exact hf2 _ isTransc_inv h3 hf0

lemma order_two_mul (u : LaurentSeries C) : (2 * u).order = u.order := by
  by_cases hu : u = 0
  · rw [hu, mul_zero]
  rw [show (2 : LaurentSeries C) = algebraMap C (LaurentSeries C) 2 from (map_ofNat _ 2).symm,
    algebraMap_laurent, HahnSeries.order_mul _ hu, HahnSeries.order_C, zero_add]
  rw [HahnSeries.C_apply]; exact HahnSeries.single_ne_zero two_ne_zero

/-- From `ord (u ± v) = 0`: neither `u` nor `v` has a pole. -/
lemma halves {u v : LaurentSeries C} (h1' : (u + v).order = 0) (h2' : (u - v).order = 0) : (u ≠ 0 → 0 ≤ u.order) ∧ (v ≠ 0 → 0 ≤ v.order) := by
  have two : (2 : LaurentSeries C) ≠ 0 := by
    rw [show (2 : LaurentSeries C) = algebraMap C (LaurentSeries C) 2 from (map_ofNat _ 2).symm]
    exact (_root_.map_ne_zero _).mpr two_ne_zero
  constructor
  · intro hu
    have h := HahnSeries.min_order_le_order_add (x := u + v) (y := u - v)
      (by rw [show u + v + (u - v) = 2 * u by ring]; exact mul_ne_zero two hu)
    rw [h1', h2', show u + v + (u - v) = 2 * u by ring, order_two_mul] at h
    simpa using h
  · intro hv
    have h := HahnSeries.min_order_le_order_add (x := u + v) (y := -(u - v))
      (by rw [show u + v + -(u - v) = 2 * v by ring]; exact mul_ne_zero two hv)
    rw [h1', HahnSeries.order_neg, h2', show u + v + -(u - v) = 2 * v by ring, order_two_mul] at h
    simpa using h

include hc in
/-- **No zeros or poles at the explicit places ⇒ constant** (S2; used by H5). -/
theorem const_of_orders {w : L}
    (h : ∀ p : Place inp C, IsExplicit hc p →
      (p.phi hc R w).order = 0 ∧ (p.neg.phi hc R w).order = 0) :
    ∃ k : C, w = algebraMap C L k := by
  have hwe := R.co_spec hc w
  set a := (R.co hc w).1
  set b := (R.co hc w).2
  have key : ∀ p : Place inp C, IsExplicit hc p →
      (expand p.s p.hs a ≠ 0 → 0 ≤ (expand p.s p.hs a).order) ∧
      (expand p.s p.hs b * p.yp ≠ 0 → 0 ≤ (expand p.s p.hs b * p.yp).order) := fun p hp => by
    obtain ⟨o1, o2⟩ := h p hp
    have e1 : p.phi hc R w = expand p.s p.hs a + expand p.s p.hs b * p.yp := by
      rw [hwe, map_add, map_mul, Place.phi_psi, Place.phi_psi, Place.phi_y]
    have e2 : p.neg.phi hc R w = expand p.s p.hs a - expand p.s p.hs b * p.yp := by
      rw [hwe, map_add, map_mul, Place.phi_psi, Place.phi_psi, Place.phi_y]
      simp only [Place.neg]; ring
    rw [e1] at o1; rw [e2] at o2
    exact halves o1 o2
  obtain ⟨ka, hka⟩ := const_of_places hc a fun p hp => (key p hp).1
  obtain ⟨kb, hkb⟩ := const_of_places hc (b ^ 2 * Pc inp) fun p hp hne => by
    have hb := (key p hp).2
    have hsq : expand p.s p.hs (b ^ 2 * Pc inp) = (expand p.s p.hs b * p.yp) ^ 2 := by
      rw [map_mul, map_pow, ← p.hy]; ring
    rw [hsq] at hne ⊢
    have hne' : expand p.s p.hs b * p.yp ≠ 0 := fun h0 => hne (by rw [h0]; ring)
    rw [sq, HahnSeries.order_mul hne' hne']
    have := hb hne'
    omega
  have hb0 := eq_zero_of_sq_mul_P hc hkb
  refine ⟨ka, ?_⟩
  rw [hwe, hka, hb0, map_zero, zero_mul, add_zero, R.psi_C]

include hc in
/-- The sign change negates the residue of `c dx/y`. -/
lemma Place.res_neg_cy (p : Place inp C) (cp : Lvl 0) :
    p.neg.res hc R (R.ev cp / R.y) = -(p.res hc R (R.ev cp / R.y)) := by
  rw [Place.res, Place.res, Place.phi_cy, Place.phi_cy]
  simp only [Place.neg]
  rw [div_neg, neg_mul, Laurent.res, Laurent.res, HahnSeries.coeff_neg]

end Main

end Risch.Hyp
