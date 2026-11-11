import Risch.Tor.AJ.Steps

/-!
# Abel–Jacobi, route (B): `L(O) = C` in the form used (ADR 0020, U6)

No `h ∈ L` has nonnegative order at every finite used place and order `−1` at `∞`
(`no_simple_pole`). Write `h = a + b·y` (stage 2a's `co`). No finite poles makes `a`, `b`
polynomials (the places over `x = α`, their sign changes, and `halves`-style averaging). At `∞`
(`x = t⁻²`, `y ~ t⁻³`) the two parts have orders `−2 deg a` (even) and `−2 deg b − 3` (odd, `≤ −3`),
so the order of `h` is never `−1`.
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Tor.AJ

open Risch Risch.Hyp Polynomial Laurent HahnSeries Classical

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L] {inp : HypInput} {c : HypCert} {hc : checkCurve inp c = true}
  {R : HypRealization inp C L}

local notation "κ" => algebraMap C (LaurentSeries C)

/-- The order of a sum whose terms have different orders is the smaller. -/
lemma order_add_of_ne {f g : LaurentSeries C} (hf : f ≠ 0) (hg : g ≠ 0) (h : f.order ≠ g.order) :
    (f + g).order = min f.order g.order := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [min_eq_left h.le]
    apply order_eq_of
    · rw [HahnSeries.coeff_add, HahnSeries.coeff_eq_zero_of_lt_order h, add_zero]
      exact HahnSeries.coeff_order_eq_zero.not.mpr hf
    · intro n hn
      rw [HahnSeries.coeff_add, HahnSeries.coeff_eq_zero_of_lt_order hn,
        HahnSeries.coeff_eq_zero_of_lt_order (hn.trans h), add_zero]
  · rw [min_eq_right h.le]
    apply order_eq_of
    · rw [HahnSeries.coeff_add, HahnSeries.coeff_eq_zero_of_lt_order h, zero_add]
      exact HahnSeries.coeff_order_eq_zero.not.mpr hg
    · intro n hn
      rw [HahnSeries.coeff_add, HahnSeries.coeff_eq_zero_of_lt_order hn,
        HahnSeries.coeff_eq_zero_of_lt_order (hn.trans h), add_zero]

/-- A rational function with no pole at any `x = α` is a polynomial. -/
lemma ratFunc_poly (a : RatFunc C)
    (hfin : ∀ α : C, a ≠ 0 → 0 ≤ (expand _ (isTransc_shift α) a).order) :
    ∃ p : C[X], a = algebraMap C[X] (RatFunc C) p := by
  by_cases ha : a = 0
  · exact ⟨0, by rw [ha, map_zero]⟩
  set n := a.num
  set d := a.denom
  have hd0 : d ≠ 0 := RatFunc.denom_ne_zero a
  have hn0 : n ≠ 0 := RatFunc.num_ne_zero ha
  have hcop : IsCoprime n d := RatFunc.isCoprime_num_denom a
  have hae : a = algebraMap C[X] (RatFunc C) n / algebraMap C[X] (RatFunc C) d :=
    (RatFunc.num_div_denom a).symm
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
  exact ⟨n, hae⟩

lemma nn_of_nn_add_sub {u v : LaurentSeries C} (h1 : NN (u + v)) (h2 : NN (u - v)) :
    NN u ∧ NN v := by
  have hu : u = (u + v + (u - v)) * κ (1 / 2) := by
    rw [show u + v + (u - v) = κ 2 * u by rw [map_ofNat]; ring, mul_comm, ← mul_assoc, ← map_mul]
    norm_num
  have hv : v = (u + v - (u - v)) * κ (1 / 2) := by
    rw [show u + v - (u - v) = κ 2 * v by rw [map_ofNat]; ring, mul_comm, ← mul_assoc, ← map_mul]
    norm_num
  exact ⟨by rw [hu]; exact nn_mul (nn_add h1 h2) (nn_C _),
    by rw [hv]; exact nn_mul (nn_sub h1 h2) (nn_C _)⟩

lemma nn_of_order {f : LaurentSeries C} (h : f ≠ 0 → 0 ≤ f.order) : NN f := by
  by_cases hf : f = 0
  · rw [hf]; exact fun _ _ => rfl
  · exact nn_iff.mpr (Or.inr (h hf))

lemma ptc_of_nn {q : Place inp C} (hs : NN q.s) : ∃ p, ptc inp q = some p :=
  ⟨_, by rw [ptc, ite_eq_right (order_nonneg_of_nn hs)]⟩

/-- `L(O) = C`, in the form used: no `h` with no finite pole and a simple pole at `∞`. -/
theorem no_simple_pole (h3 : pdeg inp.P = 3) {h : L} {D : Option (C × C) → ℤ}
    (hh : HasDiv hc R h D) (hfin : ∀ p, 0 ≤ D (some p)) (hinf : D none = -1) : False := by
  have hwe := R.co_spec hc h
  set a := (R.co hc h).1
  set b := (R.co hc h).2
  have e1 : ∀ p : Place inp C, p.phi hc R h = expand p.s p.hs a + expand p.s p.hs b * p.yp :=
    fun p => by rw [hwe, map_add, map_mul, Place.phi_psi, Place.phi_psi, Place.phi_y]
  have e2 : ∀ p : Place inp C,
      p.neg.phi hc R h = expand p.s p.hs a - expand p.s p.hs b * p.yp := fun p => by
    rw [hwe, map_add, map_mul, Place.phi_psi, Place.phi_psi, Place.phi_y]
    simp only [Place.neg]; ring
  -- at a finite used place, `φ(h)` has no negative coefficients
  have hnn : ∀ q : Place inp C, IsUsed hc q → NN q.s → NN (q.phi hc R h) := fun q hq hs => by
    obtain ⟨p, hp⟩ := ptc_of_nn hs
    apply nn_of_order
    intro _
    rw [hh.2 q hq, hp]; exact hfin p
  -- both parts at an explicit finite place
  have hparts : ∀ p : Place inp C, IsExplicit hc p → NN p.s →
      NN (expand p.s p.hs a) ∧ NN (expand p.s p.hs b * p.yp) := fun p hp hs => by
    have h1 := hnn p (Or.inl hp) hs
    have h2 := hnn p.neg (Or.inr ⟨p, hp, rfl⟩) hs
    rw [e1] at h1; rw [e2] at h2
    exact nn_of_nn_add_sub h1 h2
  have hsq2 : ∀ {f : LaurentSeries C}, NN (sq2 f) → f ≠ 0 → 0 ≤ f.order := fun {f} h hf => by
    rcases nn_iff.mp h with h0 | h0
    · exact absurd ((_root_.map_eq_zero_iff _ sq2_injective).mp h0) hf
    · rw [order_sq2 hf] at h0; omega
  -- `a` and `b` are polynomials
  have hpoly : (∃ pa : C[X], a = algebraMap C[X] (RatFunc C) pa) ∧
      ∃ pb : C[X], b = algebraMap C[X] (RatFunc C) pb := by
    constructor
    · apply ratFunc_poly
      intro α ha0
      by_cases hα : (Pk (C := C) inp).eval α = 0
      · have hp := (hparts (place2 hc α hα) (Or.inr (Or.inl ⟨α, hα, rfl⟩))
          (nn_sq2 (nn_add (nn_C α) nn_T))).1
        rw [place2_s_hs, expand_sq2 (isTransc_shift α)] at hp
        exact hsq2 hp ((_root_.map_ne_zero _).mpr ha0)
      · have hp := (hparts (place1 hc α hα) (Or.inl ⟨α, hα, rfl⟩) (nn_add (nn_C α) nn_T)).1
        rw [place1_s_hs] at hp
        exact (nn_iff.mp hp).resolve_left ((_root_.map_ne_zero _).mpr ha0)
    · apply ratFunc_poly
      intro α hb0
      have hbα : expand _ (isTransc_shift α) b ≠ 0 := (_root_.map_ne_zero _).mpr hb0
      by_cases hα : (Pk (C := C) inp).eval α = 0
      · have hp := (hparts (place2 hc α hα) (Or.inr (Or.inl ⟨α, hα, rfl⟩))
          (nn_sq2 (nn_add (nn_C α) nn_T))).2
        have hy : (place2 hc α hα).yp = T * sq2 (ofPowerSeries ℤ C (sqrtPS _ (cofac_hG hc hα))) := rfl
        rw [place2_s_hs, expand_sq2 (isTransc_shift α), hy] at hp
        have hG := sqrtPS_constantCoeff _ (cofac_hG hc hα)
        set G := sqrtPS _ (cofac_hG hc hα)
        have hG0 : ofPowerSeries ℤ C G ≠ 0 := by
          intro h0; apply hG; rw [← ofPS_coeff_zero, h0]; rfl
        have hyo : (T * sq2 (ofPowerSeries ℤ C G)).order = 1 := by
          rw [HahnSeries.order_mul T_ne_zero ((_root_.map_ne_zero _).mpr hG0), order_T,
            order_sq2 hG0, order_ofPowerSeries_eq_zero hG]; rfl
        have hne : sq2 (expand _ (isTransc_shift α) b) * (T * sq2 (ofPowerSeries ℤ C G)) ≠ 0 :=
          mul_ne_zero ((_root_.map_ne_zero _).mpr hbα) (mul_ne_zero T_ne_zero ((_root_.map_ne_zero _).mpr hG0))
        have := (nn_iff.mp hp).resolve_left hne
        rw [HahnSeries.order_mul ((_root_.map_ne_zero _).mpr hbα)
          (mul_ne_zero T_ne_zero ((_root_.map_ne_zero _).mpr hG0)), hyo, order_sq2 hbα] at this
        omega
      · have hp := (hparts (place1 hc α hα) (Or.inl ⟨α, hα, rfl⟩) (nn_add (nn_C α) nn_T)).2
        have hy : (place1 hc α hα).yp = ofPowerSeries ℤ C (sqrtPS _ (by
            rw [ofPS_coe_constantCoeff, taylor_coeff_zero]; exact hα)) := rfl
        rw [place1_s_hs, hy] at hp
        have hG := sqrtPS_constantCoeff ((taylor α (Pk (C := C) inp) : C[X]) : PowerSeries C) (by
            rw [ofPS_coe_constantCoeff, taylor_coeff_zero]; exact hα)
        have hG0 : ofPowerSeries ℤ C (sqrtPS _ (by
            rw [ofPS_coe_constantCoeff, taylor_coeff_zero]; exact hα)) ≠ (0 : LaurentSeries C) := by
          intro h0; apply hG; rw [← ofPS_coeff_zero, h0]; rfl
        have := (nn_iff.mp hp).resolve_left (mul_ne_zero hbα hG0)
        rw [HahnSeries.order_mul hbα hG0, order_ofPowerSeries_eq_zero hG, add_zero] at this
        exact this
  obtain ⟨⟨pa, hpa⟩, ⟨pb, hpb⟩⟩ := hpoly
  -- at `∞`
  have hq3 := place3_used (C := C) (hc := hc) h3
  have hK := place3_kind (C := C) (hc := hc) h3
  have ho := hh.2 _ hq3
  rw [ptc_kind3 hK, hinf, e1, place3_s_hs, expand_sq2 isTransc_inv, expand_sq2 isTransc_inv, hpa, hpb] at ho
  obtain ⟨-, G, hy, hG⟩ := hK
  rw [hy] at ho
  have hG0 : ofPowerSeries ℤ C G ≠ 0 := by
    intro h0; apply hG; rw [← ofPS_coeff_zero, h0]; rfl
  have hyo : ((T⁻¹ : LaurentSeries C) ^ 3 * sq2 (ofPowerSeries ℤ C G)).order = -3 := by
    rw [HahnSeries.order_mul (pow_ne_zero _ (inv_ne_zero T_ne_zero)) ((_root_.map_ne_zero _).mpr hG0),
      order_T_inv_pow, order_sq2 hG0, order_ofPowerSeries_eq_zero hG]; rfl
  have hy0 : (T⁻¹ : LaurentSeries C) ^ 3 * sq2 (ofPowerSeries ℤ C G) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (inv_ne_zero T_ne_zero)) ((_root_.map_ne_zero _).mpr hG0)
  have hAo : ∀ p : C[X], p ≠ 0 →
      (sq2 (expand T⁻¹ isTransc_inv (algebraMap C[X] (RatFunc C) p))).order = -2 * p.natDegree :=
    fun p hp => by
      have hne : expand T⁻¹ isTransc_inv (algebraMap C[X] (RatFunc C) p) ≠ 0 :=
        (_root_.map_ne_zero _).mpr ((map_ne_zero_iff _ (RatFunc.algebraMap_injective C)).mpr hp)
      rw [order_sq2 hne, order_expand_inv_poly hp]; ring
  by_cases hb : pb = 0
  · rw [hb, map_zero, map_zero, map_zero, zero_mul, add_zero] at ho
    by_cases ha : pa = 0
    · apply hh.1; rw [hwe, hpa, hpb, ha, hb]; simp
    rw [hAo pa ha] at ho; omega
  have hBo : (sq2 (expand T⁻¹ isTransc_inv (algebraMap C[X] (RatFunc C) pb)) *
      ((T⁻¹ : LaurentSeries C) ^ 3 * sq2 (ofPowerSeries ℤ C G))).order = -2 * pb.natDegree - 3 := by
    rw [HahnSeries.order_mul ((_root_.map_ne_zero _).mpr ((_root_.map_ne_zero _).mpr
      ((map_ne_zero_iff _ (RatFunc.algebraMap_injective C)).mpr hb))) hy0, hAo pb hb, hyo]; ring
  have hB0 : sq2 (expand T⁻¹ isTransc_inv (algebraMap C[X] (RatFunc C) pb)) *
      ((T⁻¹ : LaurentSeries C) ^ 3 * sq2 (ofPowerSeries ℤ C G)) ≠ 0 :=
    mul_ne_zero ((_root_.map_ne_zero _).mpr ((_root_.map_ne_zero _).mpr
      ((map_ne_zero_iff _ (RatFunc.algebraMap_injective C)).mpr hb))) hy0
  by_cases ha : pa = 0
  · rw [ha, map_zero, map_zero, map_zero, zero_add, hBo] at ho; omega
  have hA0 : sq2 (expand T⁻¹ isTransc_inv (algebraMap C[X] (RatFunc C) pa)) ≠ 0 :=
    (_root_.map_ne_zero _).mpr ((_root_.map_ne_zero _).mpr ((map_ne_zero_iff _ (RatFunc.algebraMap_injective C)).mpr ha))
  rw [order_add_of_ne hA0 hB0 (by rw [hAo pa ha, hBo]; omega), hAo pa ha, hBo] at ho
  omega

end Risch.Tor.AJ
