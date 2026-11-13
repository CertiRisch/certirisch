import Risch.Jac.Trager

/-!
# A function with no finite poles is `A + B·y` (ADR 0023 stage J5b)

On `y² = P`, a function `w ∈ L` with nonnegative order at every used finite place is
`A(x) + B(x)·y` with `A, B ∈ C[x]` (`exists_AB`). The proof follows stage 2a's `const_of_orders`:
the halves `(φ_p(w) ± φ_{p̄}(w))/2` at each explicit place and its sign change, then
`poly_of_no_finite_poles` for `a` and for `b` (at a Weierstrass place `ord(b·y) = 2·ord(b) + 1`).
-/

namespace Risch.Jac

open Risch Risch.Hyp Risch.Tor.AJ Polynomial HahnSeries Kinds Places

section Rep

variable {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]
variable {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true) (R : HypRealization inp C L)

/-- From `ord(u ± v) ≥ 0`: neither `u` nor `v` has a pole. -/
lemma halves_nonneg {u v : LaurentSeries C} (h1 : 0 ≤ (u + v).order) (h2 : 0 ≤ (u - v).order) :
    0 ≤ u.order ∧ 0 ≤ v.order := by
  have two : (2 : LaurentSeries C) ≠ 0 := by
    rw [show (2 : LaurentSeries C) = algebraMap C (LaurentSeries C) 2 from (map_ofNat _ 2).symm]
    exact (_root_.map_ne_zero _).mpr two_ne_zero
  constructor
  · by_cases hu : u = 0
    · rw [hu, HahnSeries.order_zero]
    have h := HahnSeries.min_order_le_order_add (x := u + v) (y := u - v)
      (by rw [show u + v + (u - v) = 2 * u by ring]; exact mul_ne_zero two hu)
    rw [show u + v + (u - v) = 2 * u by ring, order_two_mul] at h
    omega
  · by_cases hv : v = 0
    · rw [hv, HahnSeries.order_zero]
    have h := HahnSeries.min_order_le_order_add (x := u + v) (y := -(u - v))
      (by rw [show u + v + -(u - v) = 2 * v by ring]; exact mul_ne_zero two hv)
    rw [show u + v + -(u - v) = 2 * v by ring, order_two_mul, HahnSeries.order_neg] at h
    omega

/-- **J5b.** A function with nonnegative order at every used finite place is `A + B·y`. -/
theorem exists_AB {w : L}
    (h : ∀ q : Place inp C, IsUsed hc q → ptcG q ≠ none → 0 ≤ (q.phi hc R w).order) :
    ∃ A B : C[X], w = Polynomial.aeval R.x A + Polynomial.aeval R.x B * R.y := by
  have hwe := R.co_spec hc w
  set a := (R.co hc w).1
  set b := (R.co hc w).2
  -- the halves at an explicit place and its sign change
  have key : ∀ p : Place inp C, IsExplicit hc p → ptcG p ≠ none → ptcG p.neg ≠ none →
      0 ≤ (expand p.s p.hs a).order ∧ 0 ≤ (expand p.s p.hs b * p.yp).order := fun p hp h1 h2 => by
    have o1 := h p (Or.inl hp) h1
    have o2 := h p.neg (Or.inr ⟨p, hp, rfl⟩) h2
    have e1 : p.phi hc R w = expand p.s p.hs a + expand p.s p.hs b * p.yp := by
      rw [hwe, map_add, map_mul, Place.phi_psi, Place.phi_psi, Place.phi_y]
    have e2 : p.neg.phi hc R w = expand p.s p.hs a - expand p.s p.hs b * p.yp := by
      rw [hwe, map_add, map_mul, Place.phi_psi, Place.phi_psi, Place.phi_y]
      simp only [Place.neg]; ring
    rw [e1] at o1; rw [e2] at o2
    exact halves_nonneg o1 o2
  -- the finite explicit places
  have k1 : ∀ α (hα : (Pk (C := C) inp).eval α ≠ 0),
      0 ≤ (expand _ (isTransc_shift α) a).order ∧
        0 ≤ (expand _ (isTransc_shift α) b).order := fun α hα => by
    have hK : KOrd inp (place1 hc α hα) α _ := ⟨rfl, rfl, sqrtPS_constantCoeff _ _, sqrtPS_sq _ _⟩
    have hKn : KOrd inp (place1 hc α hα).neg α _ := (kord_neg hK)
    obtain ⟨ha, hb⟩ := key _ (Or.inl ⟨α, hα, rfl⟩) (by rw [ptcG_ord hK]; simp)
      (by rw [ptcG_ord hKn]; simp)
    rw [place1_s_hs] at ha hb
    refine ⟨ha, ?_⟩
    by_cases hb0 : expand _ (isTransc_shift α) b = 0
    · rw [hb0, HahnSeries.order_zero]
    have hyp0 : (place1 hc α hα).yp ≠ 0 := by rw [hK.2.1]; exact ofPS_ne_zero hK.2.2.1
    have hyo : (place1 hc α hα).yp.order = 0 := by rw [hK.2.1]; exact order_ofPS_unit hK.2.2.1
    rw [HahnSeries.order_mul hb0 hyp0, hyo] at hb
    omega
  have k2 : ∀ α (hα : (Pk (C := C) inp).eval α = 0),
      0 ≤ (expand _ (isTransc_shift α) a).order ∧
        0 ≤ (expand _ (isTransc_shift α) b).order := fun α hα => by
    have hK : KWei inp (place2 hc α hα) α _ := ⟨hα, rfl, rfl, sqrtPS_constantCoeff _ _⟩
    obtain ⟨ha, hb⟩ := key _ (Or.inr (Or.inl ⟨α, hα, rfl⟩)) (by rw [ptcG_wei hK]; simp)
      (by rw [ptcG_wei (kwei_neg hK)]; simp)
    rw [place2_s_hs, expand_sq2 (isTransc_shift α)] at ha hb
    have hG := ofPS_ne_zero hK.2.2.2
    have hyp0 : (place2 hc α hα).yp ≠ 0 := by
      rw [hK.2.2.1]; exact mul_ne_zero T_ne_zero ((_root_.map_ne_zero _).mpr hG)
    have hyo : (place2 hc α hα).yp.order = 1 := by
      rw [hK.2.2.1, HahnSeries.order_mul T_ne_zero ((_root_.map_ne_zero _).mpr hG), order_T,
        order_sq2 hG, order_ofPS_unit hK.2.2.2]; rfl
    constructor
    · by_cases ha0 : expand _ (isTransc_shift α) a = 0
      · rw [ha0, HahnSeries.order_zero]
      rw [order_sq2 ha0] at ha; omega
    · by_cases hb0 : expand _ (isTransc_shift α) b = 0
      · rw [hb0, HahnSeries.order_zero]
      rw [HahnSeries.order_mul ((_root_.map_ne_zero _).mpr hb0) hyp0, order_sq2 hb0, hyo] at hb
      omega
  have kk : ∀ α, 0 ≤ (expand _ (isTransc_shift α) a).order ∧
      0 ≤ (expand _ (isTransc_shift α) b).order := fun α => by
    by_cases hα : (Pk (C := C) inp).eval α = 0
    · exact k2 α hα
    · exact k1 α hα
  obtain ⟨A, hA⟩ := poly_of_no_finite_poles a (fun α _ => (kk α).1)
  obtain ⟨B, hB⟩ := poly_of_no_finite_poles b (fun α _ => (kk α).2)
  refine ⟨A, B, ?_⟩
  rw [hwe, hA, hB, R.psi_algebraMap, R.psi_algebraMap]

end Rep

end Risch.Jac
