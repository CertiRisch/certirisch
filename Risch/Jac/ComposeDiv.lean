import Risch.Jac.ReduceDiv
import Risch.Jac.ComposeData
import Mathlib.Tactic.LinearCombination

/-!
# The divisor identity of one Cantor composition (ADR 0023 V3, `compose_div`; stage J5a)

`div(D₁) + div(D₂) − div(compose D₁ D₂) = div(d(x))`, `d` the composition's gcd-part, at every used
place of `y² = P` (`deg P` odd). At a finite place the multiplicity of a valid pair is
`min(ν(u), ν(y − v))` (`mu_ord`, `mu_wei`); the identity follows from the generator identities of
`ComposeIdent` (the products of the generators of `D₁`, `D₂` lie in `d·(u₃, y − v₃)`, and `d·(y − w)`
is a combination of those products) and a local case analysis. At `∞` it is degree arithmetic.
-/

namespace Risch.Jac

open Risch Risch.G0 Risch.Hyp Risch.HypK Risch.Tor Risch.Tor.AJ CompPoly Polynomial HahnSeries
open Kinds Places

local notation "tp" => CompPoly.CPolynomial.toPoly

namespace ComposeIdent

variable {A : Type*} [Field A] {y P u1 u2 u3 v1 v2 v3 d e1 e2 g w r X1 X2 s1 s2 s3 cc a1 a2 : A}

theorem p1 (H1 : u1 = d * e1) (H2 : u2 = d * e2) (H3 : e1 * e2 = cc * u3) :
    u1 * u2 = d * (d * cc * u3) := by
  linear_combination u2 * H1 + d * e1 * H2 + d * d * H3

theorem p2 (H1 : u1 = d * e1) (H2 : u2 = d * e2) (H3 : e1 * e2 = cc * u3) (H5 : v3 = w - u3 * r)
    (H7 : d * (w - v2) = u2 * X2) :
    u1 * (y - v2) = d * (e1 * (y - v3) + u3 * (cc * X2 - e1 * r)) := by
  linear_combination (y - v2) * H1 + d * e1 * H5 + e1 * H7 + e1 * X2 * H2 + d * X2 * H3

theorem p3 (H1 : u1 = d * e1) (H2 : u2 = d * e2) (H3 : e1 * e2 = cc * u3) (H5 : v3 = w - u3 * r)
    (H6 : d * (w - v1) = u1 * X1) :
    u2 * (y - v1) = d * (e2 * (y - v3) + u3 * (cc * X1 - e2 * r)) := by
  linear_combination (y - v1) * H2 + d * e2 * H5 + e2 * H6 + e2 * X1 * H1 + d * X1 * H3

theorem hQ (H8 : d = s1 * u1 + s2 * u2 + s3 * (v1 + v2))
    (H9 : d * w = s1 * u1 * v2 + s2 * u2 * v1 + s3 * (v1 * v2 + P))
    (HA1 : P - v1 ^ 2 = u1 * a1) (HA2 : P - v2 ^ 2 = u2 * a2) :
    d * ((v1 + v2) * w - v1 * v2 - P) = -(u1 * u2) * (s1 * a2 + s2 * a1) := by
  linear_combination (v1 + v2) * H9 - (v1 * v2 + P) * H8 - s1 * u1 * HA2 - s2 * u2 * HA1

theorem p4 (hd : d ≠ 0) (H1 : u1 = d * e1) (H2 : u2 = d * e2) (H3 : e1 * e2 = cc * u3)
    (H4 : v1 + v2 = d * g) (H5 : v3 = w - u3 * r)
    (H8 : d = s1 * u1 + s2 * u2 + s3 * (v1 + v2))
    (H9 : d * w = s1 * u1 * v2 + s2 * u2 * v1 + s3 * (v1 * v2 + P))
    (HA1 : P - v1 ^ 2 = u1 * a1) (HA2 : P - v2 ^ 2 = u2 * a2) (HY : y ^ 2 = P) :
    (y - v1) * (y - v2) =
      d * (-g * (y - v3) + u3 * (cc * (s1 * a2 + s2 * a1) + g * r)) := by
  have h := hQ H8 H9 HA1 HA2
  rw [p1 H1 H2 H3] at h
  have hQ' : (v1 + v2) * w - v1 * v2 - P = -(d * cc * u3) * (s1 * a2 + s2 * a1) := by
    apply mul_left_cancel₀ hd; rw [h]; ring
  linear_combination HY - y * H4 - d * g * H5 + w * H4 - hQ'

theorem hB (H8 : d = s1 * u1 + s2 * u2 + s3 * (v1 + v2))
    (H9 : d * w = s1 * u1 * v2 + s2 * u2 * v1 + s3 * (v1 * v2 + P)) (HY : y ^ 2 = P) :
    d * (y - w) = s1 * u1 * (y - v2) + s2 * u2 * (y - v1) - s3 * ((y - v1) * (y - v2)) := by
  linear_combination y * H8 - H9 + s3 * HY

end ComposeIdent

section Local

variable {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]
variable {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true) (R : HypRealization inp C L)

/-- Polynomials in `x`, inside `L`. -/
noncomputable def xr : C[X] →+* L := R.psi.comp (algebraMap C[X] (RatFunc C))

lemma xr_injective : Function.Injective (xr R) :=
  R.psi.injective.comp (IsFractionRing.injective C[X] (RatFunc C))

include hc in
lemma phi_xr (q : Place inp C) (a : C[X]) : q.phi hc R (xr R a) = Polynomial.aeval q.s a :=
  phi_poly hc R q a

/-- The valuation at a place, `orderTop` of the expansion. -/
noncomputable def nu (q : Place inp C) (f : L) : WithTop ℤ := (q.phi hc R f).orderTop

lemma nu_mul (q : Place inp C) (f g : L) : nu hc R q (f * g) = nu hc R q f + nu hc R q g := by
  simp only [nu, map_mul, HahnSeries.orderTop_mul]

lemma nu_add (q : Place inp C) (f g : L) : min (nu hc R q f) (nu hc R q g) ≤ nu hc R q (f + g) := by
  simp only [nu, map_add]; exact HahnSeries.min_orderTop_le_orderTop_add

lemma nu_neg (q : Place inp C) (f : L) : nu hc R q (-f) = nu hc R q f := by
  simp only [nu, map_neg, HahnSeries.orderTop_neg]

lemma nu_sub (q : Place inp C) (f g : L) : min (nu hc R q f) (nu hc R q g) ≤ nu hc R q (f - g) := by
  rw [sub_eq_add_neg, ← nu_neg hc R q g]; exact nu_add hc R q f (-g)

lemma nu_eq_order (q : Place inp C) {f : L} (hf : f ≠ 0) :
    nu hc R q f = ((q.phi hc R f).order : WithTop ℤ) :=
  (HahnSeries.order_eq_orderTop_of_ne_zero ((_root_.map_ne_zero _).2 hf)).symm

lemma nn_aeval {s : LaurentSeries C} (hs : NN s) (a : C[X]) : NN (Polynomial.aeval s a) := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact nn_add hp hq
  | monomial n b =>
    rw [Polynomial.aeval_monomial]
    refine nn_mul (nn_C b) ?_
    induction n with
    | zero => rw [pow_zero, ← map_one (algebraMap C (LaurentSeries C))]; exact nn_C 1
    | succ k ih => rw [pow_succ]; exact nn_mul ih hs

lemma orderTop_nonneg_of_nn {f : LaurentSeries C} (h : NN f) : 0 ≤ f.orderTop := by
  by_cases h0 : f = 0
  · rw [h0, HahnSeries.orderTop_zero]; exact le_top
  · rw [← HahnSeries.order_eq_orderTop_of_ne_zero h0]
    exact WithTop.coe_le_coe.2 (not_lt.1 (order_nonneg_of_nn h))

/-- The finite places. -/
def KFin (inp : HypInput) (q : Place inp C) : Prop :=
  (∃ α G, KOrd inp q α G) ∨ (∃ α G, KWei inp q α G)

lemma kfin_nn {q : Place inp C} (hq : KFin inp q) : NN q.s := by
  rcases hq with ⟨α, G, hk⟩ | ⟨α, G, hk⟩
  · rw [hk.1]; exact nn_add (nn_C α) nn_T
  · rw [hk.2.1]; exact nn_sq2 (nn_add (nn_C α) nn_T)

lemma nu_xr_nonneg {q : Place inp C} (hq : KFin inp q) (a : C[X]) : 0 ≤ nu hc R q (xr R a) := by
  rw [nu, phi_xr]; exact orderTop_nonneg_of_nn (nn_aeval (kfin_nn hq) a)

include hc in
lemma y_sub_xr_ne (v : C[X]) : R.y - xr R v ≠ 0 := by
  intro h0
  have hy : R.y = R.psi (algebraMap C[X] (RatFunc C) v) := sub_eq_zero.1 h0
  have := R.rad
  rw [hy, ← map_pow, HypRealization.ev_eq] at this
  exact Pc_not_sq hc _ (R.psi.injective this)

end Local

section Mu

open Classical

variable {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]
variable {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true) (R : HypRealization inp C L)

omit [IsAlgClosed C] in
lemma Pk_sub_sq_ne (hodd : Odd (Pk (C := C) inp).natDegree) (v : C[X]) :
    Pk (C := C) inp - v ^ 2 ≠ 0 := by
  intro h0
  have := congrArg Polynomial.natDegree (sub_eq_zero.1 h0)
  rw [Polynomial.natDegree_pow] at this
  obtain ⟨k, hk⟩ := hodd; omega

/-- **At an ordinary place, the multiplicity of a valid pair is `min(ν u, ν(y − v))`.** -/
lemma mu_ord (hodd : Odd (Pk (C := C) inp).natDegree) {q : Place inp C} {α : C}
    {G : PowerSeries C} (hk : KOrd inp q α G) {u v : C[X]} (hu : u ≠ 0)
    (hdv : u ∣ Pk (C := C) inp - v ^ 2) :
    (((if u.eval α = 0 ∧ v.eval α = PowerSeries.constantCoeff G then (rootMultiplicity α u : ℤ)
        else 0 : ℤ)) : WithTop ℤ) = min (nu hc R q (xr R u)) (nu hc R q (R.y - xr R v)) := by
  have hPv := Pk_sub_sq_ne hodd v
  have hut : taylor α u ≠ 0 := fun h0 => hu ((taylor_injective α) (by rw [h0, map_zero]))
  have hnu_u : nu hc R q (xr R u) = (rootMultiplicity α u : ℤ) := by
    rw [nu, phi_xr, hk.1, aeval_shift, ← HahnSeries.order_eq_orderTop_of_ne_zero (kap_ne_zero hut),
      order_kap_taylor hu]
  have hphi : q.phi hc R (R.y - xr R v) = ofPowerSeries ℤ C G - kap (taylor α v) := by
    rw [map_sub, Place.phi_y, phi_xr, hk.1, aeval_shift, hk.2.1]
  have hne : ofPowerSeries ℤ C G - kap (taylor α v) ≠ 0 := by
    rw [← hphi]; exact (_root_.map_ne_zero _).2 (y_sub_xr_ne hc R v)
  have hb := order_branch_sub (v := v) hk.2.2.2 hk.2.2.1
  rw [hnu_u, nu, hphi, ← HahnSeries.order_eq_orderTop_of_ne_zero hne]
  by_cases hv : v.eval α = PowerSeries.constantCoeff G
  · rw [hb.2 hv hPv]
    have hle := rootMultiplicity_le_rootMultiplicity_of_dvd hPv hdv α
    by_cases hu0 : u.eval α = 0
    · rw [ite_eq_left ⟨hu0, hv⟩]; exact (min_eq_left (by exact_mod_cast hle)).symm
    · rw [ite_eq_right (fun h => hu0 h.1), rootMultiplicity_eq_zero hu0]
      exact (min_eq_left (by exact_mod_cast Nat.zero_le _)).symm
  · rw [hb.1 hv, ite_eq_right (fun h => hv h.2)]
    exact (min_eq_right (by exact_mod_cast Nat.zero_le _)).symm

omit [IsAlgClosed C] [CharZero C] in
/-- At a root of `P`: `mult_α(P − v²) = [v(α) = 0]` (`P` separable). -/
lemma mult_wei {P v : C[X]} (hsep : P.Separable) {α : C} (hα : P.eval α = 0) (hPv : P - v ^ 2 ≠ 0) :
    rootMultiplicity α (P - v ^ 2) = if v.eval α = 0 then 1 else 0 := by
  split_ifs with hv
  · apply le_antisymm
    · by_contra hlt
      push Not at hlt
      have hd := (one_lt_rootMultiplicity_iff_isRoot_iterate_derivative hPv).1 hlt 1 le_rfl
      simp only [Function.iterate_one, IsRoot, derivative_sub, derivative_pow, eval_sub,
        eval_mul] at hd
      have := hsep.aeval_derivative_ne_zero (x := α) (by simpa [aeval_def] using hα)
      simp only [eval_C, show (2 : ℕ) - 1 = 1 from rfl, pow_one, hv, mul_zero,
        zero_mul, sub_zero] at hd
      exact this (by simpa [aeval_def] using hd)
    · rw [Nat.one_le_iff_ne_zero, ← pos_iff_ne_zero, rootMultiplicity_pos hPv]
      simp [IsRoot, hα, hv]
  · rw [rootMultiplicity_eq_zero_iff]
    intro hr; exfalso
    simp [IsRoot, hα, hv] at hr

lemma order_T_sq2 {G : PowerSeries C} (hG0 : PowerSeries.constantCoeff G ≠ 0) :
    (T * sq2 (ofPowerSeries ℤ C G)).order = 1 := by
  rw [HahnSeries.order_mul T_ne_zero ((_root_.map_ne_zero _).mpr (ofPS_ne_zero hG0)), order_T,
    order_sq2 (ofPS_ne_zero hG0), order_ofPS_unit hG0]; simp

/-- **At a Weierstrass place, the multiplicity of a valid pair is `min(ν u, ν(y − v))`.** -/
lemma mu_wei (hodd : Odd (Pk (C := C) inp).natDegree) {q : Place inp C} {α : C}
    {G : PowerSeries C} (hk : KWei inp q α G) {u v : C[X]} (hu : u ≠ 0)
    (hdv : u ∣ Pk (C := C) inp - v ^ 2) :
    (((if u.eval α = 0 ∧ v.eval α = 0 then (rootMultiplicity α u : ℤ) else 0 : ℤ)) : WithTop ℤ) =
      min (nu hc R q (xr R u)) (nu hc R q (R.y - xr R v)) := by
  have hPv := Pk_sub_sq_ne hodd v
  have hut : taylor α u ≠ 0 := fun h0 => hu ((taylor_injective α) (by rw [h0, map_zero]))
  have hnu_u : nu hc R q (xr R u) = ((2 * rootMultiplicity α u : ℕ) : ℤ) := by
    rw [nu, phi_xr, hk.2.1, aeval_sq2, aeval_shift,
      ← HahnSeries.order_eq_orderTop_of_ne_zero ((_root_.map_ne_zero _).mpr (kap_ne_zero hut)),
      order_sq2 (kap_ne_zero hut), order_kap_taylor hu]
    push_cast; rfl
  have hphi : q.phi hc R (R.y - xr R v) = T * sq2 (ofPowerSeries ℤ C G) - sq2 (kap (taylor α v)) := by
    rw [map_sub, Place.phi_y, phi_xr, hk.2.1, aeval_sq2, aeval_shift, hk.2.2.1]
  have hne : T * sq2 (ofPowerSeries ℤ C G) - sq2 (kap (taylor α v)) ≠ 0 := by
    rw [← hphi]; exact (_root_.map_ne_zero _).2 (y_sub_xr_ne hc R v)
  have hY := order_T_sq2 hk.2.2.2
  have hY0 : T * sq2 (ofPowerSeries ℤ C G) ≠ 0 :=
    mul_ne_zero T_ne_zero ((_root_.map_ne_zero _).mpr (ofPS_ne_zero hk.2.2.2))
  -- `ν(y − v)` is `1` if `v(α) = 0`, else `0`
  have hyv : (T * sq2 (ofPowerSeries ℤ C G) - sq2 (kap (taylor α v))).order =
      if v.eval α = 0 then 1 else 0 := by
    rw [sub_eq_add_neg]
    by_cases hv0 : v = 0
    · rw [hv0, map_zero, map_zero, map_zero, neg_zero, add_zero, hY, Polynomial.eval_zero, ite_eq_left rfl]
    have hvt : taylor α v ≠ 0 := fun h0 => hv0 ((taylor_injective α) (by rw [h0, map_zero]))
    have hV0 : -sq2 (kap (taylor α v)) ≠ 0 :=
      neg_ne_zero.2 ((_root_.map_ne_zero _).mpr (kap_ne_zero hvt))
    have hVo : (-sq2 (kap (taylor α v))).order = 2 * rootMultiplicity α v := by
      rw [HahnSeries.order_neg, order_sq2 (kap_ne_zero hvt), order_kap_taylor hv0]
    by_cases hv : v.eval α = 0
    · have hm : 1 ≤ rootMultiplicity α v := by
        rw [Nat.one_le_iff_ne_zero, ← pos_iff_ne_zero, rootMultiplicity_pos hv0]; exact hv
      rw [order_add_of_ne hY0 hV0 (by rw [hY, hVo]; omega), hY, hVo, ite_eq_left hv]; omega
    · have hm : rootMultiplicity α v = 0 := rootMultiplicity_eq_zero hv
      rw [order_add_of_ne hY0 hV0 (by rw [hY, hVo, hm]; omega), hY, hVo, hm, ite_eq_right hv]; simp
  rw [hnu_u, nu, hphi, ← HahnSeries.order_eq_orderTop_of_ne_zero hne, hyv]
  by_cases hu0 : u.eval α = 0
  · have hP0 : (Pk (C := C) inp).eval α = 0 := hk.1
    have h0 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdv hu0
    rw [Polynomial.eval_sub, Polynomial.eval_pow, hP0, zero_sub, neg_eq_zero] at h0
    have hv : v.eval α = 0 := pow_eq_zero_iff two_ne_zero |>.1 h0
    have hle := rootMultiplicity_le_rootMultiplicity_of_dvd hPv hdv α
    rw [mult_wei (Pk_separable hc) hP0 hPv, ite_eq_left hv] at hle
    have hge : 1 ≤ rootMultiplicity α u := by
      rw [Nat.one_le_iff_ne_zero, ← pos_iff_ne_zero, rootMultiplicity_pos hu]; exact hu0
    have h1 : rootMultiplicity α u = 1 := le_antisymm hle hge
    rw [ite_eq_left ⟨hu0, hv⟩, ite_eq_left hv, h1]; norm_num
  · rw [ite_eq_right (fun h => hu0 h.1), rootMultiplicity_eq_zero hu0]
    split_ifs <;> norm_num

end Mu

section V3

open Classical

variable {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]
variable {inp : HypInput} {c : HypCert}

/-- `X ≤` each of the four sums ⇒ `X ≤ min a b + min c d`. -/
lemma le_min_add_min {X a b c d : WithTop ℤ} (h1 : X ≤ a + c) (h2 : X ≤ a + d) (h3 : X ≤ b + c)
    (h4 : X ≤ b + d) : X ≤ min a b + min c d := by
  rcases min_choice a b with ha | ha <;> rcases min_choice c d with hc | hc <;> rw [ha, hc] <;>
    assumption

lemma nu_xr_C (hc : checkCurve inp c = true) (R : HypRealization inp C L) (q : Place inp C)
    {a : C} (ha : a ≠ 0) : nu hc R q (xr R (Polynomial.C a)) = 0 := by
  rw [nu, phi_xr, Polynomial.aeval_C, ← HahnSeries.order_eq_orderTop_of_ne_zero
    ((_root_.map_ne_zero _).2 ha)]
  rw [lC, HahnSeries.order_single ha]; rfl

lemma nu_y_sub_nonneg (hc : checkCurve inp c = true) (R : HypRealization inp C L) {q : Place inp C}
    (hq : KFin inp q) (v : C[X]) : 0 ≤ nu hc R q (R.y - xr R v) := by
  rw [nu, map_sub, Place.phi_y, phi_xr]
  refine orderTop_nonneg_of_nn (nn_sub ?_ (nn_aeval (kfin_nn hq) v))
  rcases hq with ⟨α, G, hk⟩ | ⟨α, G, hk⟩
  · rw [hk.2.1]; exact nn_ofPS G
  · rw [hk.2.2.1]; exact nn_mul nn_T (nn_sq2 (nn_ofPS G))

lemma nu_xr_wei (hc : checkCurve inp c = true) (R : HypRealization inp C L) {q : Place inp C}
    {α : C} {G : PowerSeries C} (hk : KWei inp q α G) {u : C[X]} (hu : u ≠ 0) :
    nu hc R q (xr R u) = ((2 * rootMultiplicity α u : ℕ) : ℤ) := by
  have hut : taylor α u ≠ 0 := fun h0 => hu ((taylor_injective α) (by rw [h0, map_zero]))
  rw [nu, phi_xr, hk.2.1, aeval_sq2, aeval_shift,
    ← HahnSeries.order_eq_orderTop_of_ne_zero ((_root_.map_ne_zero _).mpr (kap_ne_zero hut)),
    order_sq2 (kap_ne_zero hut), order_kap_taylor hu]
  push_cast; rfl

lemma nu_y_sub_wei_le (hc : checkCurve inp c = true) (R : HypRealization inp C L) {q : Place inp C}
    {α : C} {G : PowerSeries C} (hk : KWei inp q α G) (v : C[X]) :
    nu hc R q (R.y - xr R v) ≤ 1 := by
  have hphi : q.phi hc R (R.y - xr R v) = T * sq2 (ofPowerSeries ℤ C G) - sq2 (kap (taylor α v)) := by
    rw [map_sub, Place.phi_y, phi_xr, hk.2.1, aeval_sq2, aeval_shift, hk.2.2.1]
  have hne : T * sq2 (ofPowerSeries ℤ C G) - sq2 (kap (taylor α v)) ≠ 0 := by
    rw [← hphi]; exact (_root_.map_ne_zero _).2 (y_sub_xr_ne hc R v)
  have hY := order_T_sq2 hk.2.2.2
  have hY0 : T * sq2 (ofPowerSeries ℤ C G) ≠ 0 :=
    mul_ne_zero T_ne_zero ((_root_.map_ne_zero _).mpr (ofPS_ne_zero hk.2.2.2))
  rw [nu, hphi, ← HahnSeries.order_eq_orderTop_of_ne_zero hne]
  have : (T * sq2 (ofPowerSeries ℤ C G) - sq2 (kap (taylor α v))).order ≤ 1 := by
    rw [sub_eq_add_neg]
    by_cases hv0 : v = 0
    · rw [hv0, map_zero, map_zero, map_zero, neg_zero, add_zero, hY]
    have hvt : taylor α v ≠ 0 := fun h0 => hv0 ((taylor_injective α) (by rw [h0, map_zero]))
    have hV0 : -sq2 (kap (taylor α v)) ≠ 0 :=
      neg_ne_zero.2 ((_root_.map_ne_zero _).mpr (kap_ne_zero hvt))
    have hVo : (-sq2 (kap (taylor α v))).order = 2 * rootMultiplicity α v := by
      rw [HahnSeries.order_neg, order_sq2 (kap_ne_zero hvt), order_kap_taylor hv0]
    rw [order_add_of_ne hY0 hV0 (by rw [hY, hVo]; omega), hY, hVo]; omega
  exact_mod_cast this


/-- **The finite-place core of V3**, in valuation terms. -/
lemma finite_core (hc : checkCurve inp c = true) (R : HypRealization inp C L) (q : Place inp C)
    {Y u1 u2 u3 v1 v2 v3 dL e1 e2 g w r X1 X2 s1 s2 s3 ccL a1 a2 : L}
    (I1 : u1 * u2 = dL * (dL * ccL * u3))
    (I2 : u1 * (Y - v2) = dL * (e1 * (Y - v3) + u3 * (ccL * X2 - e1 * r)))
    (I3 : u2 * (Y - v1) = dL * (e2 * (Y - v3) + u3 * (ccL * X1 - e2 * r)))
    (I4 : (Y - v1) * (Y - v2) = dL * (-g * (Y - v3) + u3 * (ccL * (s1 * a2 + s2 * a1) + g * r)))
    (IB : dL * (Y - w) = s1 * u1 * (Y - v2) + s2 * u2 * (Y - v1) - s3 * ((Y - v1) * (Y - v2)))
    (H5 : v3 = w - u3 * r) (H1 : u1 = dL * e1) (H2 : u2 = dL * e2)
    (n_e1 : 0 ≤ nu hc R q e1) (n_e2 : 0 ≤ nu hc R q e2) (n_g : 0 ≤ nu hc R q g)
    (n_r : 0 ≤ nu hc R q r) (n_X1 : 0 ≤ nu hc R q X1) (n_X2 : 0 ≤ nu hc R q X2)
    (n_s1 : 0 ≤ nu hc R q s1) (n_s2 : 0 ≤ nu hc R q s2) (n_s3 : 0 ≤ nu hc R q s3)
    (n_a1 : 0 ≤ nu hc R q a1) (n_a2 : 0 ≤ nu hc R q a2) (n_cc : nu hc R q ccL = 0)
    (n_d : 0 ≤ nu hc R q dL) (n_y1 : 0 ≤ nu hc R q (Y - v1)) (n_y2 : 0 ≤ nu hc R q (Y - v2))
    (hdL : dL ≠ 0) (hu1 : u1 ≠ 0) (hu2 : u2 ≠ 0) (hu3 : u3 ≠ 0)
    {m1 m2 m3 : ℤ}
    (hm1 : (m1 : WithTop ℤ) = min (nu hc R q u1) (nu hc R q (Y - v1)))
    (hm2 : (m2 : WithTop ℤ) = min (nu hc R q u2) (nu hc R q (Y - v2)))
    (hm3 : (m3 : WithTop ℤ) = min (nu hc R q u3) (nu hc R q (Y - v3)))
    (hspec : 0 < m1 → 0 < m2 →
      nu hc R q dL + (m1 : WithTop ℤ) + m2 ≤ nu hc R q u1 + nu hc R q u2) :
    (q.phi hc R dL).order = m1 + m2 - m3 := by
  obtain ⟨od, hod⟩ : ∃ o : ℤ, nu hc R q dL = o := ⟨_, nu_eq_order hc R q hdL⟩
  obtain ⟨o1, ho1⟩ : ∃ o : ℤ, nu hc R q u1 = o := ⟨_, nu_eq_order hc R q hu1⟩
  obtain ⟨o2, ho2⟩ : ∃ o : ℤ, nu hc R q u2 = o := ⟨_, nu_eq_order hc R q hu2⟩
  obtain ⟨o3, ho3⟩ : ∃ o : ℤ, nu hc R q u3 = o := ⟨_, nu_eq_order hc R q hu3⟩
  have hord : ((q.phi hc R dL).order : WithTop ℤ) = od := by rw [← hod, nu_eq_order hc R q hdL]
  have k1 : nu hc R q u1 + nu hc R q u2 = nu hc R q dL + nu hc R q dL + nu hc R q u3 := by
    rw [← nu_mul, I1, nu_mul, nu_mul, nu_mul, n_cc, add_zero, add_assoc]
  have kd1 : nu hc R q dL ≤ nu hc R q u1 := by
    rw [H1, nu_mul]; exact le_add_of_nonneg_right n_e1
  have kd2 : nu hc R q dL ≤ nu hc R q u2 := by
    rw [H2, nu_mul]; exact le_add_of_nonneg_right n_e2
  have hm1u : (m1 : WithTop ℤ) ≤ nu hc R q u1 := hm1 ▸ min_le_left _ _
  have hm1y : (m1 : WithTop ℤ) ≤ nu hc R q (Y - v1) := hm1 ▸ min_le_right _ _
  have hm2u : (m2 : WithTop ℤ) ≤ nu hc R q u2 := hm2 ▸ min_le_left _ _
  have hm2y : (m2 : WithTop ℤ) ≤ nu hc R q (Y - v2) := hm2 ▸ min_le_right _ _
  have hm3u : (m3 : WithTop ℤ) ≤ nu hc R q u3 := hm3 ▸ min_le_left _ _
  have hm3y : (m3 : WithTop ℤ) ≤ nu hc R q (Y - v3) := hm3 ▸ min_le_right _ _
  have hm1n : (0 : WithTop ℤ) ≤ m1 := hm1 ▸ le_min (n_d.trans kd1) n_y1
  have hm2n : (0 : WithTop ℤ) ≤ m2 := hm2 ▸ le_min (n_d.trans kd2) n_y2
  -- integer facts
  have k1' : o1 + o2 = od + od + o3 := by rw [hod, ho1, ho2, ho3] at k1; exact_mod_cast k1
  have kd1' : od ≤ o1 := by rw [hod, ho1] at kd1; exact_mod_cast kd1
  have kd2' : od ≤ o2 := by rw [hod, ho2] at kd2; exact_mod_cast kd2
  have hm1u' : m1 ≤ o1 := by have := hm1u; rw [ho1] at this; exact_mod_cast this
  have hm2u' : m2 ≤ o2 := by have := hm2u; rw [ho2] at this; exact_mod_cast this
  have hm1n' : 0 ≤ m1 := by exact_mod_cast hm1n
  have hm2n' : 0 ≤ m2 := by exact_mod_cast hm2n
  have nn_add' : ∀ a b : L, 0 ≤ nu hc R q a → 0 ≤ nu hc R q b → 0 ≤ nu hc R q (a + b) :=
    fun a b ha hb => le_trans (le_min ha hb) (nu_add hc R q a b)
  have nn_sub' : ∀ a b : L, 0 ≤ nu hc R q a → 0 ≤ nu hc R q b → 0 ≤ nu hc R q (a - b) :=
    fun a b ha hb => le_trans (le_min ha hb) (nu_sub hc R q a b)
  have nn_mul' : ∀ a b : L, 0 ≤ nu hc R q a → 0 ≤ nu hc R q b → 0 ≤ nu hc R q (a * b) :=
    fun a b ha hb => by rw [nu_mul]; exact add_nonneg ha hb
  have n_ccle : 0 ≤ nu hc R q ccL := n_cc.ge
  -- a generic lower bound `m3 ≤ ν(a·(Y − v3) + u3·b)`
  have gen : ∀ a b : L, 0 ≤ nu hc R q a → 0 ≤ nu hc R q b →
      (m3 : WithTop ℤ) ≤ nu hc R q (a * (Y - v3) + u3 * b) := by
    intro a b ha hb
    refine le_trans (le_min ?_ ?_) (nu_add hc R q _ _)
    · rw [nu_mul]; exact hm3y.trans (le_add_of_nonneg_left ha)
    · rw [nu_mul]; exact hm3u.trans (le_add_of_nonneg_right hb)
  set X := nu hc R q dL + (m3 : WithTop ℤ) with hX
  -- A: `X ≤ m1 + m2`
  have hA1 : X ≤ nu hc R q u1 + nu hc R q u2 := by
    rw [← nu_mul, I1, nu_mul, nu_mul, nu_mul]
    exact add_le_add le_rfl (hm3u.trans (le_add_of_nonneg_left (add_nonneg n_d n_ccle)))
  have hA2 : X ≤ nu hc R q u1 + nu hc R q (Y - v2) := by
    rw [← nu_mul, I2, nu_mul]
    exact add_le_add le_rfl
      (gen _ _ n_e1 (nn_sub' _ _ (nn_mul' _ _ n_ccle n_X2) (nn_mul' _ _ n_e1 n_r)))
  have hA3 : X ≤ nu hc R q (Y - v1) + nu hc R q u2 := by
    rw [← nu_mul, mul_comm, I3, nu_mul]
    exact add_le_add le_rfl
      (gen _ _ n_e2 (nn_sub' _ _ (nn_mul' _ _ n_ccle n_X1) (nn_mul' _ _ n_e2 n_r)))
  have hA4 : X ≤ nu hc R q (Y - v1) + nu hc R q (Y - v2) := by
    rw [← nu_mul, I4, nu_mul]
    exact add_le_add le_rfl (gen _ _ (by rw [nu_neg]; exact n_g) (nn_add' _ _ (nn_mul' _ _ n_ccle
      (nn_add' _ _ (nn_mul' _ _ n_s1 n_a2) (nn_mul' _ _ n_s2 n_a1))) (nn_mul' _ _ n_g n_r)))
  have hA : X ≤ (m1 : WithTop ℤ) + m2 := by
    rw [hm1, hm2]; exact le_min_add_min hA1 hA2 hA3 hA4
  -- B1: `m1 + m2 ≤ ν d + ν u3`
  have hB1' : m1 + m2 ≤ od + o3 := by
    rcases le_or_gt m1 0 with h1 | h1
    · omega
    rcases le_or_gt m2 0 with h2 | h2
    · omega
    have h3 := hspec h1 h2
    rw [hod, ho1, ho2] at h3
    have h4 : od + m1 + m2 ≤ o1 + o2 := by exact_mod_cast h3
    omega
  have hB1 : (m1 : WithTop ℤ) + m2 ≤ nu hc R q dL + nu hc R q u3 := by
    rw [hod, ho3]; exact_mod_cast hB1'
  -- B2: `m1 + m2 ≤ ν d + ν(Y − v3)`
  have hB2 : (m1 : WithTop ℤ) + m2 ≤ nu hc R q dL + nu hc R q (Y - v3) := by
    rw [← nu_mul, show dL * (Y - v3) = dL * (Y - w) + dL * u3 * r by rw [H5]; ring, IB]
    refine le_trans (le_min ?_ ?_) (nu_add hc R q _ _)
    · refine le_trans (le_min (le_trans (le_min ?_ ?_) (nu_add hc R q _ _)) ?_) (nu_sub hc R q _ _)
      · rw [nu_mul, nu_mul, add_assoc]
        exact (add_le_add hm1u hm2y).trans (le_add_of_nonneg_left n_s1)
      · rw [nu_mul, nu_mul, add_assoc, add_comm (m1 : WithTop ℤ)]
        exact (add_le_add hm2u hm1y).trans (le_add_of_nonneg_left n_s2)
      · rw [nu_mul, nu_mul]
        exact (add_le_add hm1y hm2y).trans (le_add_of_nonneg_left n_s3)
    · rw [nu_mul, nu_mul]
      exact hB1.trans (le_add_of_nonneg_right n_r)
  have hB : (m1 : WithTop ℤ) + m2 ≤ X := by
    rw [hX, hm3, ← min_add_add_left]; exact le_min hB1 hB2
  have heq : X = (m1 : WithTop ℤ) + m2 := le_antisymm hA hB
  rw [hX, hod] at heq
  have h5 : od + m3 = m1 + m2 := by exact_mod_cast heq
  have h6 : (q.phi hc R dL).order = od := by exact_mod_cast hord
  rw [h6]; omega

/-- `hspec` at an ordinary place: if both pairs pass through the point, `ν(d) = 0`. -/
lemma hspec_ord (hc : checkCurve inp c = true) (R : HypRealization inp C L) {q : Place inp C}
    {α : C} {G : PowerSeries C} (hk : KOrd inp q α G) {u1 u2 v1 v2 dL g : L}
    (L4 : v1 + v2 = dL * g) (n_g : 0 ≤ nu hc R q g) (n_d : 0 ≤ nu hc R q dL) (hdL : dL ≠ 0)
    {m1 m2 : ℤ} (hm1 : (m1 : WithTop ℤ) = min (nu hc R q u1) (nu hc R q (R.y - v1)))
    (hm2 : (m2 : WithTop ℤ) = min (nu hc R q u2) (nu hc R q (R.y - v2))) :
    0 < m1 → 0 < m2 → nu hc R q dL + (m1 : WithTop ℤ) + m2 ≤ nu hc R q u1 + nu hc R q u2 := by
  intro h1 h2
  obtain ⟨od, hod⟩ : ∃ o : ℤ, nu hc R q dL = o := ⟨_, nu_eq_order hc R q hdL⟩
  have hy1 : (1 : WithTop ℤ) ≤ nu hc R q (R.y - v1) :=
    (by exact_mod_cast h1 : (1 : WithTop ℤ) ≤ m1).trans (hm1 ▸ min_le_right _ _)
  have hy2 : (1 : WithTop ℤ) ≤ nu hc R q (R.y - v2) :=
    (by exact_mod_cast h2 : (1 : WithTop ℤ) ≤ m2).trans (hm2 ▸ min_le_right _ _)
  -- `ν(y + y) = 0`
  have hyy : nu hc R q (R.y + R.y) = 0 := by
    have hG2 : PowerSeries.constantCoeff (G + G) ≠ 0 := by
      rw [map_add, ← two_mul]; exact mul_ne_zero two_ne_zero hk.2.2.1
    rw [nu, map_add, Place.phi_y, hk.2.1, ← map_add,
      ← HahnSeries.order_eq_orderTop_of_ne_zero (ofPS_ne_zero hG2), order_ofPS_unit hG2]; rfl
  have hod0 : od ≤ 0 := by
    by_contra hpos
    have hd1 : (1 : WithTop ℤ) ≤ nu hc R q (dL * g) := by
      rw [nu_mul, hod]; exact (by exact_mod_cast (not_le.1 hpos) : (1 : WithTop ℤ) ≤ od).trans
        (le_add_of_nonneg_right n_g)
    have : (1 : WithTop ℤ) ≤ nu hc R q (R.y + R.y) := by
      rw [show R.y + R.y = (R.y - v1) + (R.y - v2) + dL * g by rw [← L4]; ring]
      exact le_trans (le_min (le_trans (le_min hy1 hy2) (nu_add hc R q _ _)) hd1)
        (nu_add hc R q _ _)
    rw [hyy] at this; exact absurd this (by decide)
  have hod' : 0 ≤ od := by rw [hod] at n_d; exact_mod_cast n_d
  have : od = 0 := le_antisymm hod0 hod'
  rw [hod, this, WithTop.coe_zero, zero_add]
  exact add_le_add (hm1 ▸ min_le_left _ _) (hm2 ▸ min_le_left _ _)

/-- `hspec` at a Weierstrass place: then `m₁ = m₂ = 1` and `ν(u₂) ≥ 2`. -/
lemma hspec_wei (hc : checkCurve inp c = true) (R : HypRealization inp C L) {q : Place inp C}
    {α : C} {G : PowerSeries C} (hk : KWei inp q α G) {U1 U2 V1 V2 : C[X]} {dL e1 : L}
    (hU2 : U2 ≠ 0) (L1 : xr R U1 = dL * e1) (n_e1 : 0 ≤ nu hc R q e1)
    {m1 m2 : ℤ} (hm1 : (m1 : WithTop ℤ) = min (nu hc R q (xr R U1)) (nu hc R q (R.y - xr R V1)))
    (hm2 : (m2 : WithTop ℤ) = min (nu hc R q (xr R U2)) (nu hc R q (R.y - xr R V2))) :
    0 < m1 → 0 < m2 →
      nu hc R q dL + (m1 : WithTop ℤ) + m2 ≤ nu hc R q (xr R U1) + nu hc R q (xr R U2) := by
  intro h1 h2
  have hm1le : m1 ≤ 1 := by
    have := (hm1 ▸ min_le_right _ _ : (m1 : WithTop ℤ) ≤ _).trans (nu_y_sub_wei_le hc R hk V1)
    exact_mod_cast this
  have hm2le : m2 ≤ 1 := by
    have := (hm2 ▸ min_le_right _ _ : (m2 : WithTop ℤ) ≤ _).trans (nu_y_sub_wei_le hc R hk V2)
    exact_mod_cast this
  have hu2 : (m2 : WithTop ℤ) ≤ nu hc R q (xr R U2) := hm2 ▸ min_le_left _ _
  rw [nu_xr_wei hc R hk hU2] at hu2 ⊢
  have hu2' : m2 ≤ 2 * rootMultiplicity α U2 := by exact_mod_cast hu2
  have hd : nu hc R q dL ≤ nu hc R q (xr R U1) := by
    rw [L1, nu_mul]; exact le_add_of_nonneg_right n_e1
  have : (m1 : WithTop ℤ) + m2 ≤ ((2 * rootMultiplicity α U2 : ℕ) : ℤ) := by
    have h3 : m1 + m2 ≤ 2 * (rootMultiplicity α U2 : ℤ) := by omega
    exact_mod_cast h3
  rw [add_assoc]; exact add_le_add hd this


/-- **V3, with its function:** `div(D₁) + div(D₂) − div(compose D₁ D₂) = div(d(x))`, `d` the
`gcd`-part `composeD D₁ D₂` (over `ℚ(√d)`, mapped by `σ`). -/
theorem compose_div_fn {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true)
    (hodd : Odd (pdeg inp.P)) (R : HypRealization inp C L) {d : ℚ} [Fact (¬ IsSquare d)]
    (σ : QF d →+* C) (D₁ D₂ : MP (QF d)) (h₁ : D₁.Valid (polyQF d inp.P))
    (h₂ : D₂.Valid (polyQF d inp.P)) :
    HasDivG hc R (xr R ((tp (composeD D₁ D₂)).map σ))
      (mpDiv σ D₁ + mpDiv σ D₂ - mpDiv σ (compose (polyQF d inp.P) D₁ D₂)) := by
  set PQ := polyQF d inp.P with hPQ
  obtain ⟨hv3, -⟩ := compose_valid h₁ h₂
  obtain ⟨e1, e2, g, w, r, X1, X2, s1, s2, s3, cc, hcc, hd0, H1, H2, H3, H4, H5, H6, H7, H8,
    H9⟩ := (compose_data h₁ h₂).ex
  set d0 := tp (composeD D₁ D₂)
  rw [valid_iff] at h₁ h₂ hv3
  obtain ⟨a1, HA1⟩ := h₁.2.2
  obtain ⟨a2, HA2⟩ := h₂.2.2
  set D₃ := compose PQ D₁ D₂ with hD₃
  -- the map to `L`
  set φ : (QF d)[X] →+* L := (xr R).comp (Polynomial.mapRingHom σ) with hφ
  have hφinj : Function.Injective φ :=
    (xr_injective R).comp (Polynomial.map_injective σ σ.injective)
  have hPk := tp_polyQF_map σ inp
  have hY : R.y ^ 2 = φ (tp PQ) := by
    rw [R.rad, HypRealization.ev_eq, show iota inp.P = Pc (C := C) inp from rfl, Pc_eq' hc]
    show _ = xr R ((tp PQ).map σ); rw [hPk]; rfl
  -- the relations in `L`
  have L1 := congrArg φ H1; have L2 := congrArg φ H2; have L3 := congrArg φ H3
  have L4 := congrArg φ H4; have L5 := congrArg φ H5; have L6 := congrArg φ H6
  have L7 := congrArg φ H7; have L8 := congrArg φ H8; have L9 := congrArg φ H9
  have LA1 := congrArg φ HA1; have LA2 := congrArg φ HA2
  simp only [map_mul, map_add, map_sub, map_pow] at L1 L2 L3 L4 L5 L6 L7 L8 L9 LA1 LA2
  have hdL : φ d0 ≠ 0 := fun h0 => hd0 (hφinj (h0.trans (map_zero φ).symm))
  set Y := R.y
  set u1 := φ (tp D₁.u); set u2 := φ (tp D₂.u); set u3 := φ (tp D₃.u)
  set v1 := φ (tp D₁.v); set v2 := φ (tp D₂.v); set v3 := φ (tp D₃.v)
  have I1 := ComposeIdent.p1 L1 L2 L3
  have I2 := ComposeIdent.p2 (y := Y) L1 L2 L3 L5 L7
  have I3 := ComposeIdent.p3 (y := Y) L1 L2 L3 L5 L6
  have I4 := ComposeIdent.p4 hdL L1 L2 L3 L4 L5 L8 L9 LA1 LA2 hY
  have IB := ComposeIdent.hB (y := Y) L8 L9 hY
  -- validity over `C`
  have hinj : Function.Injective σ := σ.injective
  have hdvC : ∀ {D : MP (QF d)}, (tp D.u).Monic → tp D.u ∣ tp PQ - tp D.v ^ 2 →
      (tp D.u).map σ ∣ Pk (C := C) inp - ((tp D.v).map σ) ^ 2 := by
    intro D _ hd; rw [← hPk]; simpa [Polynomial.map_sub, Polynomial.map_pow] using Polynomial.map_dvd σ hd
  have hu0C : ∀ {D : MP (QF d)}, (tp D.u).Monic → (tp D.u).map σ ≠ 0 :=
    fun hm => (Polynomial.map_ne_zero_iff hinj).2 hm.ne_zero
  have hoddk : Odd (Pk (C := C) inp).natDegree := by rw [Pk_natDegree_eq]; exact hodd
  refine ⟨hdL, fun q hq => ?_⟩
  rcases used_kinds hc hodd hq with ⟨α, G, hk⟩ | ⟨α, G, hk⟩ | ⟨G, hk⟩
  rotate_left 2
  · -- `∞`: degree arithmetic
    have hd0C : d0.map σ ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hd0
    have hinv : (Polynomial.aeval (T⁻¹ : LaurentSeries C) (d0.map σ)).order =
        -((d0.map σ).natDegree : ℤ) := by
      have := order_expand_inv_poly (C := C) hd0C; rwa [expand_algebraMap] at this
    have hinv0 : Polynomial.aeval (T⁻¹ : LaurentSeries C) (d0.map σ) ≠ 0 := isTransc_inv _ hd0C
    rw [ptcG_inf hk, Pi.sub_apply, Pi.add_apply]
    show (q.phi hc R (xr R (d0.map σ))).order = _
    rw [phi_xr, hk.1, aeval_sq2, order_sq2 hinv0, hinv]
    simp only [mpDiv]
    rw [CPolynomial.natDegree_toPoly, CPolynomial.natDegree_toPoly, CPolynomial.natDegree_toPoly,
      natDegree_map_eq_of_injective hinj]
    have hE1 : e1 ≠ 0 := by intro h0; rw [h0, mul_zero] at H1; exact h₁.1.ne_zero H1
    have hE2 : e2 ≠ 0 := by intro h0; rw [h0, mul_zero] at H2; exact h₂.1.ne_zero H2
    have k1 : (tp D₁.u).natDegree = d0.natDegree + e1.natDegree := by rw [H1, natDegree_mul hd0 hE1]
    have k2 : (tp D₂.u).natDegree = d0.natDegree + e2.natDegree := by rw [H2, natDegree_mul hd0 hE2]
    have k3 : e1.natDegree + e2.natDegree = (tp D₃.u).natDegree := by
      rw [← natDegree_mul hE1 hE2, H3, natDegree_C_mul hcc]
    omega
  all_goals
    have hfin : KFin inp q := by
      first | exact Or.inl ⟨α, G, hk⟩ | exact Or.inr ⟨α, G, hk⟩
    have nX : ∀ a : (QF d)[X], 0 ≤ nu hc R q (φ a) := fun a => nu_xr_nonneg hc R hfin _
    have hcc' : σ cc ≠ 0 := (_root_.map_ne_zero σ).2 hcc
    have n_cc : nu hc R q (φ (Polynomial.C cc)) = 0 := by
      have e : φ (Polynomial.C cc) = xr R (Polynomial.C (σ cc)) := by
        rw [hφ, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C]
      rw [e]; exact nu_xr_C hc R q hcc'
    have hφu : ∀ {D : MP (QF d)}, (tp D.u).Monic → φ (tp D.u) ≠ 0 := fun hm h0 =>
      hm.ne_zero (hφinj (h0.trans (map_zero φ).symm))
  · -- an ordinary place
    rw [ptcG_ord hk, Pi.sub_apply, Pi.add_apply]
    simp only [mpDiv]
    refine finite_core hc R q I1 I2 I3 I4 IB L5 L1 L2 (nX _) (nX _) (nX _) (nX _) (nX _) (nX _)
      (nX _) (nX _) (nX _) (nX _) (nX _) n_cc (nX _) (nu_y_sub_nonneg hc R hfin _)
      (nu_y_sub_nonneg hc R hfin _) hdL (hφu h₁.1) (hφu h₂.1) (hφu hv3.1)
      (mu_ord hc R hoddk hk (hu0C h₁.1) (hdvC h₁.1 h₁.2.2))
      (mu_ord hc R hoddk hk (hu0C h₂.1) (hdvC h₂.1 h₂.2.2))
      (mu_ord hc R hoddk hk (hu0C hv3.1) (hdvC hv3.1 hv3.2.2))
      (hspec_ord hc R hk L4 (nX _) (nX _) hdL
        (mu_ord hc R hoddk hk (hu0C h₁.1) (hdvC h₁.1 h₁.2.2))
        (mu_ord hc R hoddk hk (hu0C h₂.1) (hdvC h₂.1 h₂.2.2)))
  · -- a Weierstrass place
    rw [ptcG_wei hk, Pi.sub_apply, Pi.add_apply]
    simp only [mpDiv]
    refine finite_core hc R q I1 I2 I3 I4 IB L5 L1 L2 (nX _) (nX _) (nX _) (nX _) (nX _) (nX _)
      (nX _) (nX _) (nX _) (nX _) (nX _) n_cc (nX _) (nu_y_sub_nonneg hc R hfin _)
      (nu_y_sub_nonneg hc R hfin _) hdL (hφu h₁.1) (hφu h₂.1) (hφu hv3.1)
      (mu_wei hc R hoddk hk (hu0C h₁.1) (hdvC h₁.1 h₁.2.2))
      (mu_wei hc R hoddk hk (hu0C h₂.1) (hdvC h₂.1 h₂.2.2))
      (mu_wei hc R hoddk hk (hu0C hv3.1) (hdvC hv3.1 hv3.2.2))
      (hspec_wei hc R hk (hu0C h₂.1) L1 (nX _)
        (mu_wei hc R hoddk hk (hu0C h₁.1) (hdvC h₁.1 h₁.2.2))
        (mu_wei hc R hoddk hk (hu0C h₂.1) (hdvC h₂.1 h₂.2.2)))

/-- **V3 (the composition step's divisor identity).** `div(D₁) + div(D₂) − div(compose D₁ D₂)` is
principal. -/
theorem compose_div {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true)
    (hodd : Odd (pdeg inp.P)) (R : HypRealization inp C L) {d : ℚ} [Fact (¬ IsSquare d)]
    (σ : QF d →+* C) (D₁ D₂ : MP (QF d)) (h₁ : D₁.Valid (polyQF d inp.P))
    (h₂ : D₂.Valid (polyQF d inp.P)) :
    ∃ h : L, HasDivG hc R h
      (mpDiv σ D₁ + mpDiv σ D₂ - mpDiv σ (compose (polyQF d inp.P) D₁ D₂)) :=
  ⟨_, compose_div_fn hc hodd R σ D₁ D₂ h₁ h₂⟩

end V3

end Risch.Jac
