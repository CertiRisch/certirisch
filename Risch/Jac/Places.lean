import Risch.Tor.AJ.Core


/-!
# J5a prototype (against the real library): the order of `y − v(x)` at an ordinary place

For `y² = P` of any degree, `v ∈ C[x]`, and a place `q` over `x = α` with `P(α) ≠ 0` (`q.s = α + T`,
`q.yp = G` a power series with `G² = P(α + T)`, `G(0) ≠ 0`): **`ord_q(y − v)`** is
* `0` if `v(α) ≠ G(0)` (the other branch),
* `rootMultiplicity α (P − v²)` if `v(α) = G(0)` (`(y − v)(y + v) = P − v²` and `y + v` is a unit).
This is the main case of the Cantor-step relations (J5a). It uses the library's `Place`, `phi_y`,
`Place.phi_psi`, `expand_shift_poly`, `kap`, and nothing genus-specific.

Ported from the spike (`spike/jacobian` `1791087`, `j5a/`).
-/

universe u

namespace Risch.Jac.Places

open Risch Risch.Hyp Risch.Tor.AJ Polynomial Laurent HahnSeries

variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]

/-- The order of a polynomial's Laurent embedding is its trailing degree. -/
lemma order_kap {g : C[X]} (hg : g ≠ 0) : (kap g).order = g.natTrailingDegree := by
  rw [kap_eq]
  apply order_eq_of
  · rw [HahnSeries.ofPowerSeries_apply_coeff]
    simpa [Polynomial.coeff_coe] using trailingCoeff_nonzero_iff_nonzero.mpr hg
  · intro n hn
    rcases lt_or_ge n 0 with h | h
    · exact ofPS_coeff_neg _ h
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
      rw [HahnSeries.ofPowerSeries_apply_coeff, Polynomial.coeff_coe]
      exact coeff_eq_zero_of_lt_natTrailingDegree (by exact_mod_cast hn)

/-- `ord_{α+T}` of a polynomial is its root multiplicity at `α`. -/
lemma order_kap_taylor {g : C[X]} (hg : g ≠ 0) (α : C) :
    (kap (taylor α g)).order = rootMultiplicity α g := by
  have ht : taylor α g ≠ 0 := fun h => hg ((taylor_injective α) (by rw [h, map_zero]))
  rw [order_kap ht, rootMultiplicity_eq_natTrailingDegree, taylor_apply]

/-- **The Laurent core.** -/
theorem order_branch_sub {P v : C[X]} {α : C} {G : PowerSeries C}
    (hG : G ^ 2 = (taylor α P : PowerSeries C)) (hG0 : PowerSeries.constantCoeff G ≠ 0) :
    (v.eval α ≠ PowerSeries.constantCoeff G →
      (ofPowerSeries ℤ C G - kap (taylor α v)).order = 0) ∧
    (v.eval α = PowerSeries.constantCoeff G → P - v ^ 2 ≠ 0 →
      (ofPowerSeries ℤ C G - kap (taylor α v)).order = rootMultiplicity α (P - v ^ 2)) := by
  have hK0 : (kap (taylor α v)).coeff 0 = v.eval α := by
    rw [kap_eq, ofPS_coeff_zero, ofPS_coe_constantCoeff, taylor_coeff_zero]
  have hG0' : (ofPowerSeries ℤ C G).coeff 0 = PowerSeries.constantCoeff G := ofPS_coeff_zero G
  -- a series in `C⟦T⟧ ⊂ C((T))` with nonzero constant term has order 0
  have hNN : ∀ F : LaurentSeries C, NN F → F.coeff 0 ≠ 0 → F.order = 0 := fun F hF h0 =>
    order_eq_of h0 (fun n hn => hF n hn)
  have hnnG : NN (ofPowerSeries ℤ C G) := nn_ofPS G
  have hnnK : NN (kap (taylor α v)) := by rw [kap_eq]; exact nn_ofPS _
  refine ⟨fun hne => hNN _ (nn_sub hnnG hnnK) ?_, fun heq hP => ?_⟩
  · rw [HahnSeries.coeff_sub, hG0', hK0]; exact sub_ne_zero.mpr (Ne.symm hne)
  · -- `(G − v)(G + v) = P − v²` near `α`, and `G + v` is a unit
    have hprod : (ofPowerSeries ℤ C G - kap (taylor α v)) * (ofPowerSeries ℤ C G + kap (taylor α v)) =
        kap (taylor α (P - v ^ 2)) := by
      have hG' : ofPowerSeries ℤ C G ^ 2 = kap (taylor α P) := by
        rw [← map_pow, hG, kap_eq]
      rw [map_sub, taylor_pow, map_sub, map_pow, ← hG']; ring
    have hc0 : (ofPowerSeries ℤ C G + kap (taylor α v)).coeff 0 ≠ 0 := by
      rw [HahnSeries.coeff_add, hG0', hK0, heq, ← two_mul]
      exact mul_ne_zero two_ne_zero hG0
    have hplus : (ofPowerSeries ℤ C G + kap (taylor α v)).order = 0 := hNN _ (nn_add hnnG hnnK) hc0
    have hne : ofPowerSeries ℤ C G - kap (taylor α v) ≠ 0 := by
      intro h0
      rw [h0, zero_mul, eq_comm] at hprod
      have ht : taylor α (P - v ^ 2) ≠ 0 := fun h => hP ((taylor_injective α) (by rw [h, map_zero]))
      exact kap_ne_zero ht hprod
    have hne' : ofPowerSeries ℤ C G + kap (taylor α v) ≠ 0 := by
      intro h0; rw [h0] at hc0; exact hc0 rfl
    have := congrArg HahnSeries.order hprod
    rw [HahnSeries.order_mul hne hne', hplus, add_zero,
      order_kap_taylor hP] at this
    exact this

variable {L : Type u} [Field L] [Differential L] [Algebra C L]
variable {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true) (R : HypRealization inp C L)

/-- **At an ordinary place of the library** (`place1 α` or its sign change): `ord_q(y − v)`. -/
theorem order_y_sub_v (q : Place inp C) {α : C} (hs : q.s = algebraMap C (LaurentSeries C) α + T)
    {G : PowerSeries C} (hy : q.yp = ofPowerSeries ℤ C G)
    (hG : G ^ 2 = (taylor α (Pk (C := C) inp) : PowerSeries C)) (hG0 : PowerSeries.constantCoeff G ≠ 0)
    (v : C[X]) (hv : v.eval α = PowerSeries.constantCoeff G) (hP : Pk (C := C) inp - v ^ 2 ≠ 0) :
    (q.phi hc R (R.y - R.psi (algebraMap C[X] (RatFunc C) v))).order =
      rootMultiplicity α (Pk (C := C) inp - v ^ 2) := by
  have hexp : q.phi hc R (R.psi (algebraMap C[X] (RatFunc C) v)) = kap (taylor α v) := by
    rw [Place.phi_psi]
    have : q.hs = (hs ▸ isTransc_shift α) := rfl
    revert this
    obtain ⟨s, hs', yp, hy'⟩ := q
    simp only at hs
    subst hs
    intro _
    exact expand_shift_poly α v
  rw [map_sub, Place.phi_y, hexp, hy]
  exact (order_branch_sub hG hG0).2 hv hP

end Risch.Jac.Places


/-!
# J5a prototype (against the real library): the divisor identity of one Cantor reduction step

`y² = P` with `P` separable of odd degree `n`. A reduction step: `P − v² = c·u·u′` (`c ≠ 0`), with
`D = div(u, v)`, `D′ = div(u′, v′)` and `v′ ≡ −v` at the roots of `u′`. Then

  `div((y + v)/u) = D′ − D + (deg u − deg u′)·∞`,

checked place by place, with multiplicities:
* **ordinary** place over `α` on the branch `β` (`β² = P(α) ≠ 0`):
  `ord = [−v(α) = β]·mult_α u′ − [v(α) = β]·mult_α u` (`ord_ordinary`);
* **Weierstrass** place over `α` (`P(α) = 0`; parameter `T`, `x = α + T²`):
  `ord = mult_α u′ − mult_α u` (`ord_weierstrass`; each is `0` or `1`);
* **`∞`** (`x = T⁻²`, `y = T⁻ⁿ·G(T²)`): `ord = deg u − deg u′` (`ord_infinity`).

(With the convention `v′ ≡ v` the function is `(y − v)/u` and `D′` becomes `ιD′`.)

Laurent-level statements first; then the link to the library's `Place` (`ord_place_*`).

Ported from the spike (`spike/jacobian` `1791087`, `j5a/`).
-/


namespace Risch.Jac.Places

open Risch Risch.Hyp Risch.Tor.AJ Polynomial Laurent HahnSeries
open Classical

variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]

local notation "κ" => algebraMap C (LaurentSeries C)

lemma order_ofPS_unit {G : PowerSeries C} (hG0 : PowerSeries.constantCoeff G ≠ 0) :
    (ofPowerSeries ℤ C G).order = 0 :=
  order_eq_of (by rw [ofPS_coeff_zero]; exact hG0) (fun n hn => ofPS_coeff_neg G hn)

lemma ofPS_ne_zero {G : PowerSeries C} (hG0 : PowerSeries.constantCoeff G ≠ 0) :
    ofPowerSeries ℤ C G ≠ 0 := by
  intro h; have := congrArg (fun F => F.coeff 0) h; simp [ofPS_coeff_zero] at this; exact hG0 this

omit [IsAlgClosed C] [CharZero C] in
/-- The root multiplicities of a factorization `P − v² = c·u·u′`. -/
lemma mult_factor {P v u u' : C[X]} {c : C} (hc : c ≠ 0) (hu : u ≠ 0) (hu' : u' ≠ 0)
    (h : P - v ^ 2 = Polynomial.C c * u * u') (α : C) :
    rootMultiplicity α (P - v ^ 2) = rootMultiplicity α u + rootMultiplicity α u' := by
  rw [h, rootMultiplicity_mul (by simp [hc, hu, hu']), rootMultiplicity_mul (by simp [hc, hu]),
    rootMultiplicity_C, zero_add]

/-! ### Ordinary places -/

/-- **Ordinary place** (Laurent level): `G² = P(α + T)`, `β = G(0)`. -/
theorem ord_ordinary {P v u u' : C[X]} {c : C} (hc : c ≠ 0) (hu : u ≠ 0) (hu' : u' ≠ 0)
    (h : P - v ^ 2 = Polynomial.C c * u * u') {α : C} {G : PowerSeries C}
    (hG : G ^ 2 = (taylor α P : PowerSeries C)) (hG0 : PowerSeries.constantCoeff G ≠ 0) :
    ((ofPowerSeries ℤ C G + kap (taylor α v)) / kap (taylor α u)).order =
      (if -v.eval α = PowerSeries.constantCoeff G then (rootMultiplicity α u' : ℤ) else 0) -
        (if v.eval α = PowerSeries.constantCoeff G then (rootMultiplicity α u : ℤ) else 0) := by
  set β := PowerSeries.constantCoeff G
  have hβ2 : β ^ 2 = P.eval α := by
    have := congrArg PowerSeries.constantCoeff hG
    rwa [map_pow, ofPS_coe_constantCoeff, taylor_coeff_zero] at this
  have hβ : β ≠ 0 := hG0
  have hPv : P - v ^ 2 ≠ 0 := by rw [h]; simp [hc, hu, hu']
  have hneg : ofPowerSeries ℤ C G + kap (taylor α v) = ofPowerSeries ℤ C G - kap (taylor α (-v)) := by
    rw [map_neg, map_neg, sub_neg_eq_add]
  have hPv' : P - (-v) ^ 2 = P - v ^ 2 := by ring
  have hut : taylor α u ≠ 0 := fun h0 => hu ((taylor_injective α) (by rw [h0, map_zero]))
  have hnum_ne : ofPowerSeries ℤ C G + kap (taylor α v) ≠ 0 := by
    intro h0
    have := congrArg (fun F => F.coeff 0) h0
    simp only [HahnSeries.coeff_add, ofPS_coeff_zero, kap_eq, ofPS_coe_constantCoeff,
      taylor_coeff_zero, HahnSeries.coeff_zero] at this
    -- `β = −v(α)`; then `P − v²` has a root at `α`, fine; but the series itself is not `0`:
    -- its square is `P − v²` times a unit near `α`, nonzero
    have hprod : (ofPowerSeries ℤ C G - kap (taylor α v)) * (ofPowerSeries ℤ C G + kap (taylor α v)) =
        kap (taylor α (P - v ^ 2)) := by
      have hG' : ofPowerSeries ℤ C G ^ 2 = kap (taylor α P) := by rw [← map_pow, hG, kap_eq]
      rw [map_sub, taylor_pow, map_sub, map_pow, ← hG']; ring
    rw [h0, mul_zero, eq_comm] at hprod
    exact kap_ne_zero (fun h1 => hPv ((taylor_injective α) (by rw [h1, map_zero]))) hprod
  rw [order_div hnum_ne (kap_ne_zero hut), order_kap_taylor hu]
  by_cases h1 : -v.eval α = β
  · -- `y + v` vanishes to order `mult_α(P − v²) = mult u + mult u′`
    have hv : (-v).eval α = β := by rw [eval_neg]; exact h1
    rw [hneg, (order_branch_sub hG hG0).2 hv (by rw [hPv']; exact hPv), hPv',
      mult_factor hc hu hu' h, ite_eq_left h1, ite_eq_right (fun h2 => hβ (by linear_combination -(h1 + h2) / 2))]
    push_cast; ring
  · have hv : (-v).eval α ≠ β := by rw [eval_neg]; exact h1
    rw [hneg, (order_branch_sub hG hG0).1 hv, ite_eq_right h1]
    by_cases h2 : v.eval α = β
    · rw [ite_eq_left h2]
    · -- `α` is not a root of `u`: `v(α)² ≠ P(α)`
      rw [ite_eq_right h2]
      have hr : rootMultiplicity α u = 0 := by
        rw [rootMultiplicity_eq_zero_iff]
        intro hroot
        have : (P - v ^ 2).eval α = 0 := by
          rw [h, eval_mul, eval_mul, hroot, mul_zero, zero_mul]
        rw [eval_sub, eval_pow, ← hβ2, sub_eq_zero] at this
        have : (β - v.eval α) * (β + v.eval α) = 0 := by linear_combination this
        rcases mul_eq_zero.1 this with h3 | h3
        · exact (h2 (by linear_combination -h3)).elim
        · exact (h1 (by linear_combination -h3)).elim
      rw [hr]; simp

/-! ### Weierstrass places -/

/-- **Weierstrass place** (Laurent level): `P(α) = 0`, `P` separable, `y = T·G(T²)`, `x = α + T²`. -/
theorem ord_weierstrass {P v u u' : C[X]} {c : C} (hc : c ≠ 0) (hu : u ≠ 0) (hu' : u' ≠ 0)
    (h : P - v ^ 2 = Polynomial.C c * u * u') (hsep : P.Separable) {α : C} (hα : P.eval α = 0)
    {G : PowerSeries C} (hG0 : PowerSeries.constantCoeff G ≠ 0) :
    ((T * sq2 (ofPowerSeries ℤ C G) + sq2 (kap (taylor α v))) / sq2 (kap (taylor α u))).order =
      (rootMultiplicity α u' : ℤ) - rootMultiplicity α u := by
  have hut : taylor α u ≠ 0 := fun h0 => hu ((taylor_injective α) (by rw [h0, map_zero]))
  have hY : (T * sq2 (ofPowerSeries ℤ C G)).order = 1 := by
    rw [HahnSeries.order_mul T_ne_zero ((_root_.map_ne_zero _).mpr (ofPS_ne_zero hG0)), order_T,
      order_sq2 (ofPS_ne_zero hG0), order_ofPS_unit hG0]; simp
  have hY0 : T * sq2 (ofPowerSeries ℤ C G) ≠ 0 :=
    mul_ne_zero T_ne_zero ((_root_.map_ne_zero _).mpr (ofPS_ne_zero hG0))
  -- `mult_α(P − v²) = [v(α) = 0]`
  have hmult : rootMultiplicity α (P - v ^ 2) = if v.eval α = 0 then 1 else 0 := by
    split_ifs with hv
    · -- a simple root: `(P − v²)′(α) = P′(α) ≠ 0`
      apply le_antisymm
      · by_contra hlt
        push Not at hlt
        have hd := (one_lt_rootMultiplicity_iff_isRoot_iterate_derivative
          (by rw [h]; simp [hc, hu, hu'])).1 hlt 1 le_rfl
        simp only [Function.iterate_one, IsRoot, derivative_sub, derivative_pow, eval_sub,
          eval_mul] at hd
        have := hsep.aeval_derivative_ne_zero (x := α) (by simpa [aeval_def] using hα)
        simp only [eval_C, show (2 : ℕ) - 1 = 1 from rfl, pow_one, hv, mul_zero,
          zero_mul, sub_zero] at hd
        exact this (by simpa [aeval_def] using hd)
      · rw [Nat.one_le_iff_ne_zero, ← pos_iff_ne_zero,
          rootMultiplicity_pos (by rw [h]; simp [hc, hu, hu'])]
        simp [IsRoot, hα, hv]
    · rw [rootMultiplicity_eq_zero_iff]
      intro hr; exfalso
      simp [IsRoot, hα, hv] at hr
  have hsum := mult_factor hc hu hu' h α
  rw [hmult] at hsum
  rw [order_div ?_ ((_root_.map_ne_zero _).mpr (kap_ne_zero hut)), order_sq2 (kap_ne_zero hut),
    order_kap_taylor hu]
  · by_cases hv : v.eval α = 0
    · rw [ite_eq_left hv] at hsum
      -- the `y` term has order `1`, the `v` term even order `≥ 2` (or is `0`)
      have hnum : (T * sq2 (ofPowerSeries ℤ C G) + sq2 (kap (taylor α v))).order = 1 := by
        by_cases hv0 : v = 0
        · rw [hv0, map_zero, map_zero, map_zero, add_zero, hY]
        · have hvt : taylor α v ≠ 0 := fun h0 => hv0 ((taylor_injective α) (by rw [h0, map_zero]))
          have hVo : (sq2 (kap (taylor α v))).order = 2 * rootMultiplicity α v := by
            rw [order_sq2 (kap_ne_zero hvt), order_kap_taylor hv0]
          have hm : 1 ≤ rootMultiplicity α v := by
            rw [Nat.one_le_iff_ne_zero, ← pos_iff_ne_zero, rootMultiplicity_pos hv0]; exact hv
          rw [order_add_of_ne hY0 ((_root_.map_ne_zero _).mpr (kap_ne_zero hvt)) (by
            rw [hY, hVo]; omega), hY, hVo]
          omega
      rw [hnum]; omega
    · rw [ite_eq_right hv] at hsum
      have hnum : (T * sq2 (ofPowerSeries ℤ C G) + sq2 (kap (taylor α v))).order = 0 := by
        have hvt : taylor α v ≠ 0 := by
          intro h0; apply hv; rw [← taylor_coeff_zero, h0, Polynomial.coeff_zero]
        have hVo : (sq2 (kap (taylor α v))).order = 0 := by
          rw [order_sq2 (kap_ne_zero hvt), order_kap_eq_zero (by rw [taylor_coeff_zero]; exact hv)]
          simp
        rw [order_add_of_ne hY0 ((_root_.map_ne_zero _).mpr (kap_ne_zero hvt)) (by
          rw [hY, hVo]; omega), hY, hVo]; simp
      rw [hnum]; omega
  · intro h0
    have := congrArg (fun F => F.coeff 1) h0
    simp only [HahnSeries.coeff_add, HahnSeries.coeff_zero] at this
    rw [sq2_coeff_odd _ (by decide : Odd (1 : ℤ)), add_zero, T_eq, HahnSeries.coeff_single_mul,
      sub_self, one_mul] at this
    rw [show (0 : ℤ) = 2 * 0 by rfl, sq2_coeff_even, ofPS_coeff_zero] at this
    exact hG0 this

/-! ### The place at infinity -/

/-- **`∞`** (Laurent level): `deg P = n` odd, `y = T⁻ⁿ·G(T²)`, `x = T⁻²`. -/
theorem ord_infinity {P v u u' : C[X]} {c : C} (hc : c ≠ 0) (hu : u ≠ 0) (hu' : u' ≠ 0)
    (h : P - v ^ 2 = Polynomial.C c * u * u') {n : ℕ} (hn : P.natDegree = n) (hodd : Odd n)
    {G : PowerSeries C} (hG0 : PowerSeries.constantCoeff G ≠ 0) :
    ((T⁻¹ ^ n * sq2 (ofPowerSeries ℤ C G) + sq2 (Polynomial.aeval T⁻¹ v)) /
        sq2 (Polynomial.aeval T⁻¹ u)).order = (u.natDegree : ℤ) - u'.natDegree := by
  have hinv : ∀ {q : C[X]}, q ≠ 0 → (Polynomial.aeval (T⁻¹ : LaurentSeries C) q).order = -(q.natDegree : ℤ) := by
    intro q hq
    have := order_expand_inv_poly (C := C) hq
    rwa [expand_algebraMap] at this
  have hinv0 : ∀ {q : C[X]}, q ≠ 0 → Polynomial.aeval (T⁻¹ : LaurentSeries C) q ≠ 0 := by
    intro q hq h0; have := hinv hq; rw [h0] at this; exact isTransc_inv q hq h0
  have hY0 : T⁻¹ ^ n * sq2 (ofPowerSeries ℤ C G) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (inv_ne_zero T_ne_zero)) ((_root_.map_ne_zero _).mpr (ofPS_ne_zero hG0))
  have hY : (T⁻¹ ^ n * sq2 (ofPowerSeries ℤ C G)).order = -(n : ℤ) := by
    rw [HahnSeries.order_mul (pow_ne_zero _ (inv_ne_zero T_ne_zero))
      ((_root_.map_ne_zero _).mpr (ofPS_ne_zero hG0)), order_T_inv_pow,
      order_sq2 (ofPS_ne_zero hG0), order_ofPS_unit hG0]; simp
  -- `deg u + deg u′ = max(n, 2 deg v)` (distinct parities)
  have hdeg : u.natDegree + u'.natDegree = max n (2 * v.natDegree) := by
    have h1 : (Polynomial.C c * u * u').natDegree = u.natDegree + u'.natDegree := by
      rw [natDegree_mul (by simp [hc, hu]) hu', natDegree_C_mul hc]
    rw [← h1, ← h]
    have h2 : (v ^ 2).natDegree = 2 * v.natDegree := natDegree_pow v 2
    have hne : P.natDegree ≠ (v ^ 2).natDegree := by
      rw [hn, h2]; intro h'; obtain ⟨k, hk⟩ := hodd; omega
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [natDegree_sub_eq_right_of_natDegree_lt hlt, h2]; omega
    · rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hn]; omega
  have hnum : (T⁻¹ ^ n * sq2 (ofPowerSeries ℤ C G) + sq2 (Polynomial.aeval T⁻¹ v)).order =
      -((max n (2 * v.natDegree) : ℕ) : ℤ) := by
    by_cases hv0 : v = 0
    · rw [hv0, map_zero, map_zero, add_zero, hY, natDegree_zero]; simp
    · have hVo : (sq2 (Polynomial.aeval (T⁻¹ : LaurentSeries C) v)).order = -((2 * v.natDegree : ℕ) : ℤ) := by
        rw [order_sq2 (hinv0 hv0), hinv hv0]; push_cast; ring
      rw [order_add_of_ne hY0 ((_root_.map_ne_zero _).mpr (hinv0 hv0)) (by
        rw [hY, hVo]; intro h'; obtain ⟨k, hk⟩ := hodd; omega), hY, hVo]
      push_cast
      omega
  rw [order_div ?_ ((_root_.map_ne_zero _).mpr (hinv0 hu)), hnum, order_sq2 (hinv0 hu), hinv hu]
  · push_cast; omega
  · intro h0; rw [h0, HahnSeries.order_zero] at hnum
    have : (0 : ℤ) = -((max n (2 * v.natDegree) : ℕ) : ℤ) := hnum
    obtain ⟨k, hk⟩ := hodd
    have : max n (2 * v.natDegree) = 0 := by omega
    omega

/-! ### The link to the library's places -/

variable {L : Type u} [Field L] [Differential L] [Algebra C L]
variable {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true) (R : HypRealization inp C L)


/-- The function `(y + v)/u` of a reduction step, in `L`. -/
noncomputable def red_fn (v u : C[X]) : L :=
  (R.y + R.psi (algebraMap C[X] (RatFunc C) v)) / R.psi (algebraMap C[X] (RatFunc C) u)

lemma phi_poly (q : Place inp C) (v : C[X]) :
    q.phi hc R (R.psi (algebraMap C[X] (RatFunc C) v)) = Polynomial.aeval q.s v := by
  rw [Place.phi_psi, expand_algebraMap]

lemma phi_red_fn (q : Place inp C) (v u : C[X]) :
    q.phi hc R (red_fn R v u) = (q.yp + Polynomial.aeval q.s v) / Polynomial.aeval q.s u := by
  rw [red_fn, map_div₀, map_add, Place.phi_y, phi_poly, phi_poly]

/-- **Ordinary places of the library.** -/
theorem ord_place_ordinary {v u u' : C[X]} {c₀ : C} (hc₀ : c₀ ≠ 0) (hu : u ≠ 0) (hu' : u' ≠ 0)
    (h : (Pk (C := C) inp) - v ^ 2 = Polynomial.C c₀ * u * u') (q : Place inp C) {α : C} (hs : q.s = κ α + T)
    {G : PowerSeries C} (hy : q.yp = ofPowerSeries ℤ C G) (hG : G ^ 2 = (taylor α (Pk (C := C) inp) : PowerSeries C))
    (hG0 : PowerSeries.constantCoeff G ≠ 0) :
    (q.phi hc R (red_fn R v u)).order =
      (if -v.eval α = PowerSeries.constantCoeff G then (rootMultiplicity α u' : ℤ) else 0) -
        (if v.eval α = PowerSeries.constantCoeff G then (rootMultiplicity α u : ℤ) else 0) := by
  rw [phi_red_fn, hy, hs, aeval_shift, aeval_shift]
  exact ord_ordinary hc₀ hu hu' h hG hG0

/-- **Weierstrass places of the library.** -/
theorem ord_place_weierstrass {v u u' : C[X]} {c₀ : C} (hc₀ : c₀ ≠ 0) (hu : u ≠ 0) (hu' : u' ≠ 0)
    (h : (Pk (C := C) inp) - v ^ 2 = Polynomial.C c₀ * u * u') (q : Place inp C) {α : C} (hα : (Pk (C := C) inp).eval α = 0)
    (hs : q.s = sq2 (κ α + T)) {G : PowerSeries C} (hy : q.yp = T * sq2 (ofPowerSeries ℤ C G))
    (hG0 : PowerSeries.constantCoeff G ≠ 0) :
    (q.phi hc R (red_fn R v u)).order = (rootMultiplicity α u' : ℤ) - rootMultiplicity α u := by
  rw [phi_red_fn, hy, hs, aeval_sq2, aeval_sq2, aeval_shift, aeval_shift]
  exact ord_weierstrass hc₀ hu hu' h (Pk_separable hc) hα hG0

/-- **The place at `∞` of the library** (odd degree). -/
theorem ord_place_infinity {v u u' : C[X]} {c₀ : C} (hc₀ : c₀ ≠ 0) (hu : u ≠ 0) (hu' : u' ≠ 0)
    (h : (Pk (C := C) inp) - v ^ 2 = Polynomial.C c₀ * u * u') (hodd : Odd (Pk (C := C) inp).natDegree) (q : Place inp C)
    (hs : q.s = sq2 T⁻¹) {G : PowerSeries C}
    (hy : q.yp = T⁻¹ ^ (Pk (C := C) inp).natDegree * sq2 (ofPowerSeries ℤ C G))
    (hG0 : PowerSeries.constantCoeff G ≠ 0) :
    (q.phi hc R (red_fn R v u)).order = (u.natDegree : ℤ) - u'.natDegree := by
  rw [phi_red_fn, hy, hs, aeval_sq2, aeval_sq2]
  exact ord_infinity hc₀ hu hu' h rfl hodd hG0

end Risch.Jac.Places
