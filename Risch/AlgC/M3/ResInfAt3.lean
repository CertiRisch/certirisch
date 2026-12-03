import Risch.AlgC.M3.ResInfQ

/-!
# ADR 0060 stage S3: the residues of `a(x)·y^{e·m}` at a place over `∞` (towards M3-S4)

General part (any curve, any `DPlace`): `φ(vx q) = q(φ x)` (`φ_vx`), polynomials evaluated at a series
of positive order (`eval_pos_*`). Cyclic-specific part (`yⁿ = T`): at a place with `ord φ(x) = −E < 0`,
`V = φ(y)ᵉ·φ(x)^{−d/g}` has `Vᵍ = T̃(φ(x)⁻¹)` (`T̃` the reverse of `T`), order `0`, and `e ∣ E`
(`infV_facts`).
-/

namespace Risch.AlgC.M3

open CompPoly Polynomial Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.G5 HahnSeries
open scoped Differential

local notation "tp" => CPolynomial.toPoly

variable {Ck : Type} [Field Ck]

set_option linter.unusedSectionVars false

/-- `ℚ → Ck⸨t⸩`. -/
noncomputable def ι₀ (Ck : Type) [Field Ck] [CharZero Ck] : ℚ →+* LaurentSeries Ck :=
  (HahnSeries.C : Ck →+* LaurentSeries Ck).comp (algebraMap ℚ Ck)

section EvalPos

variable [CharZero Ck]

lemma le_orderTop_sum {ι : Type*} (t : Finset ι) (f : ι → LaurentSeries Ck) (B : WithTop ℤ)
    (h : ∀ i ∈ t, B ≤ (f i).orderTop) : B ≤ (∑ i ∈ t, f i).orderTop := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (le_min (h a (Finset.mem_insert_self a t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))
      HahnSeries.min_orderTop_le_orderTop_add

lemma orderTop_ι₀_nonneg (c : ℚ) : (0 : WithTop ℤ) ≤ (ι₀ Ck c).orderTop := by
  by_cases hc : c = 0
  · rw [hc, map_zero, HahnSeries.orderTop_zero]; exact le_top
  · rw [ι₀, RingHom.comp_apply, HahnSeries.C_apply, HahnSeries.orderTop_single ((_root_.map_ne_zero _).2 hc)]; rfl

lemma le_orderTop_pow {σ : LaurentSeries Ck} {E : ℤ} (hσ : (E : WithTop ℤ) ≤ σ.orderTop) (i : ℕ) :
    ((i * E : ℤ) : WithTop ℤ) ≤ (σ ^ i).orderTop := by
  induction i with
  | zero => rw [pow_zero, HahnSeries.orderTop_one]; simp
  | succ i ih =>
    rw [pow_succ, HahnSeries.orderTop_mul]
    calc (((i + 1 : ℕ) * E : ℤ) : WithTop ℤ) = ((i * E : ℤ) : WithTop ℤ) + (E : WithTop ℤ) := by
          rw [← WithTop.coe_add]; congr 1; push_cast; ring
      _ ≤ _ := add_le_add ih hσ

/-- A polynomial at a series of order `≥ E ≥ 0` whose coefficients below `K` vanish has order `≥ K·E`. -/
lemma eval_pos_orderTop {σ : LaurentSeries Ck} {E : ℤ} (hE : 0 ≤ E) (hσ : (E : WithTop ℤ) ≤ σ.orderTop)
    (P : ℚ[X]) (K : ℕ) (hP : ∀ i < K, P.coeff i = 0) :
    ((K * E : ℤ) : WithTop ℤ) ≤ (P.eval₂ (ι₀ Ck) σ).orderTop := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine le_orderTop_sum _ _ _ fun i _ => ?_
  by_cases hi : i < K
  · rw [hP i hi, map_zero, zero_mul, HahnSeries.orderTop_zero]; exact le_top
  · rw [HahnSeries.orderTop_mul]
    calc ((K * E : ℤ) : WithTop ℤ) ≤ ((i * E : ℤ) : WithTop ℤ) := by
          exact_mod_cast (Int.mul_le_mul_of_nonneg_right (by exact_mod_cast (show K ≤ i by omega)) hE)
      _ = 0 + ((i * E : ℤ) : WithTop ℤ) := (zero_add _).symm
      _ ≤ _ := add_le_add (orderTop_ι₀_nonneg _) (le_orderTop_pow hσ i)

/-- The constant term of `P(σ)` for `ord σ ≥ 1`. -/
lemma eval_pos_coeff_zero {σ : LaurentSeries Ck} (hσ : ((1 : ℤ) : WithTop ℤ) ≤ σ.orderTop) (P : ℚ[X]) :
    (P.eval₂ (ι₀ Ck) σ).coeff 0 = algebraMap ℚ Ck (P.coeff 0) := by
  have hP : P = Polynomial.X * P.divX + Polynomial.C (P.coeff 0) := (Polynomial.X_mul_divX_add P).symm
  have hσ0 : ((0 : ℤ) : WithTop ℤ) ≤ σ.orderTop := le_trans (by exact_mod_cast (show (0 : ℤ) ≤ 1 by norm_num)) hσ
  have h1 := eval_pos_orderTop (le_refl 0) hσ0 P.divX 0 (fun i hi => absurd hi (Nat.not_lt_zero _))
  have h2 : ((1 : ℤ) : WithTop ℤ) ≤ (σ * P.divX.eval₂ (ι₀ Ck) σ).orderTop := by
    rw [HahnSeries.orderTop_mul]
    calc ((1 : ℤ) : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ) + ((0 * 0 : ℤ) : WithTop ℤ) := by simp
      _ ≤ _ := add_le_add hσ (by simpa using h1)
  conv_lhs => rw [hP]
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C, HahnSeries.coeff_add,
    HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast (show (0 : ℤ) < 1 by norm_num)) h2),
    zero_add, ι₀, RingHom.comp_apply, HahnSeries.C_apply, HahnSeries.coeff_single_same]

/-- `(Xᵏ)(0) = X(0)ᵏ` for `X` of order `0`. -/
lemma coeff_zero_pow_of_orderTop {X : LaurentSeries Ck} (hX : X.orderTop = 0) (k : ℕ) :
    (X ^ k).coeff 0 = X.coeff 0 ^ k := by
  have hX0 : X ≠ 0 := by intro h; rw [h, HahnSeries.orderTop_zero] at hX; exact WithTop.top_ne_coe hX
  have hXo : X.order = 0 := by
    have := HahnSeries.order_eq_orderTop_of_ne_zero hX0; rw [hX] at this; exact_mod_cast this
  induction k with
  | zero => simp
  | succ k ih =>
    have hXk : (X ^ k).orderTop = ((0 : ℤ) : WithTop ℤ) := by
      have := Risch.GC.orderTop_zpow (show X.orderTop = ((0 : ℤ) : WithTop ℤ) from hX) k
      rwa [zero_mul, zpow_natCast] at this
    have hXk0 : X ^ k ≠ 0 := pow_ne_zero _ hX0
    have hXko : (X ^ k).order = 0 := by
      have := HahnSeries.order_eq_orderTop_of_ne_zero hXk0; rw [hXk] at this; exact_mod_cast this
    have h := HahnSeries.coeff_mul_order_add_order (X ^ k) X
    rw [hXko, hXo, add_zero] at h
    rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hXko, hXo, ih] at h
    rw [pow_succ, h, pow_succ]

end EvalPos

section Place

variable [IsAlgClosed Ck] [CharZero Ck] {L : Type} [Field L] [Differential L] [Algebra Ck L] [CharZero L]
  {inp : AlgInput}

/-- `φ(vx q) = q(φ x)`. -/
lemma φ_vx (R : AlgReal inp Ck L) (p : DPlace Ck L) (q : PQ) :
    p.φ (R.vx q) = (tp q).eval₂ (ι₀ Ck) (p.φ R.x) := by
  rw [AlgReal.vx, Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext_rat _ _

/-- `yⁿ = T(x)` on `yⁿ = T`. -/
lemma y_pow3 {T : PQ} (hT : superF inp.C = some T) (R : AlgReal inp Ck L) : R.y ^ inp.C.n = R.vx T := by
  have h := R.curve
  rw [eval_curve hT] at h
  exact sub_eq_zero.1 h

/-- **The series at a place over `∞`** (cyclic-specific): with `s = φ(x)` of order `−E < 0`,
`V = φ(y)ᵉ·s^{−d/g}` has `Vᵍ = T̃(s⁻¹)` (`T̃` the reverse of `T`), order `0`, `e ∣ E`, and
`V(0)ᵍ = lc T`. -/
lemma infV_facts (hS : kumSqf inp.C = true) {T : PQ} (hT : superF inp.C = some T) (R : AlgReal inp Ck L)
    (p : DPlace Ck L) {E : ℤ} (hE : 0 < E) (hx : (p.φ R.x).orderTop = ((-E : ℤ) : WithTop ℤ)) :
    let g := Nat.gcd inp.C.n T.natDegree
    let e := inp.C.n / g
    let V := p.φ R.y ^ e * p.φ R.x ^ (-((T.natDegree / g : ℕ) : ℤ))
    V ^ g = (Polynomial.reverse (tp T)).eval₂ (ι₀ Ck) (p.φ R.x)⁻¹ ∧ V.orderTop = 0 ∧ (e : ℤ) ∣ E ∧
      V.coeff 0 ^ g = algebraMap ℚ Ck T.leadingCoeff := by
  intro g e V
  obtain ⟨hn2, -, hd2⟩ := Risch.AlgC.M2.kumSqf_shape hS hT
  set n := inp.C.n with hn
  set d := T.natDegree with hd
  set d' := d / g with hd'
  set s := p.φ R.x with hs
  set Y := p.φ R.y with hY
  have hs0 : s ≠ 0 := by intro h; rw [h, HahnSeries.orderTop_zero] at hx; exact WithTop.top_ne_coe hx
  have hg1 : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have heg : e * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n d)
  have hdg : d' * g = d := Nat.div_mul_cancel (Nat.gcd_dvd_right n d)
  have hTd : (tp T).natDegree = d := by rw [hd, CPolynomial.natDegree_toPoly]
  -- `Yⁿ = T(s)`
  have hYn : Y ^ n = (tp T).eval₂ (ι₀ Ck) s := by
    rw [hY, ← map_pow, hn, y_pow3 hT R, φ_vx]
  -- `T(s)·s^{−d} = T̃(s⁻¹)`
  letI : Invertible s := invertibleOfNonzero hs0
  have hrev : (tp T).eval₂ (ι₀ Ck) s * s ^ (-(d : ℤ)) = (Polynomial.reverse (tp T)).eval₂ (ι₀ Ck) s⁻¹ := by
    have h := Polynomial.eval₂_reverse_mul_pow (ι₀ Ck) s (tp T)
    rw [invOf_eq_inv, hTd] at h
    rw [← h, mul_assoc, ← zpow_natCast, ← zpow_add₀ hs0, add_neg_cancel, zpow_zero, mul_one]
  have hVg : V ^ g = (Polynomial.reverse (tp T)).eval₂ (ι₀ Ck) s⁻¹ := by
    rw [← hrev, ← hYn, mul_pow, ← pow_mul, heg]
    congr 1
    rw [← zpow_natCast, ← zpow_mul]
    congr 1
    rw [neg_mul]
    congr 1
    exact_mod_cast hdg
  -- the order of `T̃(s⁻¹)`: `0`
  have hσ : ((1 : ℤ) : WithTop ℤ) ≤ (s⁻¹).orderTop := by
    have h1 := Risch.GC.orderTop_zpow hx (-1)
    rw [zpow_neg_one] at h1
    rw [h1]; exact_mod_cast (show (1 : ℤ) ≤ -E * -1 by omega)
  have hlc : algebraMap ℚ Ck T.leadingCoeff ≠ 0 := by
    rw [ne_eq, map_eq_zero, CPolynomial.leadingCoeff_toPoly, Polynomial.leadingCoeff_eq_zero]
    intro h0; rw [h0, Polynomial.natDegree_zero] at hTd; omega
  have hR0 : ((Polynomial.reverse (tp T)).eval₂ (ι₀ Ck) s⁻¹).coeff 0 = algebraMap ℚ Ck T.leadingCoeff := by
    rw [eval_pos_coeff_zero hσ, Polynomial.coeff_zero_reverse, ← CPolynomial.leadingCoeff_toPoly]
  have hRo : ((Polynomial.reverse (tp T)).eval₂ (ι₀ Ck) s⁻¹).orderTop = 0 := by
    apply le_antisymm
    · exact HahnSeries.orderTop_le_of_coeff_ne_zero (by rw [hR0]; exact hlc)
    · have := eval_pos_orderTop (le_refl 0) (le_trans (by exact_mod_cast (show (0 : ℤ) ≤ 1 by norm_num)) hσ)
        (Polynomial.reverse (tp T)) 0 (fun i hi => absurd hi (Nat.not_lt_zero _))
      simpa using this
  -- `ord V = 0`
  have hV0 : V ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at hVg
    rw [← hVg, HahnSeries.orderTop_zero] at hRo; exact WithTop.top_ne_coe hRo
  set oV := V.order with hoV
  have hVo : V.orderTop = (oV : WithTop ℤ) := (HahnSeries.order_eq_orderTop_of_ne_zero hV0).symm
  have hoV0 : oV = 0 := by
    have h1 := Risch.GC.orderTop_zpow hVo g
    rw [zpow_natCast, hVg, hRo] at h1
    have h2 : oV * g = 0 := by exact_mod_cast h1.symm
    rcases mul_eq_zero.1 h2 with h | h
    · exact h
    · exact absurd h (by exact_mod_cast hg1.ne')
  have hVot : V.orderTop = 0 := by rw [hVo, hoV0]; rfl
  refine ⟨hVg, hVot, ?_, ?_⟩
  · -- `e·ord Y = −d'·E`, `gcd(e, d') = 1`
    have hY0 : Y ≠ 0 := by
      intro h0; rw [h0, zero_pow (by omega)] at hYn
      have : ((tp T).eval₂ (ι₀ Ck) s) * s ^ (-(d : ℤ)) = 0 := by rw [← hYn, zero_mul]
      rw [hrev] at this
      rw [this, HahnSeries.orderTop_zero] at hRo; exact WithTop.top_ne_coe hRo
    have hYo : Y.orderTop = (Y.order : WithTop ℤ) := (HahnSeries.order_eq_orderTop_of_ne_zero hY0).symm
    have h1 : V.orderTop = ((Y.order * e + -E * -(d' : ℤ) : ℤ) : WithTop ℤ) := by
      show (Y ^ e * s ^ (-(d' : ℤ))).orderTop = _
      rw [HahnSeries.orderTop_mul, ← zpow_natCast, Risch.GC.orderTop_zpow hYo, Risch.GC.orderTop_zpow hx,
        ← WithTop.coe_add]
    rw [hVot] at h1
    have h2 : (e : ℤ) * Y.order = -((d' : ℤ) * E) := by
      have : (0 : ℤ) = Y.order * e + -E * -(d' : ℤ) := by exact_mod_cast h1
      linarith
    have hcop : IsCoprime (e : ℤ) (d' : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      exact_mod_cast Nat.coprime_div_gcd_div_gcd hg1
    have : (e : ℤ) ∣ (d' : ℤ) * E := ⟨-Y.order, by linarith⟩
    exact hcop.dvd_of_dvd_mul_left this
  · rw [← coeff_zero_pow_of_orderTop hVot, hVg, hR0]

end Place

end Risch.AlgC.M3
