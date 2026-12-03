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

end Place

end Risch.AlgC.M3
