import Mathlib.RingTheory.HahnSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.HahnSeries.HEval
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Derivation.DifferentialRing
import Risch.Hyp.Laurent

/-!
# A concrete realization of `yⁿ = T(x)` (ADR 0058 A/a1, helper for M2-S3c)

The point at infinity: `k = AlgebraicClosure ℚ`, `L = k⸨s⸩` with `D = -(1/n)·s^{n+1}·d/ds`,
`x = s^{-n}`, `y = ρ·s^{-d}·w` where `T(x) = c·s^{-nd}·(1 + e)` (`c` the leading coefficient,
`0 < ord e`), `ρⁿ = c`, and `w = (1 + e)^{1/n}` is Mathlib's binomial series
`PowerSeries.binomialSeries k (1/n)` evaluated at `e` by `PowerSeries.heval`.
-/

noncomputable section

namespace Risch.Realiz

open HahnSeries Polynomial

variable {k : Type} [Field k] [CharZero k]

/-- The coefficient `-(1/n)·s^{n+1}`. -/
def rz_a (k : Type) [Field k] (n : ℕ) : LaurentSeries k := single ((n : ℤ) + 1) (-(n : k)⁻¹)

/-- `f ↦ -(1/n)·s^{n+1}·f'` as a `ℤ`-linear map. -/
def rz_D0 (k : Type) [Field k] (n : ℕ) : LaurentSeries k →ₗ[ℤ] LaurentSeries k where
  toFun f := rz_a k n * LaurentSeries.derivative k f
  map_add' f g := by rw [map_add, mul_add]
  map_smul' m f := by
    rw [map_zsmul, RingHom.id_apply, mul_smul_comm]

/-- The derivation `D = -(1/n)·s^{n+1}·d/ds` (over the canonical `ℤ`-algebra structure, the one
`Differential` uses; `LaurentSeries` also has `powerSeriesAlgebra ℤ`). -/
def rz_D (k : Type) [Field k] (n : ℕ) :
    @Derivation ℤ (LaurentSeries k) (LaurentSeries k) _ _ _ (Ring.toIntAlgebra _) _ _ :=
  @Derivation.mk' ℤ _ (LaurentSeries k) _ (Ring.toIntAlgebra _) (LaurentSeries k) _ _ _ (rz_D0 k n)
    (fun f g => by
    change rz_a k n * LaurentSeries.derivative k (f * g) =
      f * (rz_a k n * LaurentSeries.derivative k g) + g * (rz_a k n * LaurentSeries.derivative k f)
    rw [Risch.Hyp.Laurent.derivative_mul]
    ring)

omit [CharZero k] in
lemma rz_D_apply (n : ℕ) (f : LaurentSeries k) :
    rz_D k n f = rz_a k n * LaurentSeries.derivative k f := rfl

omit [CharZero k] in
lemma rz_derivative_single (m : ℤ) :
    LaurentSeries.derivative k (single m (1 : k)) = single (m - 1) ((m : ℤ) : k) := by
  have h := Risch.Hyp.Laurent.derivative_single_mul (C := k) m 1
  rw [mul_one, mul_one] at h
  rw [h]
  have h1 : LaurentSeries.derivative k (1 : LaurentSeries k) = 0 := Risch.Hyp.Laurent.ld_one
  rw [h1, mul_zero, add_zero]

/-- The variable `x = s^{-n}`. -/
def rz_x (k : Type) [Field k] (n : ℕ) : LaurentSeries k := single (-(n : ℤ)) 1

lemma rz_D_x {n : ℕ} (hn : n ≠ 0) : rz_D k n (rz_x k n) = 1 := by
  rw [rz_D_apply, rz_x, rz_derivative_single, rz_a, single_mul_single]
  have hn' : (n : k) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have e1 : (n : ℤ) + 1 + (-(n : ℤ) - 1) = 0 := by ring
  have e2 : -(n : k)⁻¹ * (((-(n : ℤ)) : ℤ) : k) = 1 := by
    push_cast; field_simp
  rw [e1, e2, single_zero_one]

lemma rz_a_ne_zero {n : ℕ} (hn : n ≠ 0) : rz_a k n ≠ 0 := by
  rw [rz_a]
  exact single_ne_zero (neg_ne_zero.mpr (inv_ne_zero (Nat.cast_ne_zero.mpr hn)))

lemma rz_const {n : ℕ} (hn : n ≠ 0) (f : LaurentSeries k) (hf : rz_D k n f = 0) :
    f = HahnSeries.C (f.coeff 0) := by
  rw [rz_D_apply] at hf
  have h0 : LaurentSeries.derivative k f = 0 :=
    (mul_eq_zero.mp hf).resolve_left (rz_a_ne_zero hn)
  ext m
  rw [HahnSeries.C_apply, coeff_single]
  split_ifs with hm
  · rw [hm]
  · have h := congrArg (fun g => HahnSeries.coeff g (m - 1)) h0
    simp only [Risch.Hyp.Laurent.coeff_derivative, sub_add_cancel, HahnSeries.coeff_zero] at h
    have hm' : ((m : ℤ) : k) ≠ 0 := Int.cast_ne_zero.mpr hm
    exact (mul_eq_zero.mp h).resolve_left hm'

omit [CharZero k] in
lemma rz_D_C (n : ℕ) (c : k) : rz_D k n (HahnSeries.C c) = 0 := by
  rw [rz_D_apply]
  have : LaurentSeries.derivative k (HahnSeries.C c) = 0 := by
    ext m
    rw [Risch.Hyp.Laurent.coeff_derivative, HahnSeries.C_apply, coeff_single, HahnSeries.coeff_zero]
    split_ifs with hm
    · rw [hm]; simp
    · rw [mul_zero]
  rw [this, mul_zero]

/-! ## Orders -/

omit [CharZero k] in
lemma rz_order_eq (f : LaurentSeries k) (g : ℤ) (hne : f.coeff g ≠ 0)
    (hlt : ∀ m < g, f.coeff m = 0) : f.order = g := by
  have hf : f ≠ 0 := by rintro rfl; exact hne (by simp)
  refine le_antisymm (order_le_of_coeff_ne_zero hne) ?_
  by_contra h
  push Not at h
  exact (coeff_order_eq_zero.not.mpr hf) (hlt _ h)

omit [CharZero k] in
lemma rz_coeff_aeval (n : ℕ) (P : k[X]) (m : ℤ) :
    (aeval (rz_x k n) P).coeff m =
      ∑ i ∈ Finset.range (P.natDegree + 1), if m = -((n : ℤ) * i) then P.coeff i else 0 := by
  rw [aeval_eq_sum_range, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rz_x, single_pow, Algebra.smul_def, LaurentSeries.algebraMap_apply k, HahnSeries.C_apply,
    single_mul_single, zero_add, coeff_single, one_pow, mul_one]
  have : (i • (-(n : ℤ))) = -((n : ℤ) * i) := by rw [nsmul_eq_mul]; ring
  rw [this]
  split_ifs <;> simp

omit [CharZero k] in
lemma rz_aeval_order {n : ℕ} (hn : n ≠ 0) {P : k[X]} (hP : P ≠ 0) :
    (aeval (rz_x k n) P).order = -((n : ℤ) * P.natDegree) ∧ aeval (rz_x k n) P ≠ 0 := by
  have hc : (aeval (rz_x k n) P).coeff (-((n : ℤ) * P.natDegree)) ≠ 0 := by
    rw [rz_coeff_aeval, Finset.sum_eq_single P.natDegree]
    · rw [ite_eq_left rfl]; exact leadingCoeff_ne_zero.mpr hP
    · intro i _ hi
      rw [ite_eq_right]
      intro h
      have : (n : ℤ) * i = n * P.natDegree := by linarith
      have := (mul_right_injective₀ (Int.natCast_ne_zero.mpr hn)) this
      exact hi (by exact_mod_cast this)
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h
  refine ⟨rz_order_eq _ _ hc fun m hm => ?_, fun h => hc (by rw [h]; simp)⟩
  rw [rz_coeff_aeval]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [ite_eq_right]
  intro h
  have hi' : (i : ℤ) ≤ P.natDegree := by
    have := Finset.mem_range.mp hi; omega
  have : (n : ℤ) * i ≤ n * P.natDegree := mul_le_mul_of_nonneg_left hi' (by positivity)
  linarith

/-! ## The root -/

/-- `e = Σ_{i<d} (P_i/c)·s^{n(d-i)}`, so that `P(x) = c·s^{-nd}·(1 + e)`. -/
def rz_e (n : ℕ) (P : k[X]) : LaurentSeries k :=
  ∑ i ∈ Finset.range P.natDegree,
    single ((n : ℤ) * ((P.natDegree : ℤ) - i)) (P.coeff i / P.leadingCoeff)

omit [CharZero k] in
lemma rz_e_coeff_nonpos {n : ℕ} (hn : n ≠ 0) (P : k[X]) (g : ℤ) (hg : g ≤ 0) :
    (rz_e n P).coeff g = 0 := by
  rw [rz_e, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [coeff_single, ite_eq_right]
  intro h'
  have hi' : (i : ℤ) < P.natDegree := by have := Finset.mem_range.mp hi; omega
  have : 0 < (n : ℤ) * ((P.natDegree : ℤ) - i) :=
    mul_pos (by positivity) (by linarith)
  linarith

omit [CharZero k] in
lemma rz_e_orderTop {n : ℕ} (hn : n ≠ 0) (P : k[X]) : 0 < (rz_e n P).orderTop := by
  by_contra h
  push Not at h
  have he : rz_e n P ≠ 0 := by
    rintro h0; rw [h0, orderTop_zero] at h; exact absurd h (by simp)
  have hord := order_eq_orderTop_of_ne_zero he
  have hc := coeff_orderTop_ne hord.symm
  have hle : (rz_e n P).order ≤ 0 := by
    rw [← hord] at h; exact_mod_cast h
  exact hc (rz_e_coeff_nonpos hn P _ hle)

omit [CharZero k] in
lemma rz_aeval_eq (n : ℕ) {P : k[X]} (hP : P ≠ 0) :
    aeval (rz_x k n) P = single (-((n : ℤ) * P.natDegree)) P.leadingCoeff * (1 + rz_e n P) := by
  have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP
  ext m
  rw [rz_coeff_aeval, Finset.sum_range_succ, mul_add, mul_one, HahnSeries.coeff_add, rz_e,
    Finset.mul_sum, HahnSeries.coeff_sum, coeff_single, add_comm]
  refine congrArg₂ (· + ·) (by unfold Polynomial.leadingCoeff; congr 1) (Finset.sum_congr rfl fun i _ => ?_)
  rw [single_mul_single, coeff_single]
  have : -((n : ℤ) * P.natDegree) + n * ((P.natDegree : ℤ) - i) = -((n : ℤ) * i) := by ring
  rw [this, mul_div_cancel₀ _ hlc]
  congr 1

lemma rz_binom_pow (m : ℕ) (r : k) :
    PowerSeries.binomialSeries k r ^ m = PowerSeries.binomialSeries k ((m : k) * r) := by
  induction m with
  | zero => simp [PowerSeries.binomialSeries_zero]
  | succ m ih =>
    rw [pow_succ, ih, ← PowerSeries.binomialSeries_add]
    congr 1; push_cast; ring

/-- The `n`-th root of `1 + e`. -/
def rz_w (n : ℕ) (P : k[X]) : LaurentSeries k :=
  PowerSeries.heval (rz_e n P) (PowerSeries.binomialSeries k ((n : k)⁻¹))

lemma rz_w_pow {n : ℕ} (hn : n ≠ 0) (P : k[X]) : rz_w n P ^ n = 1 + rz_e n P := by
  rw [rz_w, ← map_pow, rz_binom_pow, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn),
    show (1 : k) = ((1 : ℕ) : k) by simp, PowerSeries.binomialSeries_nat, pow_one, map_add,
    map_one, PowerSeries.heval_X _ (rz_e_orderTop hn P)]

omit [CharZero k] in
lemma rz_one_add_e {n : ℕ} (hn : n ≠ 0) (P : k[X]) :
    (1 + rz_e n P) ≠ 0 ∧ (1 + rz_e n P).order = 0 := by
  have h := rz_e_orderTop hn P
  rw [← add_sub_cancel_left (1 : LaurentSeries k) (rz_e n P),
    orderTop_self_sub_one_pos_iff] at h
  have hne : (1 + rz_e n P) ≠ 0 := by
    intro h0; rw [h0, orderTop_zero] at h; exact absurd h.1 (by simp)
  refine ⟨hne, ?_⟩
  have := order_eq_orderTop_of_ne_zero hne
  rw [h.1] at this
  exact_mod_cast this

/-- `y = ρ·s^{-d}·w`. -/
def rz_y (n : ℕ) (P : k[X]) (ρ : k) : LaurentSeries k :=
  single (-(P.natDegree : ℤ)) ρ * rz_w n P

lemma rz_y_pow {n : ℕ} (hn : n ≠ 0) {P : k[X]} (hP : P ≠ 0) {ρ : k} (hρ : ρ ^ n = P.leadingCoeff) :
    rz_y n P ρ ^ n = aeval (rz_x k n) P := by
  have e : n • -(P.natDegree : ℤ) = -((n : ℤ) * P.natDegree) := by rw [nsmul_eq_mul]; ring
  rw [rz_y, mul_pow, single_pow, rz_w_pow hn, hρ, rz_aeval_eq n hP, e]

lemma rz_y_order {n : ℕ} (hn : n ≠ 0) {P : k[X]} {ρ : k} (hρ : ρ ≠ 0) :
    rz_y n P ρ ≠ 0 ∧ (rz_y n P ρ).order = -(P.natDegree : ℤ) := by
  obtain ⟨hne, hord⟩ := rz_one_add_e hn P
  have hw : rz_w n P ≠ 0 := by
    intro h0; apply hne; rw [← rz_w_pow hn, h0, zero_pow hn]
  have hwo : (rz_w n P).order = 0 := by
    have := order_pow (rz_w n P) n
    rw [rz_w_pow hn, hord, nsmul_eq_mul] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (Int.natCast_ne_zero.mpr hn)
  have hs : single (-(P.natDegree : ℤ)) ρ ≠ 0 := single_ne_zero hρ
  refine ⟨mul_ne_zero hs hw, ?_⟩
  rw [rz_y, order_mul hs hw, hwo, order_single hρ, add_zero]

/-! ## Kummer independence -/

lemma rz_kummer {n : ℕ} (hn : n ≠ 0) {P : k[X]} (hgcd : Nat.gcd n P.natDegree = 1) {ρ : k}
    (hρ : ρ ≠ 0) (c : Fin n → k[X])
    (hsum : (∑ j, aeval (rz_x k n) (c j) * rz_y n P ρ ^ (j : ℕ)) = 0) : c = 0 := by
  classical
  by_contra hc
  obtain ⟨hy, hyo⟩ := rz_y_order (P := P) hn hρ
  set y := rz_y n P ρ
  set d := P.natDegree
  let ord : Fin n → ℤ := fun j => -((n : ℤ) * (c j).natDegree) - d * (j : ℕ)
  have hterm : ∀ j, c j ≠ 0 →
      aeval (rz_x k n) (c j) * y ^ (j : ℕ) ≠ 0 ∧
        (aeval (rz_x k n) (c j) * y ^ (j : ℕ)).order = ord j := by
    intro j hj
    obtain ⟨ho, hne⟩ := rz_aeval_order hn hj
    have hyj : y ^ (j : ℕ) ≠ 0 := pow_ne_zero _ hy
    refine ⟨mul_ne_zero hne hyj, ?_⟩
    rw [order_mul hne hyj, order_pow, hyo, ho, nsmul_eq_mul]
    simp only [ord]; ring
  have hinj : ∀ i j, c i ≠ 0 → c j ≠ 0 → ord i = ord j → i = j := by
    intro i j _ _ h
    simp only [ord] at h
    have hdvd : (n : ℤ) ∣ (d : ℤ) * (((j : ℕ) : ℤ) - (i : ℕ)) :=
      ⟨((c i).natDegree : ℤ) - (c j).natDegree, by linarith⟩
    have hcop : IsCoprime (n : ℤ) (d : ℤ) := Nat.isCoprime_iff_coprime.mpr hgcd
    have h2 := hcop.dvd_of_dvd_mul_left hdvd
    have hlt : |((j : ℕ) : ℤ) - (i : ℕ)| < n := by
      rw [abs_lt]; constructor <;> omega
    have := Int.eq_zero_of_abs_lt_dvd h2 hlt
    exact Fin.ext (by omega)
  have hS : (Finset.univ.filter fun j => c j ≠ 0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact hc (funext fun j => by simpa using h (Finset.mem_univ j))
  obtain ⟨j0, hj0, hmin⟩ := Finset.exists_min_image _ ord hS
  have hj0' : c j0 ≠ 0 := (Finset.mem_filter.mp hj0).2
  have hcoef := congrArg (fun g => HahnSeries.coeff g (ord j0)) hsum
  simp only [HahnSeries.coeff_sum, HahnSeries.coeff_zero] at hcoef
  rw [Finset.sum_eq_single j0] at hcoef
  · obtain ⟨hne, ho⟩ := hterm j0 hj0'
    rw [← ho] at hcoef
    exact (coeff_order_eq_zero.not.mpr hne) hcoef
  · intro j _ hj
    by_cases hcj : c j = 0
    · rw [hcj, map_zero, zero_mul, HahnSeries.coeff_zero]
    · apply coeff_eq_zero_of_lt_order
      rw [(hterm j hcj).2]
      exact lt_of_le_of_ne (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcj⟩))
        (fun h => hj (hinj j0 j hj0' hcj h).symm)
  · intro h; exact absurd (Finset.mem_univ j0) h

/-! ## The realization -/

local notation "𝕂" => AlgebraicClosure ℚ

open scoped Differential in
theorem exists_realization (n : ℕ) (hn : 2 ≤ n) (T : Polynomial ℚ) (hd : 1 ≤ T.natDegree)
    (hgcd : Nat.gcd n T.natDegree = 1) :
    ∃ (k L : Type) (_ : Field k) (_ : Field L) (_ : CharZero L) (_ : Differential L)
      (_ : Algebra ℚ L) (_ : Algebra k L) (x y : L),
      x′ = 1 ∧ Transcendental ℚ x ∧ y ^ n = Polynomial.aeval x T ∧ y ≠ 0 ∧
      (∀ c : L, c′ = 0 → c ∈ Set.range (algebraMap k L)) ∧ (∀ c : k, (algebraMap k L c)′ = 0) ∧
      (∀ c : Fin n → Polynomial k, (∑ j, Polynomial.aeval x (c j) * y ^ (j : ℕ)) = 0 → c = 0) := by
  have hn0 : n ≠ 0 := by omega
  have hT : T ≠ 0 := by rintro rfl; simp at hd
  set P : 𝕂[X] := T.map (algebraMap ℚ 𝕂) with hPdef
  have hPdeg : P.natDegree = T.natDegree := natDegree_map _
  have hPlc : P.leadingCoeff = algebraMap ℚ 𝕂 T.leadingCoeff := leadingCoeff_map _
  have hP : P ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hPdeg; omega
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (P.leadingCoeff) (Nat.pos_of_ne_zero hn0)
  have hρ0 : ρ ≠ 0 := by
    rintro rfl; rw [zero_pow hn0] at hρ; exact leadingCoeff_ne_zero.mpr hP hρ.symm
  let algQ : Algebra ℚ (LaurentSeries 𝕂) :=
    ((algebraMap 𝕂 (LaurentSeries 𝕂)).comp (algebraMap ℚ 𝕂)).toAlgebra
  have : @IsScalarTower ℚ 𝕂 (LaurentSeries 𝕂) Algebra.toSMul Algebra.toSMul algQ.toSMul :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : CharZero (LaurentSeries 𝕂) :=
    charZero_of_injective_algebraMap (R := 𝕂) (A := LaurentSeries 𝕂) (by
      intro a b h
      rw [LaurentSeries.algebraMap_apply 𝕂, LaurentSeries.algebraMap_apply 𝕂] at h
      exact HahnSeries.C_injective h)
  let : Differential (LaurentSeries 𝕂) := ⟨rz_D 𝕂 n⟩
  refine ⟨𝕂, LaurentSeries 𝕂, inferInstance, inferInstance, inferInstance, inferInstance,
    algQ, inferInstance, rz_x 𝕂 n, rz_y n P ρ, rz_D_x hn0, ?_, ?_,
    (rz_y_order hn0 hρ0).1, ?_, ?_, ?_⟩
  · rintro ⟨p, hp, hp0⟩
    rw [← aeval_map_algebraMap 𝕂] at hp0
    have hpm : p.map (algebraMap ℚ 𝕂) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℚ 𝕂).injective).mpr hp
    exact (rz_aeval_order hn0 hpm).2 hp0
  · rw [← aeval_map_algebraMap 𝕂, ← hPdef]
    exact rz_y_pow hn0 hP hρ
  · intro c hc
    exact ⟨c.coeff 0, by rw [LaurentSeries.algebraMap_apply 𝕂]; exact (rz_const hn0 c hc).symm⟩
  · intro c
    change rz_D 𝕂 n _ = 0
    rw [LaurentSeries.algebraMap_apply 𝕂]
    exact rz_D_C n c
  · intro c hc
    exact rz_kummer hn0 (by rw [hPdeg]; exact hgcd) hρ0 c hc

end Risch.Realiz
