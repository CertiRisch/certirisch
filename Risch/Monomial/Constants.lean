import Risch.Monomial.Lift

/-!
# No new constants: H2a and H2b (ADR 0004, T6)

* `modelNoNewConstants_of_primitive`: if `a ∈ K` is not a derivative, the
  model `K(t)`, `t′ = a`, has no new constants.
* `modelNoNewConstants_of_hyperexp`: if `β ∈ K` is not the logarithmic
  derivative of a `K`-radical, the model `K(t)`, `t′ = β·t`, has none.

Both are proved on the reduced fraction `n/d`: `Δ(n/d) = 0` gives
`d ∣ D d`, which pins down `d`, then `n`. Transferred to any `E` by
`noNewConstants_iff_model`, they give the signed-off H2a and H2b
(Bronstein SI-I Thms 5.1.1–5.1.2, p.130, forward directions, with
transcendence assumed rather than concluded).
-/

namespace Risch

open Polynomial
open scoped Differential

variable {K : Type*} [Field K] [Differential K]

local notation "ι" => algebraMap K[X] (RatFunc K)

omit [Differential K] in
/-- `Δ(n/d) = 0` for the reduced fraction gives `d·D n = n·D d`. -/
lemma implicitDeriv_num_denom_of_deriv_eq_zero [Differential K] {η : K[X]} {y : RatFunc K}
    (hy : monomialDerivation (ι η) y = 0) :
    y.denom * Differential.implicitDeriv η y.num = y.num * Differential.implicitDeriv η y.denom := by
  have hd : ι y.denom ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero y)
  rw [← RatFunc.num_div_denom y, Derivation.leibniz_div,
    monomialDerivation_algebraMap_eq_implicitDeriv,
    monomialDerivation_algebraMap_eq_implicitDeriv] at hy
  simp only [smul_eq_mul, mul_eq_zero, inv_eq_zero, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, hd, false_or] at hy
  apply IsFractionRing.injective K[X] (RatFunc K)
  rw [map_mul, map_mul]
  exact sub_eq_zero.mp hy

/-- `(x/w)′ = x′/w` for a constant `w`. -/
lemma deriv_div_const {x w : K} (hw : w′ = 0) : (x / w)′ = x′ / w := by
  rw [Derivation.leibniz_div, hw, smul_zero, sub_zero, smul_eq_mul, smul_eq_mul]
  by_cases h : w = 0
  · simp [h]
  · field_simp

section Primitive

variable (a : K)

/-- Primitive case: a nonconstant `q` with `D q = 0` makes `a` a derivative. -/
lemma exists_deriv_eq_of_implicitDeriv_eq_zero [CharZero K] {q : K[X]}
    (hq : Differential.implicitDeriv (C a) q = 0) (hdeg : 0 < q.natDegree) :
    ∃ v : K, v′ = a := by
  set k := q.natDegree
  set c := q.leadingCoeff
  have hc : c ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp [k] at hdeg)
  have hk : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr hdeg.ne'
  have h1 : c′ = 0 := by
    have := congrArg (fun r => r.coeff k) hq
    simp only [coeff_implicitDeriv_C, coeff_zero] at this
    rwa [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self k), zero_mul, mul_zero, add_zero] at this
  have h2 : (q.coeff (k - 1))′ + a * (c * k) = 0 := by
    have := congrArg (fun r => r.coeff (k - 1)) hq
    simp only [coeff_implicitDeriv_C, coeff_zero] at this
    rwa [Nat.sub_add_cancel hdeg,
      show ((k - 1 : ℕ) : K) + 1 = k by rw [Nat.cast_sub hdeg]; ring] at this
  refine ⟨-(q.coeff (k - 1)) / (k * c), ?_⟩
  have hkc : (k * c : K)′ = 0 := by
    rw [Derivation.leibniz, h1, Derivation.map_natCast]
    simp
  rw [deriv_div_const hkc, Derivation.map_neg]
  field_simp
  linear_combination -h2

/-- **The primitive model has no new constants** when `a` is not a
derivative (Bronstein SI-I Thm 5.1.1, p.130). -/
theorem modelNoNewConstants_of_primitive [CharZero K] (h : ∀ v : K, v′ ≠ a) :
    ModelNoNewConstants (C a) := by
  intro y hy
  have hkey := implicitDeriv_num_denom_of_deriv_eq_zero hy
  have hmonic := RatFunc.monic_denom y
  -- `d ∣ D d`, and `deg D d < deg d`, so `D d = 0`
  have hdd : y.denom ∣ Differential.implicitDeriv (C a) y.denom :=
    (RatFunc.isCoprime_num_denom y).symm.dvd_of_dvd_mul_left ⟨_, hkey.symm⟩
  have hD0 : Differential.implicitDeriv (C a) y.denom = 0 := by
    rcases Nat.eq_zero_or_pos y.denom.natDegree with h0 | hpos
    · rw [(Polynomial.Monic.natDegree_eq_zero hmonic).mp h0, Derivation.map_one_eq_zero]
    · exact eq_zero_of_dvd_of_degree_lt hdd
        ((degree_implicitDeriv_C_lt a hmonic).trans_le (degree_eq_natDegree hmonic.ne_zero).ge)
  have hd1 : y.denom = 1 := by
    rcases Nat.eq_zero_or_pos y.denom.natDegree with h0 | hpos
    · exact (Polynomial.Monic.natDegree_eq_zero hmonic).mp h0
    · obtain ⟨v, hv⟩ := exists_deriv_eq_of_implicitDeriv_eq_zero a hD0 hpos
      exact absurd hv (h v)
  have hn0 : Differential.implicitDeriv (C a) y.num = 0 := by
    rw [hd1, one_mul, Derivation.map_one_eq_zero, mul_zero] at hkey
    exact hkey
  have hn : y.num.natDegree = 0 := by
    by_contra hne
    obtain ⟨v, hv⟩ := exists_deriv_eq_of_implicitDeriv_eq_zero a hn0 (Nat.pos_of_ne_zero hne)
    exact h v hv
  refine ⟨y.num.coeff 0, ?_⟩
  conv_rhs => rw [← RatFunc.num_div_denom y, hd1, eq_C_of_natDegree_eq_zero hn]
  rw [map_one, div_one, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

end Primitive

section Hyperexp

variable (β : K)

/-- Hyperexponential case: if `D q = m·β·q`, every coefficient `qᵢ` with
`i ≠ m` vanishes, unless `β` is a logarithmic derivative of a radical. -/
lemma coeff_eq_zero_of_implicitDeriv_eq (hβ : ¬ IsLogDerivRadical β) {q : K[X]} {m : ℕ}
    (hq : Differential.implicitDeriv (C β * X) q = C (β * m) * q) {i : ℕ} (hi : i ≠ m) :
    q.coeff i = 0 := by
  by_contra hne
  have h := congrArg (fun r => r.coeff i) hq
  simp only [coeff_implicitDeriv_C_mul_X, coeff_C_mul] at h
  apply hβ
  refine ⟨(m : ℤ) - i, q.coeff i, sub_ne_zero.mpr (by exact_mod_cast hi.symm), hne, ?_⟩
  rw [Differential.logDeriv]
  field_simp
  push_cast
  linear_combination -h

/-- **The hyperexponential model has no new constants** when `β` is not the
logarithmic derivative of a `K`-radical (Bronstein SI-I Thm 5.1.2, p.130). -/
theorem modelNoNewConstants_of_hyperexp (hβ : ¬ IsLogDerivRadical β) :
    ModelNoNewConstants (C β * X) := by
  intro y hy
  by_cases hy0 : y = 0
  · exact ⟨0, by rw [hy0, map_zero]⟩
  have hkey := implicitDeriv_num_denom_of_deriv_eq_zero hy
  have hmonic := RatFunc.monic_denom y
  set m := y.denom.natDegree
  have hdd : y.denom ∣ Differential.implicitDeriv (C β * X) y.denom :=
    (RatFunc.isCoprime_num_denom y).symm.dvd_of_dvd_mul_left ⟨_, hkey.symm⟩
  have hDd : Differential.implicitDeriv (C β * X) y.denom = C (β * m) * y.denom :=
    sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt (dvd_sub hdd (dvd_mul_left _ _))
      ((degree_implicitDeriv_C_mul_X_sub_lt β hmonic).trans_le
        (degree_eq_natDegree hmonic.ne_zero).ge))
  -- `d = Xᵐ`
  have hdX : y.denom = X ^ m := by
    ext i
    rw [coeff_X_pow]
    split_ifs with hi
    · rw [hi]
      exact hmonic.leadingCoeff
    · exact coeff_eq_zero_of_implicitDeriv_eq β hβ hDd hi
  -- `D n = m·β·n`, so `n = c·Xᵐ`
  have hDn : Differential.implicitDeriv (C β * X) y.num = C (β * m) * y.num := by
    have hX : (X ^ m : K[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
    apply mul_left_cancel₀ hX
    rw [← hdX, hkey, hDd]
    ring
  have hnX : y.num = C (y.num.coeff m) * X ^ m := by
    ext i
    rw [coeff_C_mul_X_pow]
    split_ifs with hi
    · rw [hi]
    · exact coeff_eq_zero_of_implicitDeriv_eq β hβ hDn hi
  -- coprimality forces `m = 0`
  have hm : m = 0 := by
    by_contra hm
    have hXn : X ∣ y.num := by
      rw [hnX]
      exact dvd_mul_of_dvd_right (dvd_pow_self X hm) _
    have hXd : X ∣ y.denom := by
      rw [hdX]
      exact dvd_pow_self X hm
    exact not_isUnit_X ((RatFunc.isCoprime_num_denom y).isUnit_of_dvd' hXn hXd)
  refine ⟨y.num.coeff m, ?_⟩
  conv_rhs => rw [← RatFunc.num_div_denom y, hdX, hnX, hm]
  rw [pow_zero, mul_one, map_one, div_one, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C, hm]

end Hyperexp

section H2

variable {E : Type*} [Field E] [Differential E] [Algebra K E] [DifferentialAlgebra K E]

/-- **H2a.** Weakened forward direction of Bronstein Thm 5.1.1 (p.130): there,
transcendence is a conclusion; here it is a hypothesis. Primitive version. -/
theorem noNewConstants_of_primitive [CharZero K] (t : E) (a : K)
    (ht : t′ = algebraMap K E a) (htr : Transcendental K t)
    (h : ∀ v : K, v′ ≠ a) : NoNewConstants K t :=
  (noNewConstants_iff_model t htr (η := C a) (by rw [ht, aeval_C])).mpr
    (modelNoNewConstants_of_primitive a h)

/-- **H2a, logarithm case**: a corollary (`a = logDeriv b`). -/
theorem noNewConstants_of_logarithm [CharZero K] (t : E) (b : K)
    (ht : t′ = algebraMap K E (Differential.logDeriv b)) (htr : Transcendental K t)
    (h : ∀ v : K, v′ ≠ Differential.logDeriv b) : NoNewConstants K t :=
  noNewConstants_of_primitive t _ ht htr h

/-- **H2b.** Weakened forward direction of Bronstein Thm 5.1.2 (p.130):
transcendence assumed, and only the exponential case `t′/t = b′` of a
hyperexponential. -/
theorem noNewConstants_of_exponential [CharZero K] (t : E) (b : K)
    (ht : t′ = algebraMap K E b′ * t) (htr : Transcendental K t)
    (h : ¬ IsLogDerivRadical b′) : NoNewConstants K t :=
  (noNewConstants_iff_model t htr (η := C b′ * X) (by rw [ht, map_mul, aeval_C, aeval_X])).mpr
    (modelNoNewConstants_of_hyperexp b′ h)

end H2

end Risch
