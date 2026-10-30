import Risch.Monomial.Valuation

/-!
# Normal polynomials and Rosenlicht's §4 Lemma on the model (ADR 0004, T5)

On the model `K(t)` with `Δ = monomialDerivation η(t)` and its polynomial part
`D = implicitDeriv η`, in the two cases used by Liouville's theorem:

* **primitive**, `η = a` (`t′ = a ∈ K`);
* **hyperexponential**, `η = b·X` (`t′ = b·t`).

`hnc` below says the model has no new constants: every `y` with `Δ y = 0`
lies in `K`.

* `not_dvd_implicitDeriv_of_primitive`, `…_of_hyperexp`: under `hnc`, every
  irreducible `p` (every `p ≠ t` in the hyperexponential case) is normal,
  `p ∤ D p` (Bronstein SI-I Thms 5.1.1–5.1.2, p.130: `S = k`, resp.
  `S^irr = {t}`; Rosenlicht 1972 §4 Lemma, pp.966–967).
* `eq_C_mul_X_add_C_of_implicitDeriv_eq_C`: primitive case, if `D q ∈ K`
  then `q = c·t + d` with `c′ = 0` (Rosenlicht §4; Bronstein Lemma 5.1.2,
  p.131).
* `mem_range_of_deriv_mem_range_of_hyperexp`: hyperexponential case, if
  `x = q/tᵏ` and `Δ x ∈ K` then `x ∈ K` (Rosenlicht p.970).
-/

namespace Risch

open Polynomial
open scoped Differential

variable {K : Type*} [Field K] [Differential K]

local notation "Δ" η => monomialDerivation (algebraMap K[X] (RatFunc K) η)
local notation "ι" => algebraMap K[X] (RatFunc K)

lemma coeff_implicitDeriv (η q : K[X]) (m : ℕ) :
    (Differential.implicitDeriv η q).coeff m = (q.coeff m)′ + (η * derivative q).coeff m := by
  simp [Differential.implicitDeriv, smul_eq_mul]

lemma coeff_implicitDeriv_C (a : K) (q : K[X]) (m : ℕ) :
    (Differential.implicitDeriv (C a) q).coeff m =
      (q.coeff m)′ + a * (q.coeff (m + 1) * (m + 1)) := by
  rw [coeff_implicitDeriv, coeff_C_mul, coeff_derivative]

lemma coeff_implicitDeriv_C_mul_X (b : K) (q : K[X]) (m : ℕ) :
    (Differential.implicitDeriv (C b * X) q).coeff m = (q.coeff m)′ + b * m * q.coeff m := by
  rw [coeff_implicitDeriv, mul_assoc, coeff_C_mul]
  rcases m with _ | m
  · simp
  · rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

/-- The model's constants lie in `K`. -/
def ModelNoNewConstants (η : K[X]) : Prop :=
  ∀ y : RatFunc K, (Δ η) y = 0 → y ∈ (algebraMap K (RatFunc K)).range

omit [Differential K] in
lemma eq_C_of_algebraMap_mem_range {q : K[X]}
    (h : ι q ∈ (algebraMap K (RatFunc K)).range) : ∃ c, q = C c := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, IsFractionRing.injective K[X] (RatFunc K) ?_⟩
  rw [← hc, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

/-- Normalize: an irreducible `p` with `p ∣ D p` gives a monic one. -/
lemma exists_monic_of_dvd_implicitDeriv {η p : K[X]} (hp : Irreducible p)
    (hd : p ∣ Differential.implicitDeriv η p) :
    ∃ q : K[X], q.Monic ∧ Associated p q ∧ q ∣ Differential.implicitDeriv η q := by
  set l := p.leadingCoeff
  have hl : l ≠ 0 := leadingCoeff_ne_zero.mpr hp.ne_zero
  refine ⟨p * C l⁻¹, monic_mul_leadingCoeff_inv hp.ne_zero,
    associated_mul_unit_right _ _ (isUnit_C.mpr (IsUnit.mk0 _ (inv_ne_zero hl))), ?_⟩
  have hpq : p ∣ p * C l⁻¹ := dvd_mul_right _ _
  have hqp : p * C l⁻¹ ∣ p := ⟨C l, by rw [mul_assoc, ← C_mul, inv_mul_cancel₀ hl, C_1, mul_one]⟩
  refine hqp.trans ?_
  rw [Derivation.leibniz, Differential.implicitDeriv_C, smul_eq_mul, smul_eq_mul]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hd _)

section Primitive

variable (a : K)

/-- Primitive case: `deg D q < deg q` for monic `q`. -/
lemma degree_implicitDeriv_C_lt {q : K[X]} (hq : q.Monic) :
    (Differential.implicitDeriv (C a) q).degree < q.natDegree := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_implicitDeriv_C, coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < m + 1),
    zero_mul, mul_zero, add_zero]
  rcases hm.lt_or_eq with hlt | heq
  · rw [coeff_eq_zero_of_natDegree_lt hlt, Derivation.map_zero]
  · rw [← heq, ← leadingCoeff, hq.leadingCoeff, Derivation.map_one_eq_zero]

/-- **Primitive case: every irreducible is normal** (Bronstein SI-I
Thm 5.1.1, p.130, `S = k`). -/
theorem not_dvd_implicitDeriv_of_primitive (hnc : ModelNoNewConstants (C a)) {p : K[X]}
    (hp : Irreducible p) : ¬ p ∣ Differential.implicitDeriv (C a) p := by
  intro hd
  obtain ⟨q, hq, hpq, hqd⟩ := exists_monic_of_dvd_implicitDeriv hp hd
  have hqi : Irreducible q := hpq.irreducible hp
  have h0 : Differential.implicitDeriv (C a) q = 0 :=
    eq_zero_of_dvd_of_degree_lt hqd
      ((degree_implicitDeriv_C_lt a hq).trans_le (degree_eq_natDegree hqi.ne_zero).ge)
  obtain ⟨c, hc⟩ := eq_C_of_algebraMap_mem_range
    (hnc _ (by rw [monomialDerivation_algebraMap_eq_implicitDeriv, h0, map_zero]))
  exact hqi.not_isUnit (by
    rw [hc]
    exact isUnit_C.mpr (IsUnit.mk0 c (by rintro rfl; exact hqi.ne_zero (by simpa using hc))))

/-- **Rosenlicht's §4 Lemma, primitive case** (Bronstein SI-I Lemma 5.1.2,
p.131): if `D q ∈ K` then `q = c·t + d` with `c′ = 0`. -/
theorem eq_C_mul_X_add_C_of_implicitDeriv_eq_C [CharZero K] (hnc : ModelNoNewConstants (C a))
    {q : K[X]} {d : K} (hq : Differential.implicitDeriv (C a) q = C d) :
    q = C (q.coeff 1) * X + C (q.coeff 0) ∧ (q.coeff 1)′ = 0 := by
  have hcoeff : ∀ m, 1 ≤ m → (q.coeff m)′ + a * (q.coeff (m + 1) * (m + 1)) = 0 := by
    intro m hm
    rw [← coeff_implicitDeriv_C, hq, coeff_C]
    simp [show m ≠ 0 by omega]
  have hle : q.natDegree ≤ 1 := by
    by_contra hlt
    push Not at hlt
    set n := q.natDegree
    set c := q.coeff n
    have hc : c ≠ 0 := by
      have : q ≠ 0 := by rintro rfl; simp [n] at hlt
      exact leadingCoeff_ne_zero.mpr this
    have hn : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : c′ = 0 := by
      have := hcoeff n (by omega)
      rwa [coeff_eq_zero_of_natDegree_lt (by omega : n < n + 1), zero_mul, mul_zero,
        add_zero] at this
    have h2 : (q.coeff (n - 1))′ + a * (c * n) = 0 := by
      have := hcoeff (n - 1) (by omega)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ n),
        show ((n - 1 : ℕ) : K) + 1 = n by rw [Nat.cast_sub (by omega)]; ring] at this
    -- `y = c·t + q_{n-1}/n` is a constant of the model
    obtain ⟨e, he⟩ := eq_C_of_algebraMap_mem_range (hnc (ι (C c * X + C (q.coeff (n - 1) / n)))
      (by
        rw [monomialDerivation_algebraMap_eq_implicitDeriv, Derivation.map_add,
          Derivation.leibniz, Differential.implicitDeriv_C, Differential.implicitDeriv_X,
          Differential.implicitDeriv_C, h1]
        simp only [map_zero, smul_eq_mul, mul_zero]
        have hdn : (n : K) * (q.coeff (n - 1) / n)′ = (q.coeff (n - 1))′ := by
          have := congrArg Differential.deriv (div_mul_cancel₀ (q.coeff (n - 1)) hn)
          rwa [Derivation.leibniz, Derivation.map_natCast, smul_zero, zero_add,
            smul_eq_mul] at this
        have hz : c * a + (q.coeff (n - 1) / n)′ = 0 := by
          apply mul_left_cancel₀ hn
          linear_combination h2 + hdn
        simp only [← C_mul, add_zero, ← C_add, hz, map_zero]))
    have := congrArg (fun r => r.coeff 1) he
    simp at this
    exact hc this
  refine ⟨eq_X_add_C_of_natDegree_le_one hle, ?_⟩
  have := hcoeff 1 le_rfl
  rwa [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < 1 + 1), zero_mul, mul_zero,
    add_zero] at this

end Primitive

section Hyperexp

variable (b : K)

lemma degree_implicitDeriv_C_mul_X_sub_lt {q : K[X]} (hq : q.Monic) :
    (Differential.implicitDeriv (C b * X) q - C (b * q.natDegree) * q).degree < q.natDegree := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_sub, coeff_implicitDeriv_C_mul_X, coeff_C_mul]
  rcases hm.lt_or_eq with hlt | heq
  · rw [coeff_eq_zero_of_natDegree_lt hlt]
    simp
  · rw [← heq, ← leadingCoeff, hq.leadingCoeff, Derivation.map_one_eq_zero]
    ring

lemma monomialDerivation_X_of_hyperexp :
    (Δ (C b * X)) (ι X) = ι (C b * X) := by
  rw [monomialDerivation_algebraMap_eq_implicitDeriv, Differential.implicitDeriv_X]

/-- `Δ(q/tᵏ) = (D q − k·b·q)/tᵏ`. -/
lemma monomialDerivation_div_X_pow (q : K[X]) (k : ℕ) :
    (Δ (C b * X)) (ι q / ι X ^ k) =
      ι (Differential.implicitDeriv (C b * X) q - C (b * k) * q) / ι X ^ k := by
  have hX : ι X ≠ 0 := RatFunc.algebraMap_ne_zero X_ne_zero
  rw [Derivation.leibniz_div, Derivation.leibniz_pow, monomialDerivation_X_of_hyperexp,
    monomialDerivation_algebraMap_eq_implicitDeriv]
  rcases k with _ | k
  · simp
  · simp only [smul_eq_mul, nsmul_eq_mul, map_sub, map_mul, Nat.add_sub_cancel, Nat.cast_add,
      Nat.cast_one, RatFunc.algebraMap_C]
    field_simp
    simp only [map_add, map_natCast, map_one]
    ring

/-- **Hyperexponential case: every irreducible `p ≠ t` is normal**
(Bronstein SI-I Thm 5.1.2, p.130, `S^irr = {t}`). -/
theorem not_dvd_implicitDeriv_of_hyperexp (hnc : ModelNoNewConstants (C b * X)) {p : K[X]}
    (hp : Irreducible p) (hpX : ¬ p ∣ X) : ¬ p ∣ Differential.implicitDeriv (C b * X) p := by
  intro hd
  obtain ⟨q, hq, hpq, hqd⟩ := exists_monic_of_dvd_implicitDeriv hp hd
  have hqi : Irreducible q := hpq.irreducible hp
  have hqX : ¬ q ∣ X := fun h => hpX (hpq.dvd.trans h)
  set n := q.natDegree
  have h0 : Differential.implicitDeriv (C b * X) q - C (b * n) * q = 0 :=
    eq_zero_of_dvd_of_degree_lt (dvd_sub hqd (dvd_mul_left _ _))
      ((degree_implicitDeriv_C_mul_X_sub_lt b hq).trans_le (degree_eq_natDegree hqi.ne_zero).ge)
  have hy := hnc (ι q / ι X ^ n) (by rw [monomialDerivation_div_X_pow, h0, map_zero, zero_div])
  obtain ⟨c, hc⟩ := hy
  have hX : ι X ≠ 0 := RatFunc.algebraMap_ne_zero X_ne_zero
  have hqc : q = C c * X ^ n := by
    apply IsFractionRing.injective K[X] (RatFunc K)
    rw [map_mul, map_pow, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, hc,
      div_mul_cancel₀ _ (pow_ne_zero _ hX)]
  have hn : n ≠ 0 := fun h => hqi.not_isUnit (by
    rw [hqc, h, pow_zero, mul_one]
    exact isUnit_C.mpr (IsUnit.mk0 c (by rintro rfl; exact hqi.ne_zero (by simp [hqc]))))
  have : X ∣ q := by rw [hqc]; exact dvd_mul_of_dvd_right (dvd_pow_self X hn) _
  exact hqX (irreducible_X.associated_of_dvd hqi this).symm.dvd

/-- **Rosenlicht's §4 Lemma, hyperexponential case** (Rosenlicht 1972,
p.970): if `x = q/tᵏ` and `Δ x ∈ K`, then `x ∈ K`. -/
theorem mem_range_of_deriv_mem_range_of_hyperexp (hnc : ModelNoNewConstants (C b * X))
    (q : K[X]) (k : ℕ)
    (hd : (Δ (C b * X)) (ι q / ι X ^ k) ∈ (algebraMap K (RatFunc K)).range) :
    ι q / ι X ^ k ∈ (algebraMap K (RatFunc K)).range := by
  have hX : ι X ≠ 0 := RatFunc.algebraMap_ne_zero X_ne_zero
  obtain ⟨c, hc⟩ := hd
  rw [monomialDerivation_div_X_pow] at hc
  have hpoly : Differential.implicitDeriv (C b * X) q - C (b * k) * q = C c * X ^ k := by
    apply IsFractionRing.injective K[X] (RatFunc K)
    rw [show ι (C c * X ^ k) = algebraMap K (RatFunc K) c * ι X ^ k by
      rw [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C], hc,
      div_mul_cancel₀ _ (pow_ne_zero _ hX)]
  -- every coefficient `q_j` with `j ≠ k` vanishes: `q_j·tʲ/tᵏ` would be a constant
  have hj : ∀ j, j ≠ k → q.coeff j = 0 := by
    intro j hjk
    have hcj : (q.coeff j)′ + b * j * q.coeff j - b * k * q.coeff j = 0 := by
      have := congrArg (fun r => r.coeff j) hpoly
      simp only [coeff_sub, coeff_implicitDeriv_C_mul_X, coeff_C_mul, coeff_X_pow, hjk,
        ↓reduceIte, mul_zero] at this
      linear_combination this
    obtain ⟨e, he⟩ := hnc (ι (C (q.coeff j) * X ^ j) / ι X ^ k) (by
      rw [monomialDerivation_div_X_pow]
      convert zero_div (ι X ^ k)
      convert map_zero (algebraMap K[X] (RatFunc K))
      ext m
      simp only [coeff_sub, coeff_implicitDeriv_C_mul_X, coeff_C_mul, coeff_X_pow, coeff_zero]
      split_ifs with hm
      · subst hm
        simp only [mul_one]
        linear_combination hcj
      · simp)
    have := congrArg (fun r => r * ι X ^ k) he
    simp only [div_mul_cancel₀ _ (pow_ne_zero _ hX)] at this
    rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, ← map_pow, ← map_mul] at this
    have h2 := congrArg (fun r => r.coeff j) (IsFractionRing.injective K[X] (RatFunc K) this)
    simpa [coeff_C_mul_X_pow, hjk] using h2.symm
  have hq : q = C (q.coeff k) * X ^ k := by
    ext j
    rw [coeff_C_mul_X_pow]
    split_ifs with h
    · rw [h]
    · exact hj j h
  refine ⟨q.coeff k, ?_⟩
  conv_rhs => rw [hq]
  rw [map_mul, map_pow, RatFunc.algebraMap_C, mul_div_cancel_right₀ _ (pow_ne_zero _ hX),
    RatFunc.algebraMap_eq_C]

end Hyperexp

end Risch
