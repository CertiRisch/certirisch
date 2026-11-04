import Risch.Exp.Spec.BaseChange
import Risch.Monomial.ExpCriterion
import Risch.Run.RischSound

/-!
# P11a item (3): Theorem 5.9.1 (pp.160–162), the Laurent coefficients at an exp step

* `expPoly_eq` ((5.16)/(5.17)), `expPoly_no` (the "no" half; both signed off, draft v5);
* the `a₀` half: `expPoly_a0_mpr` (←), and `expPoly_a0_of_eq_deriv` (the iff when `η₀ = b′`, the
  tower case), `expPoly_a0'` (any `η₀`: `a₀ − c·η₀` for a constant `c`). The iff without
  `η₀ = b′` is false (`Test/ExpPolyA0Cex.lean`: the log term `c·Dt/t = c·η₀` lands in `t⁰`).
-/

/-! # P11a item (3), wave 3a: Theorem 5.9.1 (pp.160–162), the Laurent coefficients (draft v5) -/

open Risch Risch.Exp Risch.Run Risch.Rde Polynomial
open scoped Differential

namespace Risch.Exp

variable {k : Type*} [Field k] [CharZero k] [Differential k]

theorem deriv_X_zpow (η₀ : k) (i : ℤ) :
    monomialDerivation (algebraMap k[X] (RatFunc k) (C η₀ * X)) (RatFunc.X ^ i) =
      algebraMap k (RatFunc k) ((i : k) * η₀) * RatFunc.X ^ i := by
  set D := monomialDerivation (algebraMap k[X] (RatFunc k) (C η₀ * X))
  have hX0 : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  have hX : D RatFunc.X = algebraMap k (RatFunc k) η₀ * RatFunc.X := by
    simp only [D, monomialDerivation_X, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
      RatFunc.algebraMap_eq_C]
  have hnat : ∀ n : ℕ, D (RatFunc.X ^ n) = algebraMap k (RatFunc k) ((n : k) * η₀) * RatFunc.X ^ n := by
    intro n
    rcases n with _ | n
    · simp
    · rw [Derivation.leibniz_pow, hX, Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, map_mul,
        map_natCast, pow_succ]
      push_cast
      ring
  rcases Int.eq_nat_or_neg i with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, hnat]; push_cast; rfl
  · rw [zpow_neg, zpow_natCast, Derivation.leibniz_inv, hnat, smul_eq_mul]
    have : (RatFunc.X : RatFunc k) ^ n ≠ 0 := pow_ne_zero _ hX0
    push_cast
    field_simp

theorem expPoly_eq (η₀ : k) (s : Finset ℤ) (a v : ℤ → k) (h0 : (0 : ℤ) ∉ s)
    (hv : ∀ i ∈ s, (v i)′ + (i : k) * η₀ * v i = a i) :
    letI : Differential (RatFunc k) :=
      ⟨monomialDerivation (algebraMap k[X] (RatFunc k) (C η₀ * X))⟩
    (∑ i ∈ insert 0 s, algebraMap k (RatFunc k) (a i) * RatFunc.X ^ i) -
      (∑ i ∈ s, algebraMap k (RatFunc k) (v i) * RatFunc.X ^ i)′ =
      algebraMap k (RatFunc k) (a 0) := by
  show _ - monomialDerivation (algebraMap k[X] (RatFunc k) (C η₀ * X)) _ = _
  rw [Finset.sum_insert h0, map_sum, zpow_zero, mul_one, add_sub_assoc, add_eq_left, sub_eq_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Derivation.leibniz, deriv_X_zpow, monomialDerivation_algebraMap, smul_eq_mul, smul_eq_mul,
    ← hv i hi]
  simp only [map_add, map_mul]
  ring

section NoHalf

local notation "ι" => algebraMap k[X] (RatFunc k)


omit [CharZero k] [Differential k] in
/-- A Laurent polynomial with exponents `≥ -M`, over the common denominator `Xᴹ`. -/
theorem laurent_eq_div (S : Finset ℤ) (a : ℤ → k) (M : ℕ) (hM : ∀ j ∈ S, 0 ≤ j + M) :
    ∑ j ∈ S, algebraMap k (RatFunc k) (a j) * RatFunc.X ^ j =
      ι (∑ j ∈ S, C (a j) * X ^ (j + M).toNat) / ι X ^ M := by
  have hX0 : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  rw [map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, ← RatFunc.algebraMap_eq_C,
    mul_div_assoc]
  congr 1
  rw [eq_div_iff (pow_ne_zero _ hX0), ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hX0,
    Int.toNat_of_nonneg (hM j hj)]

omit [CharZero k] [Differential k] in
theorem laurent_coeff (S : Finset ℤ) (a : ℤ → k) (M : ℕ) (hM : ∀ j ∈ S, 0 ≤ j + M) {i : ℤ}
    (hi : i ∈ S) :
    (∑ j ∈ S, C (a j) * X ^ (j + M).toNat).coeff (i + M).toNat = a i := by
  rw [finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    rw [coeff_C_mul_X_pow]
    split_ifs with h
    · exfalso
      apply hji
      have := congrArg (fun n : ℕ => (n : ℤ)) h
      simp only [Int.toNat_of_nonneg (hM j hj), Int.toNat_of_nonneg (hM i hi)] at this
      omega
    · rfl
  · intro h; exact absurd hi h

omit [CharZero k] in
theorem natDegree_implicitDeriv_le (b : k) (q : k[X]) :
    (Differential.implicitDeriv (C b * X) q).natDegree ≤ q.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_implicitDeriv_C_mul_X, coeff_eq_zero_of_natDegree_lt hN]
  simp

omit [CharZero k] in
/-- For `Dt = η₀·t`, a nonzero special `u` has `Δu/u ∈ k`. -/
theorem special_logDeriv_mem (η₀ : k) {u : k[X]} (hu : u ≠ 0)
    (hsp : IsSpecialPoly (C η₀ * X) u) :
    ∃ w : k, monomialDerivation (ι (C η₀ * X)) (ι u) / ι u = algebraMap k (RatFunc k) w := by
  obtain ⟨r, hr⟩ := hsp
  have hu' : ι u ≠ 0 := RatFunc.algebraMap_ne_zero hu
  obtain ⟨r0, hr0⟩ : ∃ r0, r = C r0 := by
    by_cases hr0 : r = 0
    · exact ⟨0, by rw [hr0, map_zero]⟩
    refine ⟨r.coeff 0, eq_C_of_natDegree_eq_zero ?_⟩
    have h1 := natDegree_implicitDeriv_le η₀ u
    rw [hr, natDegree_mul hu hr0] at h1
    omega
  refine ⟨r0, ?_⟩
  rw [monomialDerivation_algebraMap_eq_implicitDeriv, hr, hr0, map_mul, mul_div_cancel_left₀ _ hu',
    RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

omit [CharZero k] in
theorem logPart_mem (η₀ : k) (cs : List (k × k[X]))
    (hcs : ∀ cu ∈ cs, cu.1′ = 0 ∧ cu.2 ≠ 0 ∧ IsSpecialPoly (C η₀ * X) cu.2) :
    ∃ L : k, (cs.map fun cu => RatFunc.C cu.1 *
      (monomialDerivation (ι (C η₀ * X)) (ι cu.2) / ι cu.2)).sum = algebraMap k (RatFunc k) L := by
  induction cs with
  | nil => exact ⟨0, by simp⟩
  | cons cu cs ih =>
    obtain ⟨L, hL⟩ := ih fun c hc => hcs c (List.mem_cons_of_mem _ hc)
    obtain ⟨w, hw⟩ := special_logDeriv_mem η₀ (hcs cu List.mem_cons_self).2.1
      (hcs cu List.mem_cons_self).2.2
    refine ⟨cu.1 * w + L, ?_⟩
    rw [List.map_cons, List.sum_cons, hL, hw, map_add, map_mul, RatFunc.algebraMap_eq_C]

omit [CharZero k] in
theorem isSpecialPoly_X_pow (η₀ : k) (M : ℕ) : IsSpecialPoly (C η₀ * X) (X ^ M) := by
  apply IsSpecialPoly.pow
  show X ∣ Differential.implicitDeriv (C η₀ * X) X
  rw [Differential.implicitDeriv_X]
  exact dvd_mul_left _ _

theorem expPoly_no (η₀ : k) (hη : ¬ IsLogDerivRadical η₀) (hCF : ConstantsAlgClosed k)
    (s : Finset ℤ) (a : ℤ → k) (i : ℤ) (hi : i ∈ s) (hi0 : i ≠ 0)
    (hno : ¬ ∃ v : k, v′ + (i : k) * η₀ * v = a i) :
    ¬ HasElementaryIntegralAnyConstants (MonomialExt k (C η₀ * X))
      (∑ i ∈ insert 0 s, algebraMap k (MonomialExt k (C η₀ * X)) (a i) * MonomialExt.t ^ i) := by
  intro hint
  have hnc := modelNoNewConstants_of_hyperexp η₀ hη
  set S := insert (0 : ℤ) s
  set p : RatFunc k := ∑ j ∈ S, algebraMap k (RatFunc k) (a j) * RatFunc.X ^ j with hp
  -- a bound for the negative exponents
  set M₀ : ℕ := S.sup fun j => (-j).toNat
  have hM₀ : ∀ j ∈ S, 0 ≤ j + M₀ := fun j hj => by
    have h1 : (-j).toNat ≤ M₀ := Finset.le_sup (f := fun j => (-j).toNat) hj
    have h2 : -j ≤ ((-j).toNat : ℤ) := Int.self_le_toNat (-j)
    omega
  have hpM : p = ι (∑ j ∈ S, C (a j) * X ^ (j + M₀).toNat) / ι X ^ M₀ :=
    laurent_eq_div S a M₀ hM₀
  have hred : IsReducedElt (C η₀ * X) p := by
    have h := RatFunc.denom_div_dvd (∑ j ∈ S, C (a j) * X ^ (j + M₀).toNat) (X ^ M₀)
    rw [map_pow, ← hpM] at h
    exact (isSpecialPoly_X_pow η₀ M₀).of_dvd (pow_ne_zero _ X_ne_zero) h
  obtain ⟨v, cs, hvred, hcs, hpv⟩ := reduced_integral_form (C η₀ * X) hnc hCF hred hint
  obtain ⟨L, hL⟩ := logPart_mem η₀ cs hcs
  rw [hL] at hpv
  -- `v = q/Xᴷ`
  have hvd := sd_denom_eq_X_pow hη hvred
  set K := v.denom.natDegree
  set M := M₀ + K
  set q := v.num * X ^ M₀
  have hX0 : ι X ≠ 0 := RatFunc.algebraMap_ne_zero X_ne_zero
  have hv : v = ι q / ι X ^ M := by
    conv_lhs => rw [← RatFunc.num_div_denom v, hvd]
    rw [map_mul, map_pow, map_pow, pow_add]
    field_simp
  have hM : ∀ j ∈ S, 0 ≤ j + M := fun j hj => by have := hM₀ j hj; omega
  rw [hp, laurent_eq_div S a M hM, hv, monomialDerivation_div_X_pow] at hpv
  set P := ∑ j ∈ S, C (a j) * X ^ (j + M).toNat
  have hpoly : P = Differential.implicitDeriv (C η₀ * X) q - C (η₀ * M) * q + C L * X ^ M := by
    apply IsFractionRing.injective k[X] (RatFunc k)
    have hXM : ι X ^ M ≠ 0 := pow_ne_zero _ hX0
    rw [div_eq_iff hXM] at hpv
    rw [hpv, add_mul, div_mul_cancel₀ _ hXM, (algebraMap k[X] (RatFunc k)).map_add,
      (algebraMap k[X] (RatFunc k)).map_mul, (algebraMap k[X] (RatFunc k)).map_pow,
      RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
  have hiS : i ∈ S := Finset.mem_insert_of_mem hi
  have hc := congrArg (fun r => r.coeff (i + M).toNat) hpoly
  have hne : (i + M).toNat ≠ M := by have := hM i hiS; omega
  rw [laurent_coeff S a M hM hiS, coeff_add, coeff_sub, coeff_implicitDeriv_C_mul_X, coeff_C_mul,
    coeff_C_mul_X_pow] at hc
  simp only [hne, ↓reduceIte, add_zero] at hc
  have hn : (((i + M).toNat : ℕ) : k) = (i : k) + M := by
    have : (((i + M).toNat : ℕ) : ℤ) = i + M := Int.toNat_of_nonneg (hM i hiS)
    exact_mod_cast this
  rw [hn] at hc
  exact hno ⟨q.coeff (i + M).toNat, by rw [hc]; ring⟩

end NoHalf

section LiouvilleHyperexp

open IsDedekindDomain WithZero

variable {K : Type*} [Field K] [Differential K]

local notation "φ" => algebraMap K[X] (RatFunc K)

/-- `exists_liouville_form_exp` for any hyperexponential `β` (not only `β = b′`): the
coefficient `d` of `Δt/t = β` is a constant, and `A − d·β` has a Liouville form over `K`. -/
theorem exists_liouville_form_hyperexp [CharZero K] {β : K}
    (hnc : ModelNoNewConstants (C β * X)) (A : K) {ι : Type} [Fintype ι] (c : ι → K)
    (hc : ∀ x, (c x)′ = 0) (u : ι → RatFunc K) (v : RatFunc K)
    (h' : algebraMap K (RatFunc K) A = ∑ x, algebraMap K (RatFunc K) (c x) *
      (monomialDerivation (φ (C β * X)) (u x) / u x) + monomialDerivation (φ (C β * X)) v) :
    ∃ d : K, d′ = 0 ∧ ∃ (ι₀ : Type) (_ : Fintype ι₀) (c₀ : ι₀ → K) (_ : ∀ x, (c₀ x)′ = 0)
      (u₀ : ι₀ → K) (v₀ : K), A - d * β = ∑ x, c₀ x * Differential.logDeriv (u₀ x) + v₀′ := by
  classical
  have hnorm : ∀ p (hp : Irreducible p), ¬ p ∣ X →
      ¬ p ∣ Differential.implicitDeriv (C β * X) p := fun p hp hpX =>
    not_dvd_implicitDeriv_of_hyperexp β hnc hp hpX
  obtain ⟨q, k, hv⟩ := exists_eq_div_X_pow_of_valuation_le_one fun p hp hpX =>
    valuation_le_one_of_eq hp (hnorm p hp hpX) A c u v h'
  obtain ⟨P, d, hP, hdc, hsum⟩ := exists_sum_logDeriv_eq (C β * X) c u
  set L := ∑ x, c x * Differential.logDeriv (u x).num.leadingCoeff
  have hrest : ∑ p ∈ P, algebraMap K (RatFunc K) (d p) *
      (monomialDerivation (φ (C β * X)) (φ p) / φ p) =
        algebraMap K (RatFunc K) (A - L) - monomialDerivation (φ (C β * X)) v := by
    rw [map_sub (algebraMap K (RatFunc K)), h', hsum]
    ring
  have hX0 : φ X ≠ 0 := RatFunc.algebraMap_ne_zero X_ne_zero
  have hpX : ∀ p ∈ P, p ≠ X → ¬ p ∣ X := fun p hpP hne hdvd =>
    hne (eq_of_monic_of_associated (hP p hpP).2 monic_X
      ((hP p hpP).1.associated_of_dvd irreducible_X hdvd))
  have hd0 : ∀ p ∈ P, p ≠ X → d p = 0 := fun p hpP hne =>
    eq_zero_of_valuation_sum_le_one (C β * X) (hP p hpP).1 (hP p hpP).2
      (hnorm p (hP p hpP).1 (hpX p hpP hne)) P hP hpP d (by
        rw [hrest, hv, monomialDerivation_div_X_pow]
        refine (Valuation.map_sub _ _ _).trans
          (max_le (valuationAt_algebraMap_le_one _ _) ?_)
        rw [map_div₀, map_pow, (valuation_algebraMap_eq_one_iff (hP p hpP).1 X).mpr
          (hpX p hpP hne), one_pow, div_one]
        exact valuation_algebraMap_le_one _ _)
  set dX := if X ∈ P then d X else 0
  have hβ : monomialDerivation (φ (C β * X)) (φ X) / φ X = algebraMap K (RatFunc K) β := by
    rw [monomialDerivation_X_of_hyperexp, map_mul, mul_div_cancel_right₀ _ hX0,
      RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
  have hsumX : ∑ p ∈ P, algebraMap K (RatFunc K) (d p) *
      (monomialDerivation (φ (C β * X)) (φ p) / φ p) =
        algebraMap K (RatFunc K) (dX * β) := by
    by_cases hXP : X ∈ P
    · rw [Finset.sum_eq_single_of_mem X hXP
        (fun p hp hne => by rw [hd0 p hp hne, map_zero, zero_mul]), hβ, ← map_mul]
      simp [dX, hXP]
    · rw [Finset.sum_eq_zero (fun p hp => by
        rw [hd0 p hp (fun h => hXP (h ▸ hp)), map_zero, zero_mul])]
      simp [dX, hXP]
  have hΔv : monomialDerivation (φ (C β * X)) v = algebraMap K (RatFunc K) (A - L - dX * β) := by
    rw [map_sub (algebraMap K (RatFunc K)), ← hsumX, hrest]
    ring
  obtain ⟨v₀, hv₀⟩ := mem_range_of_deriv_mem_range_of_hyperexp β hnc q k
    (by rw [← hv, hΔv]; exact ⟨_, rfl⟩)
  rw [← hv] at hv₀
  have hA : A - L - dX * β = v₀′ := by
    apply FaithfulSMul.algebraMap_injective K (RatFunc K)
    rw [← hΔv, ← hv₀, monomialDerivation_algebraMap]
  have hdX : dX′ = 0 := by
    simp only [dX]
    split_ifs
    · exact hdc hc X
    · exact Derivation.map_zero _
  refine ⟨dX, hdX, ι, inferInstance, c, hc, fun x => (u x).num.leadingCoeff, v₀, ?_⟩
  linear_combination hA

/-- **`down` for a hyperexponential `t` with `Dt/t = β`** (any `β`, not only `β = b′`): if `f ∈ K`
has an elementary integral over `K(t)`, then `f − d·β` has one over `K` for a constant `d`. -/
theorem hasElemAny_down_hyperexp [CharZero K] (β : K) (hnc : ModelNoNewConstants (C β * X))
    (hCE : ConstantsAlgClosed (MonomialExt K (C β * X))) {f : K}
    (h : HasElementaryIntegralAnyConstants (MonomialExt K (C β * X)) (algebraMap K _ f)) :
    ∃ d : K, d′ = 0 ∧ HasElementaryIntegralAnyConstants K (f - d * β) := by
  obtain ⟨ι, _, c, hc, u, v, hf⟩ := liouville_anyConstants hCE h
  obtain ⟨c', hc', hcc⟩ := exists_const_preimage hnc c hc
  simp only [← hcc] at hf
  obtain ⟨d, hd, hform⟩ := exists_liouville_form_hyperexp hnc f c' hc' u v hf
  exact ⟨d, hd, (hasElementaryIntegral_of_liouville hform).anyConstants⟩

end LiouvilleHyperexp

/- **`expPoly_a0` (proposed in P11a item (3), wave 3; never signed off) is FALSE**; refuted by
`not_expPoly_a0` (`Test/ExpPolyA0Cex.lean`).

theorem expPoly_a0 (η₀ : k) (hη : ¬ IsLogDerivRadical η₀) (hCF : ConstantsAlgClosed k)
    (s : Finset ℤ) (a v : ℤ → k) (h0 : (0 : ℤ) ∉ s)
    (hv : ∀ i ∈ s, (v i)′ + (i : k) * η₀ * v i = a i) :
    HasElementaryIntegralAnyConstants (MonomialExt k (C η₀ * X))
      (∑ i ∈ insert 0 s, algebraMap k (MonomialExt k (C η₀ * X)) (a i) * MonomialExt.t ^ i) ↔
    HasElementaryIntegralAnyConstants k (a 0)

Direction (←) holds (`expPoly_a0_mpr`); with `η₀ = b′` the iff holds (`expPoly_a0_of_eq_deriv`);
for general `η₀` the right side must allow `a₀ − c·η₀` (`expPoly_a0'`). -/

/-- `expPoly_eq` in the model `MonomialExt`. -/
theorem expPoly_sub_deriv (η₀ : k) (s : Finset ℤ) (a v : ℤ → k) (h0 : (0 : ℤ) ∉ s)
    (hv : ∀ i ∈ s, (v i)′ + (i : k) * η₀ * v i = a i) :
    (∑ i ∈ insert 0 s, algebraMap k (MonomialExt k (C η₀ * X)) (a i) * MonomialExt.t ^ i) -
      (∑ i ∈ s, algebraMap k (MonomialExt k (C η₀ * X)) (v i) * MonomialExt.t ^ i)′ =
      algebraMap k (MonomialExt k (C η₀ * X)) (a 0) :=
  expPoly_eq η₀ s a v h0 hv

/-- **`expPoly_a0`, direction (←)** (true as stated). -/
theorem expPoly_a0_mpr (η₀ : k) (hCF : ConstantsAlgClosed k)
    (s : Finset ℤ) (a v : ℤ → k) (h0 : (0 : ℤ) ∉ s)
    (hv : ∀ i ∈ s, (v i)′ + (i : k) * η₀ * v i = a i)
    (h : HasElementaryIntegralAnyConstants k (a 0)) :
    HasElementaryIntegralAnyConstants (MonomialExt k (C η₀ * X))
      (∑ i ∈ insert 0 s, algebraMap k (MonomialExt k (C η₀ * X)) (a i) * MonomialExt.t ^ i) := by
  have hup := hasElemAny_up (C η₀ * X) hCF h
  rw [← expPoly_sub_deriv η₀ s a v h0 hv] at hup
  exact (hasElemAny_sub_deriv _ _).mp hup

/-- **`expPoly_a0` with `η₀ = b′`** (the exponential case `t = eᵇ`, as on towers). -/
theorem expPoly_a0_of_eq_deriv (η₀ : k) (hη : ¬ IsLogDerivRadical η₀) (hCF : ConstantsAlgClosed k)
    (b : k) (hb : η₀ = b′)
    (s : Finset ℤ) (a v : ℤ → k) (h0 : (0 : ℤ) ∉ s)
    (hv : ∀ i ∈ s, (v i)′ + (i : k) * η₀ * v i = a i) :
    HasElementaryIntegralAnyConstants (MonomialExt k (C η₀ * X))
      (∑ i ∈ insert 0 s, algebraMap k (MonomialExt k (C η₀ * X)) (a i) * MonomialExt.t ^ i) ↔
    HasElementaryIntegralAnyConstants k (a 0) := by
  refine ⟨fun h => ?_, expPoly_a0_mpr η₀ hCF s a v h0 hv⟩
  have hnc := modelNoNewConstants_of_hyperexp η₀ hη
  have h' := (hasElemAny_sub_deriv _
    (∑ i ∈ s, algebraMap k (MonomialExt k (C η₀ * X)) (v i) * MonomialExt.t ^ i)).mpr h
  rw [expPoly_sub_deriv η₀ s a v h0 hv] at h'
  subst hb
  exact hasElemAny_down_exp b hnc (constantsAlgClosed_monomialExt _ hnc hCF) h'

omit [CharZero k] in
theorem logDeriv_t (η₀ : k) :
    Differential.logDeriv (MonomialExt.t : MonomialExt k (C η₀ * X)) =
      algebraMap k (MonomialExt k (C η₀ * X)) η₀ := by
  have ht0 : (MonomialExt.t : MonomialExt k (C η₀ * X)) ≠ 0 := RatFunc.X_ne_zero
  rw [Differential.logDeriv, MonomialExt.deriv_t_of_eq_C_mul_X rfl, mul_div_cancel_right₀ _ ht0]

/-- **`expPoly_a0`, corrected for any `η₀`** (Thm 5.9.1 with (5.15)'s `c·Dt/t` term kept): with every
`vᵢ` found, `∫ p` is elementary over `k(t)` iff `∫ (a₀ − c·η₀)` is elementary over `k` for some
constant `c`. -/
theorem expPoly_a0' (η₀ : k) (hη : ¬ IsLogDerivRadical η₀) (hCF : ConstantsAlgClosed k)
    (s : Finset ℤ) (a v : ℤ → k) (h0 : (0 : ℤ) ∉ s)
    (hv : ∀ i ∈ s, (v i)′ + (i : k) * η₀ * v i = a i) :
    HasElementaryIntegralAnyConstants (MonomialExt k (C η₀ * X))
      (∑ i ∈ insert 0 s, algebraMap k (MonomialExt k (C η₀ * X)) (a i) * MonomialExt.t ^ i) ↔
    ∃ c : k, c′ = 0 ∧ HasElementaryIntegralAnyConstants k (a 0 - c * η₀) := by
  have hnc := modelNoNewConstants_of_hyperexp η₀ hη
  constructor
  · intro h
    have h' := (hasElemAny_sub_deriv _
      (∑ i ∈ s, algebraMap k (MonomialExt k (C η₀ * X)) (v i) * MonomialExt.t ^ i)).mpr h
    rw [expPoly_sub_deriv η₀ s a v h0 hv] at h'
    exact hasElemAny_down_hyperexp η₀ hnc (constantsAlgClosed_monomialExt _ hnc hCF) h'
  · rintro ⟨c, hc, h⟩
    have hup := hasElemAny_up (C η₀ * X) hCF h
    rw [map_sub, map_mul, ← logDeriv_t,
      hasElemAny_sub_logDeriv _ _ _ (by rw [DifferentialAlgebra.deriv_algebraMap, hc, map_zero])
        RatFunc.X_ne_zero,
      ← expPoly_sub_deriv η₀ s a v h0 hv] at hup
    exact (hasElemAny_sub_deriv _ _).mp hup

end Risch.Exp


