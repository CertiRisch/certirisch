import Risch.Monomial.LogPart
import Risch.Monomial.Constants

/-!
# `IsLiouville` for one elementary monomial: H3 (ADR 0004, T7–T8)

Rosenlicht 1972 §5, pp.969–970; Bronstein SI-I proof of Thm 5.5.1,
Cases 1a–1b, pp.143–144. On the model `K(t)`, from
`A = Σ cᵢ·uᵢ′/uᵢ + v′` with `A ∈ K`:

1. `v` has no pole at a normal `p` (it would become a pole of order ≥ 2 that
   nothing else has): so `v` is a polynomial (logarithm), or `q/tᵏ`
   (exponential);
2. factoring each `uᵢ`, the coefficient of `p′/p` at every normal `p` must
   vanish, leaving `Σ cᵢ·wᵢ′/wᵢ` with `wᵢ ∈ K`, plus `d·b′` from `p = t` in
   the exponential case;
3. Rosenlicht's §4 Lemma: `v = c·t + d` with `c′ = 0` (logarithm,
   `v′ = c·b′/b + d′`), or `v ∈ K` (exponential).

H3 (`isLiouville_of_isElementaryMonomial`) follows by H1.
-/

namespace Risch

open Polynomial IsDedekindDomain WithZero UniqueFactorizationMonoid
open scoped Differential

variable {K : Type*} [Field K] [Differential K]

local notation "φ" => algebraMap K[X] (RatFunc K)

/-- **Rearranging the logarithmic part** over the monic irreducible factors
`P` of all the `uᵢ`. -/
lemma exists_sum_logDeriv_eq [DecidableEq K] (η : K[X]) {ι : Type} [Fintype ι] (c : ι → K)
    (u : ι → RatFunc K) :
    ∃ (P : Finset K[X]) (d : K[X] → K), (∀ p ∈ P, Irreducible p ∧ p.Monic) ∧
      ((∀ x, (c x)′ = 0) → ∀ p, (d p)′ = 0) ∧
      ∑ x, algebraMap K (RatFunc K) (c x) *
          (monomialDerivation (φ η) (u x) / u x) =
        algebraMap K (RatFunc K) (∑ x, c x * Differential.logDeriv (u x).num.leadingCoeff) +
          ∑ p ∈ P, algebraMap K (RatFunc K) (d p) *
            (monomialDerivation (φ η) (φ p) / φ p) := by
  classical
  let P : Finset K[X] := Finset.univ.biUnion fun x =>
    (normalizedFactors (u x).num).toFinset ∪ (normalizedFactors (u x).denom).toFinset
  let d : K[X] → K := fun p => ∑ x, c x *
    (((normalizedFactors (u x).num).count p : K) - (normalizedFactors (u x).denom).count p)
  have hmem : ∀ p ∈ P, Irreducible p ∧ p.Monic := by
    intro p hp
    obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.mp hp
    have key : ∀ q : K[X], p ∈ (normalizedFactors q).toFinset → Irreducible p ∧ p.Monic := by
      intro q h
      have h' := Multiset.mem_toFinset.mp h
      have hq : q ≠ 0 := fun h0 => by rw [h0, normalizedFactors_zero] at h'; simp at h'
      exact ((Polynomial.mem_normalizedFactors_iff hq).mp h').imp_right And.left
    rcases Finset.mem_union.mp hx with h | h
    · exact key _ h
    · exact key _ h
  refine ⟨P, d, hmem, fun hc p => ?_, ?_⟩
  · simp only [d, map_sum]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [Derivation.leibniz, Derivation.map_sub, deriv_natCast, deriv_natCast,
      hc x, sub_zero, smul_zero, smul_zero, add_zero]
  · have hP0 : ∀ p ∈ P, p ≠ 0 := fun p hp => (hmem p hp).1.ne_zero
    have hx : ∀ x, monomialDerivation (φ η) (u x) / u x =
        algebraMap K (RatFunc K) (Differential.logDeriv (u x).num.leadingCoeff) +
          ∑ p ∈ P, (((normalizedFactors (u x).num).count p : RatFunc K) -
            (normalizedFactors (u x).denom).count p) *
            (monomialDerivation (φ η) (φ p) / φ p) := fun x =>
      deriv_div_eq_sum η (u x) P
        (fun p hp => Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, Finset.mem_union_left _ hp⟩)
        (fun p hp => Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, Finset.mem_union_right _ hp⟩)
        hP0
    simp only [hx, mul_add, Finset.sum_add_distrib, map_sum, map_mul, Finset.mul_sum, d]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [map_sub, map_natCast]
    ring

omit [Differential K] in
/-- `alg A` for `A ∈ K` has no pole anywhere. -/
lemma valuationAt_algebraMap_le_one {p : K[X]} (hp : Irreducible p) (A : K) :
    valuationAt hp (algebraMap K (RatFunc K) A) ≤ 1 := by
  rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C]
  exact valuation_algebraMap_le_one hp _

/-- At a normal `p`, `Σ cᵢ·Δuᵢ/uᵢ` has at most a simple pole. -/
lemma valuation_sum_logDeriv_le {η p : K[X]} (hp : Irreducible p)
    (hn : ¬ p ∣ Differential.implicitDeriv η p) {ι : Type} [Fintype ι] (c : ι → K)
    (u : ι → RatFunc K) :
    valuationAt hp (∑ x, algebraMap K (RatFunc K) (c x) *
      (monomialDerivation (φ η) (u x) / u x)) ≤ exp (1 : ℤ) := by
  refine Valuation.map_sum_le _ fun x _ => ?_
  rw [map_mul]
  calc valuationAt hp (algebraMap K (RatFunc K) (c x)) *
        valuationAt hp (monomialDerivation (φ η) (u x) / u x) ≤ 1 * exp (1 : ℤ) := by
        gcongr
        · exact valuationAt_algebraMap_le_one hp _
        · exact valuation_logDeriv_le η hp hn _
    _ = exp (1 : ℤ) := one_mul _

/-- At a normal `p`, `v` has no pole if `Δv = A − Σ cᵢ·Δuᵢ/uᵢ` with `A ∈ K`. -/
lemma valuation_le_one_of_eq [CharZero K] {η p : K[X]} (hp : Irreducible p)
    (hn : ¬ p ∣ Differential.implicitDeriv η p) {ι : Type} [Fintype ι] (A : K) (c : ι → K)
    (u : ι → RatFunc K) (v : RatFunc K)
    (h : algebraMap K (RatFunc K) A = ∑ x, algebraMap K (RatFunc K) (c x) *
      (monomialDerivation (φ η) (u x) / u x) + monomialDerivation (φ η) v) :
    valuationAt hp v ≤ 1 := by
  apply valuation_le_one_of_deriv_le η hp hn
  rw [show monomialDerivation (φ η) v = algebraMap K (RatFunc K) A - ∑ x,
    algebraMap K (RatFunc K) (c x) * (monomialDerivation (φ η) (u x) / u x) by rw [h]; ring]
  refine (Valuation.map_sub _ _ _).trans (max_le ((valuationAt_algebraMap_le_one hp A).trans ?_)
    (valuation_sum_logDeriv_le hp hn c u))
  rw [← exp_zero]
  exact exp_le_exp.mpr (by norm_num)

/-- **T7, tracked** (shared core of T7 and the tower descent, ADR 0006): on the logarithmic
(primitive) model, if `A = Σ cᵢ·uᵢ′/uᵢ + v′` with `A ∈ K`, then `v = c₁·t + c₀` with `c₁′ = 0`, and
`A = Σ cᵢ·lcᵢ′/lcᵢ + c₁·a + c₀′`, where `lcᵢ` is the leading coefficient of `uᵢ`'s numerator.
Rosenlicht 1972 pp.969–970; it does not need `a` to be a logarithmic derivative. -/
theorem exists_liouville_form_log_tracked [CharZero K] {a : K}
    (hnc : ModelNoNewConstants (C a)) (A : K) {ι : Type} [Fintype ι] (c : ι → K)
    (u : ι → RatFunc K) (v : RatFunc K)
    (h : algebraMap K (RatFunc K) A = ∑ x, algebraMap K (RatFunc K) (c x) *
      (monomialDerivation (φ (C a)) (u x) / u x) + monomialDerivation (φ (C a)) v) :
    ∃ c₁ c₀ : K, c₁′ = 0 ∧
      v = algebraMap K (RatFunc K) c₁ * RatFunc.X + algebraMap K (RatFunc K) c₀ ∧
      A = ∑ x, c x * Differential.logDeriv (u x).num.leadingCoeff + c₁ * a + c₀′ := by
  classical
  -- 1. `v` is a polynomial
  have hv := eq_algebraMap_num_of_valuation_le_one fun p hp =>
    valuation_le_one_of_eq hp (not_dvd_implicitDeriv_of_primitive a hnc hp) A c u v h
  set q := v.num
  -- 2. the logarithmic part
  obtain ⟨P, d, hP, -, hsum⟩ := exists_sum_logDeriv_eq (C a) c u
  set L := ∑ x, c x * Differential.logDeriv (u x).num.leadingCoeff
  have hΔv : monomialDerivation (φ (C a)) v = φ (Differential.implicitDeriv (C a) q) := by
    rw [hv, monomialDerivation_algebraMap_eq_implicitDeriv]
  have hrest : ∑ p ∈ P, algebraMap K (RatFunc K) (d p) *
      (monomialDerivation (φ (C a)) (φ p) / φ p) =
        φ (C (A - L) - Differential.implicitDeriv (C a) q) := by
    have hφ : φ (C (A - L) - Differential.implicitDeriv (C a) q) = algebraMap K (RatFunc K) A -
        algebraMap K (RatFunc K) L - monomialDerivation (φ (C a)) v := by
      rw [hΔv, map_sub φ (C (A - L)), RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
      simp only [map_sub]
    rw [hφ, h, hsum]
    ring
  have hd0 : ∀ p ∈ P, d p = 0 := fun p hpP =>
    eq_zero_of_valuation_sum_le_one (C a) (hP p hpP).1 (hP p hpP).2
      (not_dvd_implicitDeriv_of_primitive a hnc (hP p hpP).1) P hP hpP d
      (by rw [hrest]; exact valuation_algebraMap_le_one _ _)
  have hzero : ∑ p ∈ P, algebraMap K (RatFunc K) (d p) *
      (monomialDerivation (φ (C a)) (φ p) / φ p) = 0 :=
    Finset.sum_eq_zero fun p hp => by rw [hd0 p hp, map_zero, zero_mul]
  have hDq : Differential.implicitDeriv (C a) q = C (A - L) := by
    have := hrest.symm.trans hzero
    rw [map_eq_zero_iff _ (IsFractionRing.injective _ _), sub_eq_zero] at this
    exact this.symm
  -- 3. Rosenlicht's §4 Lemma: `q = c₁·t + c₀`, `c₁′ = 0`
  obtain ⟨hq, hc1⟩ := eq_C_mul_X_add_C_of_implicitDeriv_eq_C a hnc hDq
  have hA : A - L = q.coeff 1 * a + (q.coeff 0)′ := by
    have h2 := hDq
    rw [hq, Derivation.map_add, Derivation.leibniz, Differential.implicitDeriv_X,
      Differential.implicitDeriv_C, Differential.implicitDeriv_C, hc1] at h2
    simp only [map_zero, smul_eq_mul, mul_zero, add_zero] at h2
    rw [← C_mul, ← C_add] at h2
    exact (C_injective h2).symm.trans (by ring)
  refine ⟨q.coeff 1, q.coeff 0, hc1, ?_, by linear_combination hA⟩
  rw [hv]
  conv_lhs => rw [hq]
  rw [map_add, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
    RatFunc.algebraMap_eq_C]

/-- **The log step keeps track of `v`** (ADR 0006, T1): `v = c₁·t + c₀` with `c₁′ = 0`. -/
theorem exists_eq_mul_X_add_of_liouville_eq_log [CharZero K] {a : K}
    (hnc : ModelNoNewConstants (C a)) (A : K) {ι : Type} [Fintype ι] (c : ι → K)
    (u : ι → RatFunc K) (v : RatFunc K)
    (h : algebraMap K (RatFunc K) A = ∑ x, algebraMap K (RatFunc K) (c x) *
      (monomialDerivation (φ (C a)) (u x) / u x) + monomialDerivation (φ (C a)) v) :
    ∃ c₁ c₀ : K, c₁′ = 0 ∧
      v = algebraMap K (RatFunc K) c₁ * RatFunc.X + algebraMap K (RatFunc K) c₀ := by
  obtain ⟨c₁, c₀, hc1, hv, -⟩ := exists_liouville_form_log_tracked hnc A c u v h
  exact ⟨c₁, c₀, hc1, hv⟩

/-- **T7, core**: on the logarithmic model, `A = Σ cᵢ·uᵢ′/uᵢ + v′` with
`A ∈ K` has a Liouville form over `K`. -/
theorem exists_liouville_form_log [CharZero K] {a b : K} (hab : a = Differential.logDeriv b)
    (hnc : ModelNoNewConstants (C a)) (A : K) {ι : Type} [Fintype ι] (c : ι → K)
    (hc : ∀ x, (c x)′ = 0) (u : ι → RatFunc K) (v : RatFunc K)
    (h : algebraMap K (RatFunc K) A = ∑ x, algebraMap K (RatFunc K) (c x) *
      (monomialDerivation (φ (C a)) (u x) / u x) + monomialDerivation (φ (C a)) v) :
    ∃ (ι₀ : Type) (_ : Fintype ι₀) (c₀ : ι₀ → K) (_ : ∀ x, (c₀ x)′ = 0)
      (u₀ : ι₀ → K) (v₀ : K), A = ∑ x, c₀ x * Differential.logDeriv (u₀ x) + v₀′ := by
  obtain ⟨c₁, c₀, hc1, -, hA⟩ := exists_liouville_form_log_tracked hnc A c u v h
  refine ⟨Option ι, inferInstance, fun o => o.elim c₁ c, fun o => ?_,
    fun o => o.elim b fun x => (u x).num.leadingCoeff, c₀, ?_⟩
  · cases o
    · exact hc1
    · exact hc _
  · rw [Fintype.sum_option]
    simp only [Option.elim]
    rw [← hab]
    linear_combination hA

/-- **T7: the logarithmic model is Liouville** (Rosenlicht 1972 pp.969–970;
Bronstein SI-I Thm 5.5.1, Case 1a, p.143). -/
theorem isLiouville_model_log [CharZero K] {b : K}
    (hnc : ModelNoNewConstants (C (Differential.logDeriv b))) :
    IsLiouville K (MonomialExt K (C (Differential.logDeriv b))) where
  isLiouville A _ _ c hc u v h := exists_liouville_form_log rfl hnc A c hc u v h

/-- **T8, tracked** (shared core of T8 and the tower descent, ADR 0006): on the exponential model,
if `A = Σ cᵢ·uᵢ′/uᵢ + v′` with `A ∈ K`, then `v = v₀ ∈ K`, and
`A = Σ cᵢ·lcᵢ′/lcᵢ + d·β + v₀′` for some `d` that is a constant when the `cᵢ` are (Rosenlicht 1972
p.970). -/
theorem exists_liouville_form_exp_tracked [CharZero K] {β : K}
    (hnc : ModelNoNewConstants (C β * X)) (A : K) {ι : Type} [Fintype ι] (c : ι → K)
    (u : ι → RatFunc K) (v : RatFunc K)
    (h' : algebraMap K (RatFunc K) A = ∑ x, algebraMap K (RatFunc K) (c x) *
      (monomialDerivation (φ (C β * X)) (u x) / u x) + monomialDerivation (φ (C β * X)) v) :
    ∃ v₀ d : K, v = algebraMap K (RatFunc K) v₀ ∧ ((∀ x, (c x)′ = 0) → d′ = 0) ∧
      A = ∑ x, c x * Differential.logDeriv (u x).num.leadingCoeff + d * β + v₀′ := by
    classical
    have hnorm : ∀ p (hp : Irreducible p), ¬ p ∣ X →
        ¬ p ∣ Differential.implicitDeriv (C β * X) p := fun p hp hpX =>
      not_dvd_implicitDeriv_of_hyperexp β hnc hp hpX
    -- 1. `v = q/tᵏ`
    obtain ⟨q, k, hv⟩ := exists_eq_div_X_pow_of_valuation_le_one fun p hp hpX =>
      valuation_le_one_of_eq hp (hnorm p hp hpX) A c u v h'
    -- 2. the logarithmic part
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
    -- only `p = t` survives: `Δt/t = β`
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
    -- 3. `Δv ∈ K`, so `v ∈ K`
    have hΔv : monomialDerivation (φ (C β * X)) v = algebraMap K (RatFunc K) (A - L - dX * β) := by
      rw [map_sub (algebraMap K (RatFunc K)), ← hsumX, hrest]
      ring
    obtain ⟨v₀, hv₀⟩ := mem_range_of_deriv_mem_range_of_hyperexp β hnc q k
      (by rw [← hv, hΔv]; exact ⟨_, rfl⟩)
    rw [← hv] at hv₀
    have hA : A - L - dX * β = v₀′ := by
      apply FaithfulSMul.algebraMap_injective K (RatFunc K)
      rw [← hΔv, ← hv₀, monomialDerivation_algebraMap]
    have hdX : (∀ x, (c x)′ = 0) → dX′ = 0 := fun hc => by
      simp only [dX]
      split_ifs
      · exact hdc hc X
      · exact Derivation.map_zero _
    exact ⟨v₀, dX, hv₀.symm, hdX, by linear_combination hA⟩

/-- **The exp step keeps track of `v`** (ADR 0006, T0): `v ∈ K`. -/
theorem mem_range_of_liouville_eq_exp [CharZero K] {β : K}
    (hnc : ModelNoNewConstants (C β * X)) (A : K) {ι : Type} [Fintype ι] (c : ι → K)
    (u : ι → RatFunc K) (v : RatFunc K)
    (h' : algebraMap K (RatFunc K) A = ∑ x, algebraMap K (RatFunc K) (c x) *
      (monomialDerivation (φ (C β * X)) (u x) / u x) + monomialDerivation (φ (C β * X)) v) :
    v ∈ (algebraMap K (RatFunc K)).range := by
  obtain ⟨v₀, -, hv, -, -⟩ := exists_liouville_form_exp_tracked hnc A c u v h'
  exact ⟨v₀, hv.symm⟩

/-- **T8, core**: on the exponential model, `A = Σ cᵢ·uᵢ′/uᵢ + v′` with
`A ∈ K` has a Liouville form over `K`. -/
theorem exists_liouville_form_exp [CharZero K] {β b : K} (hβb : β = b′)
    (hnc : ModelNoNewConstants (C β * X)) (A : K) {ι : Type} [Fintype ι] (c : ι → K)
    (hc : ∀ x, (c x)′ = 0) (u : ι → RatFunc K) (v : RatFunc K)
    (h' : algebraMap K (RatFunc K) A = ∑ x, algebraMap K (RatFunc K) (c x) *
      (monomialDerivation (φ (C β * X)) (u x) / u x) + monomialDerivation (φ (C β * X)) v) :
    ∃ (ι₀ : Type) (_ : Fintype ι₀) (c₀ : ι₀ → K) (_ : ∀ x, (c₀ x)′ = 0)
      (u₀ : ι₀ → K) (v₀ : K), A = ∑ x, c₀ x * Differential.logDeriv (u₀ x) + v₀′ := by
    obtain ⟨v₀, dX, -, hdX, hA⟩ := exists_liouville_form_exp_tracked hnc A c u v h'
    refine ⟨ι, inferInstance, c, hc, fun x => (u x).num.leadingCoeff, v₀ + dX * b, ?_⟩
    rw [Derivation.map_add, Derivation.leibniz, hdX hc, smul_zero, add_zero, smul_eq_mul, ← hβb]
    linear_combination hA

/-- **T8: the exponential model is Liouville** (Rosenlicht 1972 p.970;
Bronstein SI-I Thm 5.5.1, Case 1b, p.144). -/
theorem isLiouville_model_exp [CharZero K] {b : K} (hnc : ModelNoNewConstants (C b′ * X)) :
    IsLiouville K (MonomialExt K (C b′ * X)) where
  isLiouville A _ _ c hc u v h := exists_liouville_form_exp rfl hnc A c hc u v h

section H3

variable {E : Type*} [Field E] [Differential E] [Algebra K E] [DifferentialAlgebra K E]

/-- **H3** (Rosenlicht 1972 §5, pp.969–970; Bronstein Thm 5.5.1, Cases 1a–1b,
pp.143–144). -/
theorem isLiouville_of_isElementaryMonomial [CharZero K] (t : E)
    (ht : IsElementaryMonomial K t) (hgen : IntermediateField.adjoin K {t} = ⊤) :
    IsLiouville K E := by
  obtain ⟨⟨htr, hnc⟩, ⟨b, -, htb⟩ | ⟨ht0, b, hb⟩⟩ := ht
  · have ht' : t′ = aeval t (C (Differential.logDeriv b)) := by rw [htb, aeval_C]
    obtain ⟨e, -, he⟩ := exists_monomialExt_equiv t htr hgen ht'
    have := isLiouville_model_log ((noNewConstants_iff_model t htr ht').mp hnc)
    exact isLiouville_of_algEquiv e he
  · have ht' : t′ = aeval t (C b′ * X) := by
      rw [map_mul, aeval_C, aeval_X, ← hb, Differential.logDeriv, div_mul_cancel₀ _ ht0]
    obtain ⟨e, -, he⟩ := exists_monomialExt_equiv t htr hgen ht'
    have := isLiouville_model_exp ((noNewConstants_iff_model t htr ht').mp hnc)
    exact isLiouville_of_algEquiv e he

end H3

end Risch
