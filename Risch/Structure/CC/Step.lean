import Risch.Monomial.Liouville

/-!
# CC_9_3_1: CC-1 (log, exp) and CC-B (ADR 0007, `CC_9_3_1`; signed off 2026-11-10)

The constant-coefficient structure theorem in Rosenlicht's parametric form with rational
coefficients, one monomial step at a time on the model `K(t)` (CC-1), and its base `F(x)` (CC-B).
The tower version is `Risch.Structure.CC.Tower` (CC).

Route: CC-1's hypothesis is the tracked cores' form with `A = 0` and coefficients `−γ`, so `v` has
no pole at a normal `p` (`valuation_le_one_of_eq`). The log part `Σ γₖ·ΔUₖ/Uₖ` is expanded over the
monic irreducible factors with an **explicit** coefficient `d p = Σₖ γₖ·ordₚ(Uₖ)`
(`sum_logDeriv_explicit`; the library's `exists_sum_logDeriv_eq` hides it). At a normal `p`,
`d p = 0` (`eq_zero_of_valuation_sum_le_one`), so `ordₚ(Uₖ) = 0` by ℚ-independence
(`int_eq_zero_of_indep`), so `p` divides neither `num Uₖ` nor `denom Uₖ` (`not_mem_of_ord_eq_zero`).
Then `Uₖ ∈ K` (log) or `Uₖ = λₖ·tᵐᵏ` (exp), and the equation descends by the tracked cores with an
empty family.
-/

namespace Risch.CC

open Polynomial IsDedekindDomain WithZero UniqueFactorizationMonoid
open scoped Differential

section Shared

variable {K : Type*} [Field K]

/-- The monic irreducible factors of the `Uₖ`'s numerators and denominators. -/
noncomputable def facs [DecidableEq K] {s : ℕ} (U : Fin s → RatFunc K) : Finset K[X] :=
  Finset.univ.biUnion fun x =>
    (normalizedFactors (U x).num).toFinset ∪ (normalizedFactors (U x).denom).toFinset

/-- The order of `u` at a monic irreducible `p`. -/
noncomputable def ord [DecidableEq K] (u : RatFunc K) (p : K[X]) : ℤ :=
  ((normalizedFactors u.num).count p : ℤ) - (normalizedFactors u.denom).count p

lemma facs_spec [DecidableEq K] {s : ℕ} (U : Fin s → RatFunc K) :
    ∀ p ∈ facs U, Irreducible p ∧ p.Monic := by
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

/-- **ℚ-independence kills integer relations.** -/
lemma int_eq_zero_of_indep [CharZero K] {s : ℕ} {γ : Fin s → K} (hγ : LinearIndependent ℚ γ)
    (n : Fin s → ℤ) (h : ∑ k, γ k * (n k : K) = 0) : ∀ k, n k = 0 := by
  intro k
  have := Fintype.linearIndependent_iff.mp hγ (fun k => (n k : ℚ)) (by
    rw [← h]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Rat.smul_def, Rat.cast_intCast, mul_comm]) k
  exact_mod_cast this

/-- A monic irreducible `p` of order `0` divides neither the numerator nor the denominator. -/
lemma not_mem_of_ord_eq_zero [DecidableEq K] (u : RatFunc K) {p : K[X]} (hp : Irreducible p)
    (h : ord u p = 0) :
    p ∉ normalizedFactors u.num ∧ p ∉ normalizedFactors u.denom := by
  have hc : (normalizedFactors u.num).count p = (normalizedFactors u.denom).count p := by
    unfold ord at h; omega
  have hcop := RatFunc.isCoprime_num_denom u
  by_contra hne
  have hboth : p ∈ normalizedFactors u.num ∧ p ∈ normalizedFactors u.denom := by
    rcases not_and_or.mp hne with h1 | h1 <;> push Not at h1
    · exact ⟨h1, Multiset.count_pos.mp (hc ▸ Multiset.count_pos.mpr h1)⟩
    · exact ⟨Multiset.count_pos.mp (hc.symm ▸ Multiset.count_pos.mpr h1), h1⟩
  have h1 := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hboth.1
  have h2 := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hboth.2
  exact hp.not_isUnit (hcop.isUnit_of_dvd' h1 h2)


/-- A nonzero polynomial with no normalized factor is a nonzero constant. -/
lemma eq_C_of_normalizedFactors_eq_zero [DecidableEq K] {q : K[X]} (hq : q ≠ 0) (h : normalizedFactors q = 0) :
    ∃ r : K, r ≠ 0 ∧ q = C r := by
  have ha := prod_normalizedFactors hq
  rw [h, Multiset.prod_zero] at ha
  obtain ⟨r, hr, hrq⟩ := Polynomial.isUnit_iff.mp (ha.isUnit isUnit_one)
  exact ⟨r, hr.ne_zero, hrq.symm⟩

/-- **No factor at all**: `u = λ ∈ K*`. -/
lemma eq_algebraMap_of_no_factor [DecidableEq K] {u : RatFunc K} (hu : u ≠ 0)
    (hn : normalizedFactors u.num = 0) (hd : normalizedFactors u.denom = 0) :
    ∃ lam : K, lam ≠ 0 ∧ u = algebraMap K (RatFunc K) lam := by
  obtain ⟨r, hr, hnr⟩ := eq_C_of_normalizedFactors_eq_zero (RatFunc.num_ne_zero hu) hn
  obtain ⟨r', hr', hdr⟩ := eq_C_of_normalizedFactors_eq_zero (RatFunc.denom_ne_zero u) hd
  have hd1 : u.denom = 1 := (RatFunc.monic_denom u).eq_one_of_isUnit
    (by rw [hdr]; exact isUnit_C.mpr (Ne.isUnit hr'))
  refine ⟨r, hr, ?_⟩
  conv_lhs => rw [← RatFunc.num_div_denom u, hd1, hnr]
  rw [map_one, div_one, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

/-- A nonzero polynomial whose normalized factors are all `X` is `r·Xⁿ`. -/
lemma eq_C_mul_X_pow_of_factors [DecidableEq K] {q : K[X]} (hq : q ≠ 0)
    (h : ∀ p ∈ normalizedFactors q, p = X) : ∃ r : K, r ≠ 0 ∧ ∃ n : ℕ, q = C r * X ^ n := by
  have hrep : normalizedFactors q = Multiset.replicate (normalizedFactors q).card X :=
    Multiset.eq_replicate.mpr ⟨rfl, h⟩
  have ha := prod_normalizedFactors hq
  rw [hrep, Multiset.prod_replicate] at ha
  obtain ⟨u, hu⟩ := ha
  obtain ⟨r, hr, hru⟩ := Polynomial.isUnit_iff.mp u.isUnit
  exact ⟨r, hr.ne_zero, _, by rw [← hu, ← hru, mul_comm]⟩

variable [Differential K]

local notation "φ" => algebraMap K[X] (RatFunc K)

/-- **The log part with its coefficients explicit.** -/
lemma sum_logDeriv_explicit [DecidableEq K] (η : K[X]) {s : ℕ} (c : Fin s → K)
    (u : Fin s → RatFunc K) :
    ∑ x, algebraMap K (RatFunc K) (c x) * (monomialDerivation (φ η) (u x) / u x) =
      algebraMap K (RatFunc K) (∑ x, c x * Differential.logDeriv (u x).num.leadingCoeff) +
        ∑ p ∈ facs u, algebraMap K (RatFunc K) (∑ x, c x * (ord (u x) p : K)) *
          (monomialDerivation (φ η) (φ p) / φ p) := by
  have hP0 : ∀ p ∈ facs u, p ≠ 0 := fun p hp => (facs_spec u p hp).1.ne_zero
  have hx : ∀ x, monomialDerivation (φ η) (u x) / u x =
      algebraMap K (RatFunc K) (Differential.logDeriv (u x).num.leadingCoeff) +
        ∑ p ∈ facs u, (((normalizedFactors (u x).num).count p : RatFunc K) -
          (normalizedFactors (u x).denom).count p) * (monomialDerivation (φ η) (φ p) / φ p) :=
    fun x => deriv_div_eq_sum η (u x) (facs u)
      (fun p hp => Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, Finset.mem_union_left _ hp⟩)
      (fun p hp => Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, Finset.mem_union_right _ hp⟩)
      hP0
  simp only [hx, mul_add, Finset.sum_add_distrib, map_sum, map_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [ord, Int.cast_sub, Int.cast_natCast, map_sub, map_natCast]
  ring

/-- `Δλ/λ = logDeriv λ` for `λ ∈ K`. -/
lemma logDeriv_algebraMap (η : K[X]) (lam : K) :
    monomialDerivation (φ η) (algebraMap K (RatFunc K) lam) / algebraMap K (RatFunc K) lam =
      algebraMap K (RatFunc K) (Differential.logDeriv lam) := by
  rw [monomialDerivation_algebraMap, ← map_div₀]
  rfl

/-- **The residue step.** If `Σ γₖ·ΔUₖ/Uₖ − Δv` has no pole at a normal monic irreducible
`p ∈ facs U` (as `Δv` and the `logDeriv` of leading coefficients), then every `ordₚ(Uₖ) = 0`. -/
lemma ord_eq_zero_of_normal [DecidableEq K] [CharZero K] (η : K[X]) {s : ℕ} {γ : Fin s → K}
    (hγ : LinearIndependent ℚ γ) (U : Fin s → RatFunc K) (v : RatFunc K)
    (h : monomialDerivation (φ η) v =
      ∑ k, algebraMap K (RatFunc K) (γ k) * (monomialDerivation (φ η) (U k) / U k))
    {p : K[X]} (hpP : p ∈ facs U) (hn : ¬ p ∣ Differential.implicitDeriv η p)
    (hv : valuationAt (facs_spec U p hpP).1 (monomialDerivation (φ η) v) ≤ 1) :
    ∀ k, ord (U k) p = 0 := by
  have hsum := sum_logDeriv_explicit η γ U
  have hrest : ∑ q ∈ facs U, algebraMap K (RatFunc K) (∑ x, γ x * (ord (U x) q : K)) *
      (monomialDerivation (φ η) (φ q) / φ q) = monomialDerivation (φ η) v -
        algebraMap K (RatFunc K) (∑ x, γ x * Differential.logDeriv (U x).num.leadingCoeff) := by
    rw [h, hsum]; ring
  have hd := eq_zero_of_valuation_sum_le_one η (facs_spec U p hpP).1 (facs_spec U p hpP).2 hn (facs U) (facs_spec U)
    hpP (fun q => ∑ x, γ x * (ord (U x) q : K)) (by
      rw [hrest]
      exact (Valuation.map_sub _ _ _).trans (max_le hv (valuationAt_algebraMap_le_one _ _)))
  exact int_eq_zero_of_indep hγ (fun k => ord (U k) p) hd

/-- **CC-1 (log).** `Dt = a ∈ K`, no new constants. -/
theorem cc_step_log [CharZero K] {a : K} (hnc : ModelNoNewConstants (C a)) {s : ℕ} (γ : Fin s → K)
    (hγ : LinearIndependent ℚ γ) (U : Fin s → RatFunc K)
    (hU : ∀ k, U k ≠ 0) (v : RatFunc K)
    (h : monomialDerivation (algebraMap K[X] (RatFunc K) (C a)) v =
      ∑ k, algebraMap K (RatFunc K) (γ k) *
        (monomialDerivation (algebraMap K[X] (RatFunc K) (C a)) (U k) / U k)) :
    ∃ (lam : Fin s → K) (c₁ v₀ : K),
      (∀ k, lam k ≠ 0 ∧ U k = algebraMap K (RatFunc K) (lam k)) ∧ c₁′ = 0 ∧
      v = algebraMap K (RatFunc K) c₁ * RatFunc.X + algebraMap K (RatFunc K) v₀ ∧
      v₀′ + c₁ * a = ∑ k, γ k * Differential.logDeriv (lam k) := by
  classical
  -- `v` is a polynomial (the tracked cores' step 1, with `A = 0`, coefficients `−γ`)
  have h0 : algebraMap K (RatFunc K) 0 = ∑ x, algebraMap K (RatFunc K) (-γ x) *
      (monomialDerivation (φ (C a)) (U x) / U x) + monomialDerivation (φ (C a)) v := by
    rw [h]; simp [Finset.sum_neg_distrib]
  have hvq := eq_algebraMap_num_of_valuation_le_one fun p hp =>
    valuation_le_one_of_eq hp (not_dvd_implicitDeriv_of_primitive a hnc hp) 0 (fun x => -γ x) U v h0
  have hΔv : monomialDerivation (φ (C a)) v = φ (Differential.implicitDeriv (C a) v.num) := by
    rw [hvq, monomialDerivation_algebraMap_eq_implicitDeriv, ← hvq]
  -- every `Uₖ` has order `0` everywhere, so `Uₖ ∈ K*`
  have hord : ∀ p ∈ facs U, ∀ k, ord (U k) p = 0 := fun p hpP =>
    ord_eq_zero_of_normal (C a) hγ U v h hpP
      (not_dvd_implicitDeriv_of_primitive a hnc (facs_spec U p hpP).1)
      (by rw [hΔv]; exact valuation_algebraMap_le_one _ _)
  have hconst : ∀ k, ∃ lam : K, lam ≠ 0 ∧ U k = algebraMap K (RatFunc K) lam := by
    intro k
    have hmem : ∀ q ∈ normalizedFactors (U k).num ∪ normalizedFactors (U k).denom, False := by
      intro q hq
      have hqP : q ∈ facs U := Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, by
        rcases Multiset.mem_union.mp hq with h' | h'
        · exact Finset.mem_union_left _ (Multiset.mem_toFinset.mpr h')
        · exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr h')⟩
      have := not_mem_of_ord_eq_zero (U k) (facs_spec U q hqP).1 (hord q hqP k)
      rcases Multiset.mem_union.mp hq with h' | h'
      · exact this.1 h'
      · exact this.2 h'
    exact eq_algebraMap_of_no_factor (hU k)
      (Multiset.eq_zero_of_forall_notMem fun q hq => hmem q (Multiset.mem_union.mpr (Or.inl hq)))
      (Multiset.eq_zero_of_forall_notMem fun q hq => hmem q (Multiset.mem_union.mpr (Or.inr hq)))
  choose lam hlam0 hlam using hconst
  -- the equation descends (the tracked core, empty family)
  have hA : algebraMap K (RatFunc K) (∑ k, γ k * Differential.logDeriv (lam k)) =
      ∑ x : Fin 0, algebraMap K (RatFunc K) ((fun _ => 0 : Fin 0 → K) x) *
        (monomialDerivation (φ (C a)) ((fun _ => 0 : Fin 0 → RatFunc K) x) /
          (fun _ => 0 : Fin 0 → RatFunc K) x) + monomialDerivation (φ (C a)) v := by
    rw [Fin.sum_univ_zero, zero_add, h, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hlam k, logDeriv_algebraMap, map_mul]
  obtain ⟨c₁, c₀, hc1, hv, hA'⟩ := exists_liouville_form_log_tracked hnc _ _ _ v hA
  refine ⟨lam, c₁, c₀, fun k => ⟨hlam0 k, hlam k⟩, hc1, hv, ?_⟩
  rw [hA', Fin.sum_univ_zero]
  ring

/-- **Factors only at `t`**: `u = λ·tᵐ`. -/
lemma eq_algebraMap_mul_X_zpow [DecidableEq K] {u : RatFunc K} (hu : u ≠ 0)
    (hn : ∀ p ∈ normalizedFactors u.num, p = X) (hd : ∀ p ∈ normalizedFactors u.denom, p = X) :
    ∃ (lam : K) (i j : ℕ), lam ≠ 0 ∧
      u = algebraMap K (RatFunc K) lam * φ X ^ i / φ X ^ j := by
  obtain ⟨r, hr, i, hnr⟩ := eq_C_mul_X_pow_of_factors (RatFunc.num_ne_zero hu) hn
  obtain ⟨r', hr', j, hdr⟩ := eq_C_mul_X_pow_of_factors (RatFunc.denom_ne_zero u) hd
  refine ⟨r / r', i, j, div_ne_zero hr hr', ?_⟩
  have hX : φ X ≠ 0 := RatFunc.algebraMap_ne_zero X_ne_zero
  conv_lhs => rw [← RatFunc.num_div_denom u, hnr, hdr]
  rw [map_mul, map_mul, map_pow, map_pow, map_div₀, RatFunc.algebraMap_C, RatFunc.algebraMap_C,
    RatFunc.algebraMap_eq_C]
  have hr0 : RatFunc.C r' ≠ (0 : RatFunc K) := by simpa using hr'
  field_simp

/-- `Δ(λ·tⁱ/tʲ)/(λ·tⁱ/tʲ) = λ′/λ + (i − j)·β` at an exp step. -/
lemma logDeriv_mul_X_pow_div (β : K) {lam : K} (hlam : lam ≠ 0) (i j : ℕ) :
    monomialDerivation (φ (C β * X)) (algebraMap K (RatFunc K) lam * φ X ^ i / φ X ^ j) /
        (algebraMap K (RatFunc K) lam * φ X ^ i / φ X ^ j) =
      algebraMap K (RatFunc K) (Differential.logDeriv lam + ((i : ℤ) - j : ℤ) * β) := by
  have hX : φ X ≠ 0 := RatFunc.algebraMap_ne_zero X_ne_zero
  have hl : algebraMap K (RatFunc K) lam ≠ 0 := by simpa using hlam
  rw [Derivation.leibniz_div, Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow,
    monomialDerivation_algebraMap, monomialDerivation_X_of_hyperexp]
  simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_add, Int.cast_sub,
    Int.cast_natCast, RatFunc.algebraMap_C, Differential.logDeriv, map_div₀]
  rw [← RatFunc.algebraMap_eq_C]
  field_simp
  rcases i with _ | i <;> rcases j with _ | j <;> simp [pow_succ] <;> ring

/-- **CC-1 (exp).** `Dt = β·t`, no new constants. -/
theorem cc_step_exp [CharZero K] {β : K} (hnc : ModelNoNewConstants (C β * X)) {s : ℕ} (γ : Fin s → K)
    (hγ : LinearIndependent ℚ γ) (U : Fin s → RatFunc K)
    (hU : ∀ k, U k ≠ 0) (v : RatFunc K)
    (h : monomialDerivation (algebraMap K[X] (RatFunc K) (C β * X)) v =
      ∑ k, algebraMap K (RatFunc K) (γ k) *
        (monomialDerivation (algebraMap K[X] (RatFunc K) (C β * X)) (U k) / U k)) :
    ∃ (lam : Fin s → K) (m : Fin s → ℤ) (v₀ : K),
      (∀ k, lam k ≠ 0 ∧ U k = algebraMap K (RatFunc K) (lam k) * RatFunc.X ^ m k) ∧
      v = algebraMap K (RatFunc K) v₀ ∧
      v₀′ = ∑ k, γ k * Differential.logDeriv (lam k) + (∑ k, γ k * (m k : K)) * β := by
  classical
  have hnorm : ∀ p (hp : Irreducible p), ¬ p ∣ X →
      ¬ p ∣ Differential.implicitDeriv (C β * X) p := fun p hp hpX =>
    not_dvd_implicitDeriv_of_hyperexp β hnc hp hpX
  -- `v = q/tᵏ`
  have h0 : algebraMap K (RatFunc K) 0 = ∑ x, algebraMap K (RatFunc K) (-γ x) *
      (monomialDerivation (φ (C β * X)) (U x) / U x) + monomialDerivation (φ (C β * X)) v := by
    rw [h]; simp [Finset.sum_neg_distrib]
  obtain ⟨q, kq, hv⟩ := exists_eq_div_X_pow_of_valuation_le_one fun p hp hpX =>
    valuation_le_one_of_eq hp (hnorm p hp hpX) 0 (fun x => -γ x) U v h0
  -- every `Uₖ` has order `0` at every `p ≠ t`
  have hpX : ∀ p : K[X], Irreducible p → p.Monic → p ≠ X → ¬ p ∣ X := fun p hp hm hne hdvd =>
    hne (eq_of_monic_of_associated hm monic_X (hp.associated_of_dvd irreducible_X hdvd))
  have hord : ∀ p ∈ facs U, p ≠ X → ∀ k, ord (U k) p = 0 := fun p hpP hne =>
    ord_eq_zero_of_normal (C β * X) hγ U v h hpP
      (hnorm p (facs_spec U p hpP).1 (hpX p (facs_spec U p hpP).1 (facs_spec U p hpP).2 hne)) (by
        rw [hv, monomialDerivation_div_X_pow, map_div₀, map_pow,
          (valuation_algebraMap_eq_one_iff (facs_spec U p hpP).1 X).mpr
            (hpX p (facs_spec U p hpP).1 (facs_spec U p hpP).2 hne), one_pow, div_one]
        exact valuation_algebraMap_le_one _ _)
  have hform : ∀ k, ∃ (lam : K) (i j : ℕ), lam ≠ 0 ∧
      U k = algebraMap K (RatFunc K) lam * φ X ^ i / φ X ^ j := by
    intro k
    have hmem : ∀ q ∈ normalizedFactors (U k).num ∪ normalizedFactors (U k).denom, q = X := by
      intro q hq
      have hqP : q ∈ facs U := Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, by
        rcases Multiset.mem_union.mp hq with h' | h'
        · exact Finset.mem_union_left _ (Multiset.mem_toFinset.mpr h')
        · exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr h')⟩
      by_contra hne
      have := not_mem_of_ord_eq_zero (U k) (facs_spec U q hqP).1 (hord q hqP hne k)
      rcases Multiset.mem_union.mp hq with h' | h'
      · exact this.1 h'
      · exact this.2 h'
    exact eq_algebraMap_mul_X_zpow (hU k)
      (fun q hq => hmem q (Multiset.mem_union.mpr (Or.inl hq)))
      (fun q hq => hmem q (Multiset.mem_union.mpr (Or.inr hq)))
  choose lam i j hlam0 hlam using hform
  -- `Δv ∈ K`, so `v ∈ K`
  set S := ∑ k, γ k * (Differential.logDeriv (lam k) + ((i k : ℤ) - j k : ℤ) * β) with hS
  have hΔv : monomialDerivation (φ (C β * X)) v = algebraMap K (RatFunc K) S := by
    rw [h, hS, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hlam k, logDeriv_mul_X_pow_div β (hlam0 k), map_mul]
  obtain ⟨v₀, hv₀⟩ := mem_range_of_deriv_mem_range_of_hyperexp β hnc q kq
    (by rw [← hv, hΔv]; exact ⟨_, rfl⟩)
  rw [← hv] at hv₀
  have hD : v₀′ = S := by
    apply FaithfulSMul.algebraMap_injective K (RatFunc K)
    rw [← hΔv, ← hv₀, monomialDerivation_algebraMap]
  have hX : φ X ≠ 0 := RatFunc.algebraMap_ne_zero X_ne_zero
  refine ⟨lam, fun k => (i k : ℤ) - j k, v₀, fun k => ⟨hlam0 k, ?_⟩, hv₀.symm, ?_⟩
  · rw [hlam k, zpow_sub₀ (by simpa using hX), zpow_natCast, zpow_natCast, RatFunc.algebraMap_X,
      mul_div_assoc]
  · rw [hD, hS, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

end Shared

/-- **CC-B.** In `F(x)` (`DF = 0`, `Dx = 1`). -/
theorem cc_base {F : Type*} [Field F] [CharZero F] {s : ℕ} (γ : Fin s → F)
    (hγ : LinearIndependent ℚ γ) (U : Fin s → RatFunc F) (hU : ∀ k, U k ≠ 0) (v : RatFunc F)
    (h : letI : Differential F := ⟨0⟩
      monomialDerivation (algebraMap F[X] (RatFunc F) (Polynomial.C 1)) v =
        ∑ k, algebraMap F (RatFunc F) (γ k) *
          (monomialDerivation (algebraMap F[X] (RatFunc F) (Polynomial.C 1)) (U k) / U k)) :
    (∀ k, ∃ c : F, c ≠ 0 ∧ U k = algebraMap F (RatFunc F) c) ∧
      ∃ c : F, v = algebraMap F (RatFunc F) c := by
  letI : Differential F := ⟨0⟩
  have hd0 : ∀ y : F, y′ = 0 := fun _ => rfl
  have hnc : ModelNoNewConstants (Polynomial.C (1 : F)) :=
    modelNoNewConstants_of_primitive (1 : F) (fun y h => one_ne_zero (h.symm.trans (hd0 y)))
  obtain ⟨lam, c₁, v₀, hU', -, hv, hD⟩ :=
    cc_step_log hnc γ hγ U hU v h
  refine ⟨fun k => ⟨lam k, hU' k⟩, v₀, ?_⟩
  have hc1 : c₁ = 0 := by
    have hl : ∀ k, Differential.logDeriv (lam k) = 0 := fun k => by
      simp [Differential.logDeriv, hd0]
    simpa [hd0, hl] using hD
  rw [hv, hc1, map_zero, zero_mul, zero_add]

end Risch.CC
