import Risch.Monomial.ResidueCriterion

/-!
# IntegratePrimitivePolynomial: the step and the "no" exit (ADR 0005 P10a; Bronstein Thm 5.8.1)

* `ipp_next`: with `lc p = Db + c·Dt` (`c′ = 0`), `q₀ = c/(m+1)·t^{m+1} + b·t^m` lowers the
  degree (IntegratePrimitivePolynomial, p.158).
* `ipp_no`: if LimitedIntegrate(`lc p`, `Dt`) has no solution and `deg p > 0`, `p` has no
  elementary integral over `k(t)` (proof of Thm 5.8.1, (5.12)–(5.13), pp.157–158), through
  `reduced_integral_form` (P5) and a coefficient comparison. `hη₀` excludes `deg v ≥ m + 2`
  (Lemma 5.1.2's argument); `hC` and `hnc` are P5's hypotheses.
* `natDegree_eq_zero_of_isSpecialPoly_prim`, `eq_algebraMap_num_of_isReducedElt_prim`: in the
  primitive case special polynomials are constants (`S = k`, Thm 5.1.1, p.130) and reduced
  elements are polynomials.
-/
namespace Risch.Rde

open Polynomial
open scoped Differential

variable {k : Type*} [Field k] [CharZero k] [Differential k]

local notation "𝒟" η => Differential.implicitDeriv η

theorem ipp_next (η₀ : k) (p : k[X]) (hm : 0 < p.natDegree) (b c : k) (hc : c′ = 0)
    (h : p.leadingCoeff = b′ + c * η₀) :
    (p - (𝒟 (C η₀)) (C (c / (p.natDegree + 1)) * X ^ (p.natDegree + 1) +
      C b * X ^ p.natDegree)).degree < p.natDegree := by
  set m := p.natDegree
  have hm1 : ((m : k) + 1) ≠ 0 := by
    have : (m + 1 : ℕ) ≠ 0 := by omega
    exact_mod_cast this
  have hc' : (c / (m + 1))′ = 0 := by
    have : ((m : k) + 1)′ = 0 := by
      rw [show ((m : k) + 1) = ((m + 1 : ℕ) : k) by push_cast; ring]; exact Risch.deriv_natCast _
    rw [Derivation.leibniz_div, hc, this]; simp
  rw [degree_lt_iff_coeff_zero]
  intro j hj
  rw [coeff_sub, Risch.coeff_implicitDeriv_C]
  simp only [coeff_add, coeff_C_mul_X_pow]
  rcases hj.lt_or_eq with hlt | rfl
  · rw [coeff_eq_zero_of_natDegree_lt hlt]
    by_cases hj1 : j = m + 1
    · subst hj1; simp [hc', show m + 1 + 1 ≠ m by omega]
    · simp [hj1, show j ≠ m by omega, show j + 1 ≠ m by omega]
  · have : p.coeff m = p.leadingCoeff := rfl
    simp only [this, h, ite_true, show m ≠ m + 1 by omega, ite_false, zero_add, add_zero,
      show m + 1 ≠ m by omega]
    field_simp
    ring

local notation "ι" => algebraMap k[X] (RatFunc k)

/-- In the primitive case (`S = k`, Bronstein Thm 5.1.1, p.130) a nonzero special polynomial is a
constant. -/
theorem natDegree_eq_zero_of_isSpecialPoly_prim (η₀ : k) (hnc : ModelNoNewConstants (C η₀))
    {u : k[X]} (hu : u ≠ 0) (hs : IsSpecialPoly (C η₀) u) : u.natDegree = 0 := by
  by_contra h
  have hnu : ¬ IsUnit u := fun hu' => h (natDegree_eq_zero_of_isUnit hu')
  obtain ⟨π, hπ, hπu⟩ := WfDvdMonoid.exists_irreducible_factor hnu hu
  exact not_dvd_implicitDeriv_of_primitive η₀ hnc hπ (hs.of_irreducible_dvd hu hπ hπu)

/-- In the primitive case a reduced element is a polynomial. -/
theorem eq_algebraMap_num_of_isReducedElt_prim (η₀ : k) (hnc : ModelNoNewConstants (C η₀))
    {v : RatFunc k} (hv : IsReducedElt (C η₀) v) : v = ι v.num := by
  have h0 := natDegree_eq_zero_of_isSpecialPoly_prim η₀ hnc v.denom_ne_zero hv
  have h1 : v.denom = 1 := eq_one_of_monic_natDegree_zero (RatFunc.monic_denom v) h0
  conv_lhs => rw [← RatFunc.num_div_denom v, h1, map_one, div_one]

theorem ipp_no (η₀ : k) (hη₀ : ∀ v : k, v′ ≠ η₀) (hC : ConstantsAlgClosed k)
    (hnc : ModelNoNewConstants (C η₀)) (p : k[X]) (hm : 0 < p.natDegree)
    (hli : ¬ ∃ b c : k, c′ = 0 ∧ p.leadingCoeff = b′ + c * η₀) :
    ¬ HasElementaryIntegralAnyConstants (MonomialExt k (C η₀)) (ι p : RatFunc k) := by
  intro hint
  have hred : IsReducedElt (C η₀) (ι p) := by
    unfold IsReducedElt
    rw [RatFunc.denom_algebraMap]
    exact IsSpecialPoly.of_isUnit isUnit_one
  obtain ⟨v, cs, hv, hcs, hf⟩ := reduced_integral_form (C η₀) hnc hC hred hint
  -- the logarithmic part lies in `k`
  have hsum : (cs.map fun cu => RatFunc.C cu.1 *
      (monomialDerivation (ι (C η₀)) (ι cu.2) / ι cu.2)).sum ∈
        (algebraMap k (RatFunc k)).range := by
    refine list_sum_mem ?_
    intro x hx
    obtain ⟨cu, hcu, rfl⟩ := List.mem_map.mp hx
    obtain ⟨-, hu0, hus⟩ := hcs cu hcu
    have hdeg := natDegree_eq_zero_of_isSpecialPoly_prim η₀ hnc hu0 hus
    have e : ι (C (cu.2.coeff 0)) = algebraMap k (RatFunc k) (cu.2.coeff 0) := by
      rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
    rw [eq_C_of_natDegree_eq_zero hdeg, e, monomialDerivation_algebraMap,
      ← RatFunc.algebraMap_eq_C, ← map_div₀, ← map_mul]
    exact ⟨_, rfl⟩
  obtain ⟨L, hL⟩ := hsum
  set q := v.num
  have hvq := eq_algebraMap_num_of_isReducedElt_prim η₀ hnc hv
  have hpq : p = (𝒟 (C η₀)) q + C L := by
    apply IsFractionRing.injective k[X] (RatFunc k)
    rw [hf, ← hL, hvq, monomialDerivation_algebraMap_eq_implicitDeriv, map_add,
      RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
  set m := p.natDegree
  have hco : ∀ j, 1 ≤ j → p.coeff j = (q.coeff j)′ + η₀ * (q.coeff (j + 1) * (j + 1)) := by
    intro j hj
    rw [hpq, coeff_add, coeff_C, ite_eq_right_iff.mpr (fun h => absurd h (by omega)), add_zero,
      coeff_implicitDeriv_C]
  -- `deg q ≤ m + 1`, else `η₀` is a derivative
  have hN : q.natDegree ≤ m + 1 := by
    by_contra hlt
    push Not at hlt
    set N := q.natDegree
    have hqN : q.coeff N ≠ 0 := by
      have : q ≠ 0 := by rintro h; simp [N, h] at hlt
      exact leadingCoeff_ne_zero.mpr this
    have h1 : (q.coeff N)′ = 0 := by
      have := hco N (by omega)
      rwa [coeff_eq_zero_of_natDegree_lt (by omega : m < N),
        coeff_eq_zero_of_natDegree_lt (by omega : N < N + 1), zero_mul, mul_zero, add_zero,
        eq_comm] at this
    have h2 := hco (N - 1) (by omega)
    rw [coeff_eq_zero_of_natDegree_lt (by omega : m < N - 1), show N - 1 + 1 = N by omega] at h2
    have hNk : ((N - 1 : ℕ) : k) + 1 ≠ 0 := by
      have : (N - 1 + 1 : ℕ) ≠ 0 := by omega
      exact_mod_cast this
    have hconst : (q.coeff N * (((N - 1 : ℕ) : k) + 1))′ = 0 := by
      rw [Derivation.leibniz, h1, show (((N - 1 : ℕ) : k) + 1) = ((N - 1 + 1 : ℕ) : k) by
        push_cast; ring, Risch.deriv_natCast]
      simp
    have hden : q.coeff N * (((N - 1 : ℕ) : k) + 1) ≠ 0 := mul_ne_zero hqN hNk
    apply hη₀ (-(q.coeff (N - 1)) / (q.coeff N * (((N - 1 : ℕ) : k) + 1)))
    rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, hconst, Derivation.map_neg]
    simp only [mul_zero, smul_eq_mul, zero_add]
    field_simp
    linear_combination h2
  have hm2 : q.coeff (m + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hm1 : (q.coeff (m + 1))′ = 0 := by
    have := hco (m + 1) (by omega)
    rwa [coeff_eq_zero_of_natDegree_lt (by omega : m < m + 1), hm2, zero_mul, mul_zero,
      add_zero, eq_comm] at this
  apply hli
  refine ⟨q.coeff m, q.coeff (m + 1) * (m + 1), ?_, ?_⟩
  · rw [Derivation.leibniz, hm1, show ((m : k) + 1) = ((m + 1 : ℕ) : k) by push_cast; ring,
      Risch.deriv_natCast]
    simp
  · rw [← coeff_natDegree, hco m hm]
    ring
