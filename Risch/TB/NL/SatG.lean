import Risch.TB.SatK
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-!
# ADR 0063 step 2: root sets as irreducible factors, over any extension

`SatK`'s `rsK` takes a piece's roots in `ℂ` (level-0 pieces). For pieces at higher levels the model's
base field is not algebraically closed, so a piece's "points" are the normalized irreducible factors
of its image under `ψ : F₀ →+* E` (`rsG`). The root-set axioms `RSAx` hold on squarefree pieces
lifting from `F₀` (`rsAxG`), with any field `E` of characteristic `0`.
-/

namespace Risch.TB.NL

open Polynomial CompPoly Risch.TB.BC Risch.TB.Sat UniqueFactorizationMonoid

local notation "tp" => CPolynomial.toPoly

set_option linter.unusedSectionVars false

variable {F₀ F E : Type} [Field F₀] [DecidableEq F₀] [CharZero F₀] [Field F] [DecidableEq F]
  [CharZero F] [Field E] [DecidableEq E] [CharZero E] (φ : F₀ →+* F) (ψ : F₀ →+* E)

/-- The irreducible factors of a polynomial over `F₀`, after `ψ`. -/
noncomputable def rsG₀ (a₀ : Poly F₀) : Finset E[X] := (normalizedFactors ((tp a₀).map ψ)).toFinset

open Classical in
/-- A piece's points through its `F₀` preimage (empty if there is none). -/
noncomputable def rsG (a : Poly F) : Finset E[X] :=
  if h : ∃ a₀, polyMapF φ a₀ = a then rsG₀ ψ h.choose else ∅

/-- The class: pieces lifting to a nonzero squarefree polynomial over `F₀`. -/
def QG (a : Poly F) : Prop := ∃ a₀, polyMapF φ a₀ = a ∧ Squarefree (tp a₀) ∧ tp a₀ ≠ 0

variable {φ ψ}

theorem rsG_map (a₀ : Poly F₀) : rsG φ ψ (polyMapF φ a₀) = rsG₀ ψ a₀ := by
  have h : ∃ b, polyMapF φ b = polyMapF φ a₀ := ⟨a₀, rfl⟩
  rw [rsG, dif_pos h, polyMapF_inj φ h.choose_spec]

/-- Membership: a normalized irreducible factor is a monic irreducible divisor. -/
theorem mem_rsG₀ {a₀ : Poly F₀} (h0 : tp a₀ ≠ 0) (q : E[X]) :
    q ∈ rsG₀ ψ a₀ ↔ Irreducible q ∧ normalize q = q ∧ q ∣ (tp a₀).map ψ := by
  have hA : (tp a₀).map ψ ≠ 0 := (Polynomial.map_ne_zero_iff ψ.injective).mpr h0
  rw [rsG₀, Multiset.mem_toFinset]
  constructor
  · intro hq
    exact ⟨irreducible_of_normalized_factor q hq, normalize_normalized_factor q hq,
      dvd_of_mem_normalizedFactors hq⟩
  · rintro ⟨hi, hn, hd⟩
    obtain ⟨q', hq', hass⟩ := exists_mem_normalizedFactors_of_dvd hA hi hd
    have : q = q' := by
      rw [← hn, ← normalize_normalized_factor q' hq']
      exact normalize_eq_normalize_iff_associated.mpr hass
    rwa [this]

theorem rsG₀_eq_empty {a₀ : Poly F₀} (h : (tp a₀).natDegree = 0) : rsG₀ ψ a₀ = ∅ := by
  rw [rsG₀, Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.map_C]
  by_cases hc : ψ ((tp a₀).coeff 0) = 0
  · rw [hc, C_0, normalizedFactors_zero]; rfl
  · rw [normalizedFactors_of_isUnit (isUnit_C.mpr (IsUnit.mk0 _ hc))]; rfl

theorem map_gcdMonicG (a₀ b₀ : Poly F₀) :
    (tp (CPolynomial.gcdMonic a₀ b₀)).map ψ =
      normalize (EuclideanDomain.gcd ((tp a₀).map ψ) ((tp b₀).map ψ)) := by
  rw [CompPoly.CPolynomial.gcdMonic_toPoly_eq_normalize_gcd, ← normalize_map', Polynomial.gcd_map]

theorem rsAxG : RSAx (QG φ) (rsG φ ψ) where
  gcd a b ha hb hn := by
    obtain ⟨a₀, rfl, ha1, ha2⟩ := ha
    obtain ⟨b₀, rfl, hb1, hb2⟩ := hb
    rw [gcdMonic_polyMapF] at hn ⊢
    have hg0 : tp (CPolynomial.gcdMonic a₀ b₀) ≠ 0 := fun h => hn (by
      rw [polyMapF_natDegree, CPolynomial.natDegree_toPoly, h, natDegree_zero])
    have hdvd : tp (CPolynomial.gcdMonic a₀ b₀) ∣ tp a₀ := by
      rw [CompPoly.CPolynomial.gcdMonic_toPoly_eq_normalize_gcd]
      exact normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left _ _)
    refine ⟨⟨_, rfl, ha1.squarefree_of_dvd hdvd, hg0⟩, ?_⟩
    rw [rsG_map, rsG_map, rsG_map]
    ext q
    rw [Finset.mem_inter, mem_rsG₀ hg0, mem_rsG₀ ha2, mem_rsG₀ hb2, map_gcdMonicG, dvd_normalize_iff]
    constructor
    · rintro ⟨hi, hn, hd⟩
      exact ⟨⟨hi, hn, hd.trans (EuclideanDomain.gcd_dvd_left _ _)⟩,
        ⟨hi, hn, hd.trans (EuclideanDomain.gcd_dvd_right _ _)⟩⟩
    · rintro ⟨⟨hi, hn, h1⟩, ⟨-, -, h2⟩⟩
      exact ⟨hi, hn, EuclideanDomain.dvd_gcd h1 h2⟩
  gcd0 a b ha hb hn := by
    obtain ⟨a₀, rfl, ha1, ha2⟩ := ha
    obtain ⟨b₀, rfl, hb1, hb2⟩ := hb
    rw [gcdMonic_polyMapF, polyMapF_natDegree] at hn
    rw [rsG_map, rsG_map]
    refine Finset.disjoint_left.mpr fun q h1 h2 => ?_
    rw [mem_rsG₀ ha2] at h1
    rw [mem_rsG₀ hb2] at h2
    have hd : q ∣ (tp (CPolynomial.gcdMonic a₀ b₀)).map ψ := by
      rw [map_gcdMonicG, dvd_normalize_iff]
      exact EuclideanDomain.dvd_gcd h1.2.2 h2.2.2
    have hne : (tp (CPolynomial.gcdMonic a₀ b₀)).map ψ ≠ 0 := by
      rw [map_gcdMonicG]
      exact fun h0 => (Polynomial.map_ne_zero_iff ψ.injective).mpr ha2
        (EuclideanDomain.gcd_eq_zero_iff.mp (normalize_eq_zero.mp h0)).1
    have h3 := natDegree_le_of_dvd hd hne
    rw [natDegree_map_eq_of_injective ψ.injective, ← CPolynomial.natDegree_toPoly, hn] at h3
    exact h1.1.not_isUnit (isUnit_iff_degree_eq_zero.mpr (by
      rw [degree_eq_natDegree h1.1.ne_zero]; exact_mod_cast Nat.le_zero.mp h3))
  div a g ha hg hm hd := by
    obtain ⟨a₀, rfl, ha1, ha2⟩ := ha
    obtain ⟨g₀, rfl, -, hg2⟩ := hg
    rw [polyMapF_toPoly] at hm
    rw [polyMapF_toPoly, polyMapF_toPoly] at hd
    have hm₀ : (tp g₀).Monic := by
      have := hm.leadingCoeff
      rw [Polynomial.leadingCoeff_map] at this
      exact φ.injective (by rw [this, map_one])
    have hd₀ : tp g₀ ∣ tp a₀ := (Polynomial.map_dvd_map φ φ.injective hm₀).mp hd
    rw [← polyMapF_div, rsG_map, rsG_map, rsG_map]
    have hq : tp (a₀ / g₀) = tp a₀ / tp g₀ := Risch.Poly.toPoly_div' a₀ g₀
    have he : tp a₀ = tp g₀ * tp (a₀ / g₀) := by
      rw [hq]; exact (EuclideanDomain.mul_div_cancel' hm₀.ne_zero hd₀).symm
    have hq0 : tp (a₀ / g₀) ≠ 0 := fun h0 => ha2 (by rw [he, h0, mul_zero])
    refine ⟨Or.inl ⟨_, rfl, ha1.squarefree_of_dvd ⟨tp g₀, by rw [he, mul_comm]⟩, hq0⟩, ?_⟩
    have hsq : Squarefree ((tp g₀).map ψ * (tp (a₀ / g₀)).map ψ) := by
      rw [← Polynomial.map_mul, ← he]
      exact ((PerfectField.separable_iff_squarefree.mpr ha1).map).squarefree
    ext q
    rw [Finset.mem_sdiff, mem_rsG₀ hq0, mem_rsG₀ ha2, mem_rsG₀ hg2, he, Polynomial.map_mul]
    constructor
    · rintro ⟨hi, hn, h1⟩
      refine ⟨⟨hi, hn, dvd_mul_of_dvd_right h1 _⟩, fun hh => ?_⟩
      exact hi.not_isUnit (hsq q (mul_dvd_mul hh.2.2 h1))
    · rintro ⟨⟨hi, hn, h1⟩, h2⟩
      refine ⟨hi, hn, ?_⟩
      rcases (hi.prime.dvd_or_dvd h1) with h3 | h3
      · exact absurd ⟨hi, hn, h3⟩ h2
      · exact h3
  ne a ha hn := by
    obtain ⟨a₀, rfl, -, ha2⟩ := ha
    rw [rsG_map]
    rw [polyMapF_natDegree] at hn
    have hA : (tp a₀).map ψ ≠ 0 := (Polynomial.map_ne_zero_iff ψ.injective).mpr ha2
    have hnu : ¬ IsUnit ((tp a₀).map ψ) := by
      rw [Polynomial.isUnit_iff_degree_eq_zero, degree_eq_natDegree hA,
        natDegree_map_eq_of_injective ψ.injective, ← CPolynomial.natDegree_toPoly]
      exact_mod_cast hn
    obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero
      (mt (normalizedFactors_eq_zero_iff hA).mp hnu)
    exact ⟨q, Multiset.mem_toFinset.mpr hq⟩
  zero a hn := by
    unfold rsG
    split_ifs with h
    · apply rsG₀_eq_empty
      rw [← CPolynomial.natDegree_toPoly, ← polyMapF_natDegree (φ := φ), h.choose_spec]; exact hn
    · rfl

end Risch.TB.NL
