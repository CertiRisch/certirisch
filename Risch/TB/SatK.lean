import Risch.TB.Sat

/-!
# ADR 0055 stage 2b-ii-a′: the root sets of the builder's pieces

A piece over `K` that lifts to a squarefree `a₀` over `K₀` is sent to the root set of `κ(a₀)` in `ℂ`
(`rsK`). On that class (`QK`) the root-set axioms `RSAx` hold (`rsAx`): gcd is intersection, an
exact monic division is difference (squarefree), nonconstant means a root (`ℂ` algebraically
closed), constant means none.
-/

namespace Risch.TB.Sat

open Polynomial CompPoly Risch.TB.BC

local notation "tp" => CPolynomial.toPoly

set_option linter.unusedSectionVars false

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K] [CharZero K]
  (φ : K₀ →+* K) (κ : K₀ →+* ℂ)

/-- The root set of a `K₀`-polynomial after `κ`. -/
noncomputable def rs₀ (a₀ : Poly K₀) : Finset ℂ := ((tp a₀).map κ).roots.toFinset

open Classical in
/-- The root set of a piece over `K` through its `K₀` preimage (empty if there is none). -/
noncomputable def rsK (a : Poly K) : Finset ℂ :=
  if h : ∃ a₀, polyMapF φ a₀ = a then rs₀ κ h.choose else ∅

/-- The class: pieces lifting to a nonzero squarefree polynomial over `K₀`. -/
def QK (a : Poly K) : Prop := ∃ a₀, polyMapF φ a₀ = a ∧ Squarefree (tp a₀) ∧ tp a₀ ≠ 0

variable {φ κ}

theorem rsK_map (a₀ : Poly K₀) : rsK φ κ (polyMapF φ a₀) = rs₀ κ a₀ := by
  have h : ∃ b, polyMapF φ b = polyMapF φ a₀ := ⟨a₀, rfl⟩
  rw [rsK, dif_pos h, polyMapF_inj φ h.choose_spec]

theorem mem_rs₀ {a₀ : Poly K₀} (h0 : tp a₀ ≠ 0) (α : ℂ) :
    α ∈ rs₀ κ a₀ ↔ ((tp a₀).map κ).IsRoot α := by
  rw [rs₀, Multiset.mem_toFinset, mem_roots ((Polynomial.map_ne_zero_iff κ.injective).mpr h0)]

theorem rs₀_eq_empty {a₀ : Poly K₀} (h : (tp a₀).natDegree = 0) : rs₀ κ a₀ = ∅ := by
  rw [rs₀, Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.map_C, roots_C]; rfl

theorem isRoot_gcd_iff {A B : ℂ[X]} (α : ℂ) :
    (EuclideanDomain.gcd A B).IsRoot α ↔ A.IsRoot α ∧ B.IsRoot α := by
  simp only [← dvd_iff_isRoot]
  exact ⟨fun h => ⟨h.trans (EuclideanDomain.gcd_dvd_left _ _), h.trans (EuclideanDomain.gcd_dvd_right _ _)⟩,
    fun ⟨h1, h2⟩ => EuclideanDomain.dvd_gcd h1 h2⟩

theorem map_gcdMonic (a₀ b₀ : Poly K₀) :
    (tp (CPolynomial.gcdMonic a₀ b₀)).map κ =
      normalize (EuclideanDomain.gcd ((tp a₀).map κ) ((tp b₀).map κ)) := by
  rw [CompPoly.CPolynomial.gcdMonic_toPoly_eq_normalize_gcd, ← normalize_map', Polynomial.gcd_map]

theorem rsAx : RSAx (QK φ) (rsK φ κ) where
  gcd a b ha hb hn := by
    obtain ⟨a₀, rfl, ha1, ha2⟩ := ha
    obtain ⟨b₀, rfl, hb1, hb2⟩ := hb
    rw [gcdMonic_polyMapF] at hn ⊢
    have hg0 : tp (CPolynomial.gcdMonic a₀ b₀) ≠ 0 := fun h0 => hn (by
      rw [polyMapF_natDegree, CPolynomial.natDegree_toPoly, h0, natDegree_zero])
    have hdvd : tp (CPolynomial.gcdMonic a₀ b₀) ∣ tp a₀ := by
      rw [CompPoly.CPolynomial.gcdMonic_toPoly_eq_normalize_gcd]
      exact normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left _ _)
    refine ⟨⟨_, rfl, ha1.squarefree_of_dvd hdvd, hg0⟩, ?_⟩
    rw [rsK_map, rsK_map, rsK_map]
    have hA : (tp a₀).map κ ≠ 0 := (Polynomial.map_ne_zero_iff κ.injective).mpr ha2
    have hB : (tp b₀).map κ ≠ 0 := (Polynomial.map_ne_zero_iff κ.injective).mpr hb2
    have hG : EuclideanDomain.gcd ((tp a₀).map κ) ((tp b₀).map κ) ≠ 0 := fun h0 =>
      hA (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
    unfold rs₀
    rw [map_gcdMonic, roots_normalize]
    ext α
    simp only [Finset.mem_inter, Multiset.mem_toFinset]
    rw [mem_roots hG, mem_roots hA, mem_roots hB, isRoot_gcd_iff]
  gcd0 a b ha hb hn := by
    obtain ⟨a₀, rfl, ha1, ha2⟩ := ha
    obtain ⟨b₀, rfl, hb1, hb2⟩ := hb
    rw [gcdMonic_polyMapF, polyMapF_natDegree] at hn
    rw [rsK_map, rsK_map]
    refine Finset.disjoint_left.mpr fun α h1 h2 => ?_
    rw [mem_rs₀ ha2] at h1
    rw [mem_rs₀ hb2] at h2
    have hd : (X - C α) ∣ (tp (CPolynomial.gcdMonic a₀ b₀)).map κ := by
      rw [map_gcdMonic, dvd_normalize_iff]
      exact EuclideanDomain.dvd_gcd (dvd_iff_isRoot.mpr h1) (dvd_iff_isRoot.mpr h2)
    have hne : (tp (CPolynomial.gcdMonic a₀ b₀)).map κ ≠ 0 := by
      rw [map_gcdMonic]
      exact fun h0 => (Polynomial.map_ne_zero_iff κ.injective).mpr ha2
        (EuclideanDomain.gcd_eq_zero_iff.mp (normalize_eq_zero.mp h0)).1
    have := natDegree_le_of_dvd hd hne
    rw [natDegree_X_sub_C, natDegree_map_eq_of_injective κ.injective, ← CPolynomial.natDegree_toPoly,
      hn] at this
    omega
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
    rw [← polyMapF_div, rsK_map, rsK_map, rsK_map]
    have hq : tp (a₀ / g₀) = tp a₀ / tp g₀ := Risch.Poly.toPoly_div' a₀ g₀
    have he : tp a₀ = tp g₀ * tp (a₀ / g₀) := by
      rw [hq]; exact (EuclideanDomain.mul_div_cancel' hm₀.ne_zero hd₀).symm
    have hq0 : tp (a₀ / g₀) ≠ 0 := fun h0 => ha2 (by rw [he, h0, mul_zero])
    refine ⟨Or.inl ⟨_, rfl, ha1.squarefree_of_dvd ⟨tp g₀, by rw [he, mul_comm]⟩, hq0⟩, ?_⟩
    ext α
    rw [Finset.mem_sdiff, mem_rs₀ hq0, mem_rs₀ ha2, mem_rs₀ hg2, he, Polynomial.map_mul, IsRoot.def,
      IsRoot.def, IsRoot.def, eval_mul, mul_eq_zero]
    have hsep : ((tp a₀).map κ).Separable :=
      (PerfectField.separable_iff_squarefree.mpr ha1).map
    rw [he, Polynomial.map_mul] at hsep
    constructor
    · intro h1
      refine ⟨Or.inr h1, fun h2 => ?_⟩
      have h3 : (X - C α) ^ 2 ∣ (tp g₀).map κ * (tp (a₀ / g₀)).map κ := by
        rw [pow_two]; exact mul_dvd_mul (dvd_iff_isRoot.mpr h2) (dvd_iff_isRoot.mpr h1)
      exact not_isUnit_X_sub_C α (hsep.squarefree (X - C α) (by rw [← pow_two]; exact h3))
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h1 h2
      · exact h1
  ne a ha hn := by
    obtain ⟨a₀, rfl, -, ha2⟩ := ha
    rw [rsK_map]
    rw [polyMapF_natDegree] at hn
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root ((tp a₀).map κ) (by
      rw [degree_eq_natDegree ((Polynomial.map_ne_zero_iff κ.injective).mpr ha2),
        natDegree_map_eq_of_injective κ.injective, ← CPolynomial.natDegree_toPoly]
      exact_mod_cast hn)
    exact ⟨α, (mem_rs₀ ha2 α).mpr hα⟩
  zero a hn := by
    unfold rsK
    split_ifs with h
    · have hs := h.choose_spec
      rw [← hs, polyMapF_natDegree] at hn
      exact rs₀_eq_empty (by rwa [CPolynomial.natDegree_toPoly] at hn)
    · rfl

end Risch.TB.Sat
