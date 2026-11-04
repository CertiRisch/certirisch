import Risch.Run.GcdWitSpec
import Risch.Rde.IPP

/-!
# The squarefree-part producer and normality in the primitive case (ADR 0005 P10c, row 1)

* `squarefree_div_gcd_derivative`: `d / gcd(d, d')` is squarefree (any field).
* `isNormalPoly_of_squarefree_prim`: in a primitive extension with no new constants (the model),
  a squarefree polynomial is normal: an irreducible common factor of `s` and `Ds` would be
  special, hence constant.
-/

namespace Risch.Run

open Polynomial Risch.Rde UniqueFactorizationMonoid
open scoped Differential

/-- **The squarefree part is squarefree.** -/
theorem squarefree_div_gcd_derivative {F : Type*} [Field F] [DecidableEq F] (d : F[X])
    (hd : d ≠ 0) {g : F[X]} (hga : Associated g (EuclideanDomain.gcd d (derivative d))) :
    Squarefree (d / g) := by
  have hg0 : g ≠ 0 := fun h => hd (EuclideanDomain.gcd_eq_zero_iff.mp
    ((associated_zero_iff_eq_zero _).mp (h ▸ hga).symm)).1
  have hds : d = g * (d / g) :=
    (EuclideanDomain.mul_div_cancel' hg0 (hga.dvd.trans (EuclideanDomain.gcd_dvd_left _ _))).symm
  have hs0 : d / g ≠ 0 := fun h => hd (by rw [hds, h, mul_zero])
  rw [squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hs0]
  intro π hπ hπ2'
  have hπ2 : π ^ 2 ∣ d / g := by rwa [sq]
  have hsd : d / g ∣ d := ⟨g, by rw [mul_comm]; exact hds⟩
  have hfin : FiniteMultiplicity π d := FiniteMultiplicity.of_not_isUnit hπ.not_isUnit hd
  obtain ⟨e, hde, -⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  set k := multiplicity π d
  have hk : 2 ≤ k := hfin.le_multiplicity_of_pow_dvd (hπ2.trans hsd)
  -- `π^(k-1)` divides `d'`, hence `g`
  have hder : π ^ (k - 1) ∣ derivative d := by
    rw [hde, derivative_mul, derivative_pow]
    have e1 : π ^ k = π ^ (k - 1) * π := by rw [← pow_succ]; congr 1; omega
    exact dvd_add (Dvd.intro (C (k : F) * derivative π * e) (by ring))
      (Dvd.intro (π * derivative e) (by rw [e1]; ring))
  have hpd : π ^ (k - 1) ∣ d := (pow_dvd_pow π (Nat.sub_le k 1)).trans ⟨e, hde⟩
  have hg : π ^ (k - 1) ∣ g := (EuclideanDomain.dvd_gcd hpd hder).trans hga.symm.dvd
  have : π ^ (k + 1) ∣ d := by
    rw [hds, show k + 1 = (k - 1) + 2 by omega, pow_add]
    exact mul_dvd_mul hg hπ2
  exact hfin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self k) this


/-- Every irreducible factor of `d` divides its squarefree part (characteristic 0). -/
theorem dvd_div_gcd_derivative {F : Type*} [Field F] [CharZero F] [DecidableEq F] (d : F[X])
    (hd : d ≠ 0) {g : F[X]} (hga : Associated g (EuclideanDomain.gcd d (derivative d)))
    {π : F[X]} (hπ : Irreducible π) (hπd : π ∣ d) : π ∣ d / g := by
  have hg0 : g ≠ 0 := fun h => hd (EuclideanDomain.gcd_eq_zero_iff.mp
    ((associated_zero_iff_eq_zero _).mp (h ▸ hga).symm)).1
  have hds : d = g * (d / g) :=
    (EuclideanDomain.mul_div_cancel' hg0 (hga.dvd.trans (EuclideanDomain.gcd_dvd_left _ _))).symm
  by_contra hs
  have hfin : FiniteMultiplicity π d := FiniteMultiplicity.of_not_isUnit hπ.not_isUnit hd
  obtain ⟨e, hde, hne⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  set m := multiplicity π d
  have hm : 1 ≤ m := hfin.le_multiplicity_of_pow_dvd (by rwa [pow_one])
  -- `π^m ∣ g` (as `π ∤ s`), so `π^m ∣ d'`
  have hgm : π ^ m ∣ g := hπ.prime.pow_dvd_of_dvd_mul_right m hs (hds ▸ pow_multiplicity_dvd π d)
  have hdm : π ^ m ∣ derivative d := hgm.trans (hga.dvd.trans (EuclideanDomain.gcd_dvd_right _ _))
  rw [hde, derivative_mul, derivative_pow] at hdm
  have e1 : π ^ m = π ^ (m - 1) * π := by rw [← pow_succ]; congr 1; omega
  have hX : π ^ m ∣ π ^ (m - 1) * (C (m : F) * derivative π * e + π * derivative e) := by
    convert hdm using 1; rw [e1]; ring
  rw [e1, mul_dvd_mul_iff_left (pow_ne_zero _ hπ.ne_zero)] at hX
  have h1 : π ∣ C (m : F) * derivative π * e := (dvd_add_left (dvd_mul_right π _)).mp hX
  rcases hπ.prime.dvd_or_dvd h1 with h2 | h2
  · rcases hπ.prime.dvd_or_dvd h2 with h3 | h3
    · exact hπ.not_isUnit (isUnit_of_dvd_unit h3 (isUnit_C.mpr
        (isUnit_iff_ne_zero.mpr (by exact_mod_cast (by omega : m ≠ 0)))))
    · have hdeg : 0 < π.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hπ)
      have hd0 : derivative π ≠ 0 := by
        intro h0; rw [derivative_eq_zero.mp h0] at hdeg; exact lt_irrefl _ hdeg
      have := natDegree_le_of_dvd h3 hd0
      have := natDegree_derivative_lt (p := π) (by omega)
      omega
  · exact hne h2

/-- A divisibility criterion: if every irreducible factor of `d` divides `s`, then
`d ∣ s ^ deg d`. -/
theorem dvd_pow_natDegree_of_forall_dvd {F : Type*} [Field F] [DecidableEq F] {d s : F[X]}
    (hd : d ≠ 0) (hs : s ≠ 0) (h : ∀ π, Irreducible π → π ∣ d → π ∣ s) :
    d ∣ s ^ d.natDegree := by
  rw [dvd_iff_normalizedFactors_le_normalizedFactors hd (pow_ne_zero _ hs), normalizedFactors_pow,
    Multiset.le_iff_count]
  intro a
  rw [Multiset.count_nsmul]
  by_cases ha : a ∈ normalizedFactors d
  · have hirr := irreducible_of_normalized_factor a ha
    -- `count ≤ deg d`
    have hc : Multiset.count a (normalizedFactors d) ≤ d.natDegree := by
      have hrep := Multiset.le_count_iff_replicate_le.mp
        (le_refl (Multiset.count a (normalizedFactors d)))
      have hdvd : a ^ Multiset.count a (normalizedFactors d) ∣ d := by
        have := Multiset.prod_dvd_prod_of_le hrep
        rw [Multiset.prod_replicate] at this
        exact this.trans (prod_normalizedFactors hd).dvd
      have hdeg := natDegree_le_of_dvd hdvd hd
      rw [natDegree_pow] at hdeg
      have : 1 ≤ a.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hirr)
      nlinarith
    -- `a` is a normalized factor of `s`
    obtain ⟨q, hq, hassoc⟩ := exists_mem_normalizedFactors_of_dvd hs hirr
      (h a hirr (dvd_of_mem_normalizedFactors ha))
    have haq : a = q := by
      rw [← normalize_normalized_factor a ha, ← normalize_normalized_factor q hq]
      exact normalize_eq_normalize_iff_associated.mpr hassoc
    subst haq
    have : 1 ≤ Multiset.count a (normalizedFactors s) := Multiset.one_le_count_iff_mem.mpr hq
    nlinarith
  · rw [Multiset.count_eq_zero.mpr ha]; exact Nat.zero_le _

section Prim

variable {k : Type*} [Field k] [CharZero k] [Differential k]

local notation "𝒟" η => Differential.implicitDeriv η

/-- **Squarefree is normal in the primitive case** (no new constants): an irreducible common
factor `π` of `s` and `Ds` divides `Dπ` (as `π ∤ s/π`), so it is special, hence constant. -/
theorem isNormalPoly_of_squarefree_prim (η₀ : k) (hnc : ModelNoNewConstants (C η₀)) {s : k[X]}
    (hs : Squarefree s) : IsNormalPoly (C η₀) s := by
  have hs0 : s ≠ 0 := hs.ne_zero
  refine isCoprime_of_irreducible_dvd (fun h => hs0 h.1) fun π hπ hπs hπD => ?_
  obtain ⟨r, rfl⟩ := hπs
  have hπr : ¬ π ∣ r := fun ⟨r', hr'⟩ => hπ.not_isUnit (hs π (⟨r', by rw [hr']; ring⟩))
  have hD : (𝒟 (C η₀)) (π * r) = (𝒟 (C η₀)) π * r + π * (𝒟 (C η₀)) r := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  rw [hD] at hπD
  have h1 : π ∣ (𝒟 (C η₀)) π * r := (dvd_add_left (dvd_mul_right π _)).mp hπD
  have hsp : IsSpecialPoly (C η₀) π := (hπ.prime.dvd_or_dvd h1).resolve_right hπr
  have hdeg := natDegree_eq_zero_of_isSpecialPoly_prim η₀ hnc hπ.ne_zero hsp
  exact hπ.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr
    (by rw [degree_eq_natDegree hπ.ne_zero, hdeg]; rfl))

end Prim

section Check

variable {K : Type} [Field K] [DecidableEq K]

/-- Exact division of representatives. -/
theorem eq_mul_divR_of_dvd {a b : Poly K} (h : a.toPoly ∣ b.toPoly) :
    b = a * CompPoly.CPolynomial.divR b a := by
  apply CompPoly.CPolynomial.toPoly_injective
  rw [CompPoly.CPolynomial.toPoly_mul, toPoly_divR]
  by_cases h0 : a.toPoly = 0
  · rw [h0] at h ⊢; rw [zero_dvd_iff.mp h, MulZeroClass.zero_mul]
  · exact (EuclideanDomain.mul_div_cancel' h0 h).symm

/-- `polyDM η 1 = 0`. -/
theorem polyDM_one [Differential K] (η : Poly K) : Poly.polyDM η 1 = 0 := by
  have hD : ∀ x : K, (RingHom.id K) x′ = ((RingHom.id K) x)′ := fun _ => rfl
  have := pm_polyDM (RingHom.id K) hD η 1
  rw [pm_one, Derivation.map_one_eq_zero] at this
  exact (pm_eq_zero_iff (RingHom.id K) _).mp this

/-- **The splitting witness passes its check** in the primitive case, given a model `φ` with no
new constants (row 1: `ndWit`'s `se`). -/
theorem splitWit_check [CharZero K] [Differential K] {k : Type*} [Field k] [CharZero k] [Differential k] (φ : K →+* k)
    (hD : ∀ x, φ x′ = (φ x)′) (η₀ : K) (hnc : ModelNoNewConstants (C (φ η₀))) (d : Poly K)
    (hd : d ≠ 0) : (splitWit (CompPoly.CPolynomial.C η₀) d).check (CompPoly.CPolynomial.C η₀) d =
      true := by
  set η : Poly K := CompPoly.CPolynomial.C η₀
  set g := CompPoly.CPolynomial.gcdU d (CompPoly.CPolynomial.derivative d)
  set s := CompPoly.CPolynomial.divR d g
  have hd' : d.toPoly ≠ 0 := (CompPoly.CPolynomial.toPoly_eq_zero_iff d).not.mpr hd
  have hga : Associated g.toPoly (EuclideanDomain.gcd d.toPoly (derivative d.toPoly)) := by
    simp only [g]
    rw [CompPoly.CPolynomial.gcdU_eq, CompPoly.CPolynomial.gcdMonic_toPoly_eq_normalize_gcd,
      CompPoly.CPolynomial.derivative_toPoly]
    exact normalize_associated _
  have hsP : s.toPoly = d.toPoly / g.toPoly := toPoly_divR _ _
  have hsq : Squarefree s.toPoly := hsP ▸ squarefree_div_gcd_derivative _ hd' hga
  have hs0 : s ≠ 0 := fun h => hsq.ne_zero (by rw [h, CompPoly.CPolynomial.toPoly_zero])
  have hs0' : s.toPoly ≠ 0 := hsq.ne_zero
  have hg0 : g.toPoly ≠ 0 := fun h => hd (by
    have := (EuclideanDomain.gcd_eq_zero_iff.mp ((associated_zero_iff_eq_zero _).mp (h ▸ hga).symm)).1
    exact (CompPoly.CPolynomial.toPoly_eq_zero_iff d).mp this)
  have hsd : s.toPoly ∣ d.toPoly := by
    rw [hsP]
    exact ⟨g.toPoly, by
      rw [mul_comm, EuclideanDomain.mul_div_cancel' hg0
        (hga.dvd.trans (EuclideanDomain.gcd_dvd_left _ _))]⟩
  have hdN : d.toPoly ∣ s.toPoly ^ d.natDegree := by
    rw [CompPoly.CPolynomial.natDegree_toPoly]
    exact dvd_pow_natDegree_of_forall_dvd hd' hs0' fun π hπ hπd =>
      hsP ▸ dvd_div_gcd_derivative _ hd' hga hπ hπd
  -- `s` is coprime to `Ds` (normal, through the model)
  have hco : IsCoprime s.toPoly (Poly.polyDM η s).toPoly := by
    rw [← Polynomial.isCoprime_map φ]
    change IsCoprime (pm φ s) (pm φ (Poly.polyDM η s))
    rw [pm_polyDM φ hD, pm_C]
    exact isNormalPoly_of_squarefree_prim (φ η₀) hnc
      ((PerfectField.separable_iff_squarefree.mpr hsq).map.squarefree)
  set G := gcdWit s (Poly.polyDM η s)
  obtain ⟨hGc, hGa⟩ := gcdWit_check s (Poly.polyDM η s)
  have hG1 : G.g = 1 := by
    have hu : IsUnit G.g.toPoly := hGa.isUnit_iff.mpr
      (hco.isUnit_of_dvd' (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _))
    have hm : G.g.toPoly.Monic := by
      rw [Polynomial.Monic, ← CompPoly.CPolynomial.leadingCoeff_toPoly]
      exact gcdWit_monic s _ (Or.inl hs0)
    exact CompPoly.CPolynomial.toPoly_injective (by
      rw [hm.isUnit_iff.mp hu, CompPoly.CPolynomial.toPoly_one])
  simp only [GcdEvX.check, Bool.and_eq_true, decide_eq_true_eq] at hGc
  simp only [splitWit, SplitEvX.check, Bool.and_eq_true]
  have hpow : s.toPoly ^ d.natDegree = (s ^ d.natDegree).toPoly :=
    (CompPoly.CPolynomial.toPoly_pow _ _).symm
  refine ⟨⟨⟨⟨⟨decide_eq_true (one_mul d).symm, decide_eq_true (eq_mul_divR_of_dvd hsd)⟩,
    decide_eq_true (eq_mul_divR_of_dvd (hpow ▸ hdN))⟩, decide_eq_true ?_⟩,
    decide_eq_true (by rw [polyDM_one, MulZeroClass.mul_zero])⟩, decide_eq_true one_ne_zero⟩
  rw [← hG1]; exact hGc.2

end Check

end Risch.Run
