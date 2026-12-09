import Risch.AlgC.M4.P2.Norm
import Risch.AlgC.M4.P2.Bridge

/-!
# ADR 0062 P2, I6 and I9: the base point and H8 (§2.22)

* **I6** `isPlaceAt_of_base`: a checked witness with `deg μ = 1` names a place `v_A` with `IsPlaceAt C v_A x_A y_A`
  at `(x_A, y_A) = ratPtK w`, and `κ(v_A) = K` (`finrank_of_base`).
* `charpolyAt_base`: there `charpolyAt` of `x`, `y` is `T − x_A`, `T − y_A`.
* **I9** `ne_dA_of_norms`: if the computed norms are not both `(T − x_A)ᵈ`, `(T − y_A)ᵈ`, then `E ≠ d·v_A`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P2

open Polynomial Risch.GC.K Risch.G5.K CompPoly IsDedekindDomain
open Risch.GC (Curve OrderBasis MaxCert lget Mults pXK pCK)
open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}
variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}

/-- In `K[t]/(μ)` with `μ` monic of degree 1, `a` is the constant `a(r)`, `r` the root. -/
lemma ev_linear {μ : Poly K} (hμ : (CPolynomial.toPoly μ).Monic) (h1 : μ.natDegree = 1) (a : Poly K) :
    ev μ a = algebraMap K (Kμ μ) ((CPolynomial.toPoly a).eval (-(μ.coeff 0) / μ.coeff 1)) := by
  have hd : (CPolynomial.toPoly μ).natDegree = 1 := by rw [CPolynomial.toPoly_natDegree]; exact h1
  have hc1 : μ.coeff 1 = 1 := by
    rw [CPolynomial.coeff_toPoly, ← hd]; exact hμ.leadingCoeff
  have hμe := hμ.eq_X_add_C hd
  set r : K := -(μ.coeff 0) / μ.coeff 1
  have hr : CPolynomial.toPoly μ = X - Polynomial.C r := by
    rw [hμe]
    simp only [r, hc1, div_one, CPolynomial.coeff_toPoly, map_neg, sub_neg_eq_add]
  rw [ev_apply, AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, AdjoinRoot.mk_eq_mk, hr]
  exact X_sub_C_dvd_sub_C_eval

lemma mk_algebraMap_C (v : HeightOneSpectrum (OC C)) (q : K) :
    Ideal.Quotient.mk v.asIdeal (algebraMap (Polynomial K) (OC C) (Polynomial.C q)) =
      algebraMap K (OC C ⧸ v.asIdeal) q := by
  rw [IsScalarTower.algebraMap_apply K (OC C) (OC C ⧸ v.asIdeal), Ideal.Quotient.algebraMap_eq,
    IsScalarTower.algebraMap_apply K K[X] (OC C), Polynomial.algebraMap_eq]

/-- The residue equivalence at a witness with `deg μ = 1`: `κ(v) = K`, with `x ↦ x_A`, `y ↦ y_A`. -/
theorem base_facts (hmax : BasisFacts C B mc) {π : Poly K} {w : PlaceWK K W}
    (h : checkPlaceK S C B π w = true) (h1 : w.μ.natDegree = 1) {v : HeightOneSpectrum (OC C)}
    (hv : PlaceIs C w v.asIdeal) :
    M4.IsPlaceAt C v (ratPtK w).1 (ratPtK w).2 ∧ Module.finrank K (OC C ⧸ v.asIdeal) = 1 := by
  have pc : PlaceCheck S C B π w := placeCheck_of h
  have : Fact (Irreducible (CPolynomial.toPoly w.μ)) := ⟨S.sound _ _ pc.μIrr⟩
  have hμ : (CPolynomial.toPoly w.μ).Monic := monic_of_lc pc.μlc
  obtain ⟨e, hx, hy⟩ := exists_resEquiv hmax h hv
  have hmk : ∀ (z : OC C) (q : K), e (Ideal.Quotient.mk v.asIdeal z) = algebraMap K (Kμ w.μ) q →
      z - algebraMap (Polynomial K) (OC C) (Polynomial.C q) ∈ v.asIdeal := by
    intro z q hz
    rw [← Ideal.Quotient.eq]
    apply e.injective
    rw [hz, mk_algebraMap_C, AlgEquiv.commutes]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have := hmk (M4.xOC C) (ratPtK w).1 (hx.trans ((ev_linear hμ h1 w.α).trans (by
      simp only [ratPtK, CPolynomial.eval_toPoly])))
    rwa [M4.xOC, ← map_sub] at this
  · exact hmk (yOC C) (ratPtK w).2 (hy.trans ((ev_linear hμ h1 (lget w.ys 0)).trans (by
      simp only [ratPtK, CPolynomial.eval_toPoly])))
  · rw [e.toLinearEquiv.finrank_eq]
    have := (AdjoinRoot.powerBasis' hμ).finrank
    rw [AdjoinRoot.powerBasis'_dim, CPolynomial.toPoly_natDegree, h1] at this
    exact this

/-- At a rational place `v` with `IsPlaceAt C v a b`, `charpolyAt` of `x`, `y` is `T − a`, `T − b`. -/
theorem charpolyAt_rat {v : HeightOneSpectrum (OC C)} {a b : K} (hv : M4.IsPlaceAt C v a b)
    (hf : Module.finrank K (OC C ⧸ v.asIdeal) = 1) :
    M4.charpolyAt C v (M4.xOC C) = X - Polynomial.C a ∧ M4.charpolyAt C v (yOC C) = X - Polynomial.C b := by
  have hrd : ∀ (z : OC C) (q : K), z - algebraMap (Polynomial K) (OC C) (Polynomial.C q) ∈ v.asIdeal →
      M4.charpolyAt C v z = X - Polynomial.C q := by
    intro z q hz
    have hq : Ideal.Quotient.mk v.asIdeal z = algebraMap K (OC C ⧸ v.asIdeal) q := by
      rw [← mk_algebraMap_C]; exact Ideal.Quotient.eq.2 hz
    rw [M4.charpolyAt, hq, minpoly.eq_X_sub_C, hf, natDegree_X_sub_C, Nat.div_one, pow_one]
  refine ⟨hrd _ _ ?_, hrd _ _ hv.2⟩
  have := hv.1
  rwa [map_sub] at this

open Classical in
/-- `normCoord` of `d·v` is `charpolyAt v c ^ d`. -/
lemma normCoord_single (v : HeightOneSpectrum (OC C)) (d : ℕ) (c : OC C) :
    M4.normCoord C (d • Finsupp.single (.inl v : Place C) 1) c = M4.charpolyAt C v c ^ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [M4.normCoord]
  rw [M4.normCoord]
  have hs : (d • Finsupp.single (.inl v : Place C) (1 : ℤ)).support.preimage Sum.inl Sum.inl_injective.injOn =
      {v} := by
    ext u
    simp only [Finset.mem_preimage, Finsupp.mem_support_iff, Finsupp.smul_apply, Finset.mem_singleton]
    constructor
    · intro h
      by_contra hu
      exact h (by rw [Finsupp.single_apply, ite_eq_right (fun e => hu (Sum.inl_injective e).symm)]; simp)
    · rintro rfl; simp; omega
  rw [hs, Finset.prod_singleton]
  simp

/-- **I9.** If the computed norms are not both pure powers at `A`, then `E ≠ d·v_A`. -/
theorem ne_dA_of_norms {v : HeightOneSpectrum (OC C)} {a b : K} (hv : M4.IsPlaceAt C v a b)
    (hf : Module.finrank K (OC C ⧸ v.asIdeal) = 1) (E : Place C →₀ ℤ) (d : ℕ) (uX uY : Poly K)
    (hX : CPolynomial.toPoly uX = M4.normCoord C E (M4.xOC C)) (hY : CPolynomial.toPoly uY = M4.normCoord C E (yOC C))
    (h : (uX != (pXK - pCK a) ^ d || uY != (pXK - pCK b) ^ d) = true) :
    E ≠ d • Finsupp.single (.inl v) 1 := by
  rintro rfl
  obtain ⟨cx, cy⟩ := charpolyAt_rat hv hf
  rw [normCoord_single, cx] at hX
  rw [normCoord_single, cy] at hY
  have ex : uX = (pXK - pCK a) ^ d := CPolynomial.toPoly_injective (by
    rw [hX, CPolynomial.toPoly_pow, CPolynomial.toPoly_sub, pXK, CPolynomial.X_toPoly, pCK, CPolynomial.C_toPoly])
  have ey : uY = (pXK - pCK b) ^ d := CPolynomial.toPoly_injective (by
    rw [hY, CPolynomial.toPoly_pow, CPolynomial.toPoly_sub, pXK, CPolynomial.X_toPoly, pCK, CPolynomial.C_toPoly])
  simp [ex, ey] at h

end Risch.AlgC.M4.P2
