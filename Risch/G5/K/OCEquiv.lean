import Risch.G5.K.PsiReg

/-!
# ADR 0038 P4, part 4: `Risch.GC.K.OC C ≅ K[x][Y]/(Yⁿ − f)` and evaluation at points

By P3a the map `K[x][Y]/(Yⁿ − f) → Risch.GC.K.OC C`, `Y ↦ y`, is onto, and it is injective because
`1, y, …, y^{n−1}` are independent over `K(x)` (`ocEquivK`). So every point `(a, b)` of
`bⁿ = f(a)` in a field `L` gives a ring hom `Risch.GC.K.OC C → L`, `x ↦ a`, `y ↦ b` (`evPt`).

Over `K` (K0-3 step 3): `evPtσ` takes the coefficient map `τ : K →+* L` explicitly for ℚ's `aeval`
(D-3: `eval₂ τ`, no `K`-algebra instance on `L`); `evPtσ_yOC`, `evPtσ_algebraMap` hold for every `τ`.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open Polynomial IsDedekindDomain CompPoly

variable (C : Curve K) [Fact (Irreducible C.toPolyK)]

lemma yOC_rootK : aeval (Risch.GC.K.yOC C) C.toPoly = 0 := by
  apply Subtype.ext
  rw [Polynomial.aeval_subalgebra_coe]
  exact aeval_yF_toPolyK C

/-- `K[x][Y]/(Yⁿ − f) → Risch.GC.K.OC C`, `Y ↦ y`. -/
noncomputable def ocHomK : AdjoinRoot C.toPoly →+* Risch.GC.K.OC C :=
  AdjoinRoot.lift (algebraMap K[X] (Risch.GC.K.OC C)) (Risch.GC.K.yOC C) (by rw [← aeval_def]; exact yOC_rootK C)

lemma ocHom_rootK : ocHomK C (AdjoinRoot.root _) = Risch.GC.K.yOC C := AdjoinRoot.lift_root _

lemma ocHom_ofK (a : K[X]) : ocHomK C (AdjoinRoot.of _ a) = algebraMap K[X] (Risch.GC.K.OC C) a :=
  AdjoinRoot.lift_of _


lemma ocHom_surjectiveK (f : (Poly K)) (hf : Risch.GC.K.superF C = some f) (gw : (GoodWK K))
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) : Function.Surjective (ocHomK C) := by
  intro z
  obtain ⟨b, hb⟩ := inR_of_regularK C f hf gw hgw (z : FF C) (fun v => by
    show v.valuation (FF C) (algebraMap (Risch.GC.K.OC C) (FF C) z) ≤ 1
    exact HeightOneSpectrum.valuation_le_one v z)
  refine ⟨∑ j : Fin C.n, AdjoinRoot.of _ (b j) * AdjoinRoot.root _ ^ (j : ℕ), ?_⟩
  apply Subtype.ext
  rw [map_sum, hb]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, ocHom_ofK, ocHom_rootK]
  push_cast
  rw [← IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF C)]
  rfl

lemma ocHom_injectiveK (f : (Poly K)) (hf : Risch.GC.K.superF C = some f) : Function.Injective (ocHomK C) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective a
  have hmon := Risch.GC.K.toPoly_monic C
  have hdeg : C.toPoly.natDegree = C.n := by
    rw [toPoly_of_superFK C hf, natDegree_X_pow_sub_C]
  set g := C.toPoly
  have hmk : AdjoinRoot.mk g P = AdjoinRoot.mk g (P %ₘ g) := by
    rw [AdjoinRoot.mk_eq_mk]
    exact ⟨P /ₘ g, by have := modByMonic_add_div P g; linear_combination -this⟩
  rw [hmk] at ha ⊢
  set Q := P %ₘ g
  have hQdeg : Q.natDegree < C.n := by
    have := natDegree_modByMonic_lt P hmon (fun h => by
      have := congrArg natDegree h; rw [hdeg, natDegree_one] at this
      have := two_le_n_of_superFK hf; omega)
    rwa [hdeg] at this
  -- `Σ Q_j(x) yʲ = 0` in `FF C`
  have h1 : ocHomK C (AdjoinRoot.mk g Q) = aeval (Risch.GC.K.yOC C) Q := by
    rw [ocHomK, AdjoinRoot.lift_mk, aeval_def]
  rw [h1] at ha
  have h2 : (aeval (yF C) Q : FF C) = 0 := by
    have := congrArg Subtype.val ha
    rwa [Polynomial.aeval_subalgebra_coe] at this
  rw [aeval_eq_sum_range' hQdeg] at h2
  -- the power basis is independent
  have hdim : (pbY C).dim = C.n := by
    rw [AdjoinRoot.powerBasis_dim, Curve.toPolyK, natDegree_map_eq_of_injective
      (IsFractionRing.injective K[X] (RatFunc K)), hdeg]
  have hli := (pbY C).basis.linearIndependent
  rw [Fintype.linearIndependent_iff] at hli
  have hzero := hli (fun i => algebraMap K[X] (RatFunc K) (Q.coeff i)) (by
    rw [← h2]
    simp only [PowerBasis.coe_basis]
    rw [Fin.sum_univ_eq_sum_range (fun i => algebraMap K[X] (RatFunc K) (Q.coeff i) •
      (pbY C).gen ^ i) (pbY C).dim, hdim]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pbY_genK C, Algebra.smul_def, Algebra.smul_def, ← IsScalarTower.algebraMap_apply])
  have hQ0 : Q = 0 := by
    refine Polynomial.ext fun i => ?_
    by_cases hi : i < C.n
    · have := hzero ⟨i, by rw [hdim]; exact hi⟩
      rw [coeff_zero]
      exact (map_eq_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).1 this
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_zero]
  rw [hQ0, map_zero]


/-- **`Risch.GC.K.OC C ≅ K[x][Y]/(Yⁿ − f)`** (P3a). -/
noncomputable def ocEquivK (f : (Poly K)) (hf : Risch.GC.K.superF C = some f) (gw : (GoodWK K))
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) : AdjoinRoot C.toPoly ≃+* Risch.GC.K.OC C :=
  RingEquiv.ofBijective (ocHomK C) ⟨ocHom_injectiveK C f hf, ocHom_surjectiveK C f hf gw hgw⟩

/-- **Evaluation at a point** `(a, b)`, `bⁿ = f(a)`, of a field `L`; coefficients through `τ`. -/
noncomputable def evPtσ (f : (Poly K)) (hf : Risch.GC.K.superF C = some f) (gw : (GoodWK K))
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) {L : Type*} [Field L] [CharZero L]
    (τ : K →+* L) (a b : L) (hab : b ^ C.n = (CPolynomial.toPoly f).eval₂ τ a) :
    Risch.GC.K.OC C →+* L :=
  (AdjoinRoot.lift (Polynomial.eval₂RingHom τ a) b (by
    rw [toPoly_of_superFK C hf, eval₂_sub, eval₂_X_pow, eval₂_C, coe_eval₂RingHom, hab,
      sub_self])).comp (ocEquivK C f hf gw hgw).symm.toRingHom

lemma evPtσ_yOC (f : (Poly K)) (hf : Risch.GC.K.superF C = some f) (gw : (GoodWK K))
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) {L : Type*} [Field L] [CharZero L]
    (τ : K →+* L) (a b : L) (hab : b ^ C.n = (CPolynomial.toPoly f).eval₂ τ a) :
    evPtσ C f hf gw hgw τ a b hab (Risch.GC.K.yOC C) = b := by
  have : (ocEquivK C f hf gw hgw).symm (Risch.GC.K.yOC C) = AdjoinRoot.root _ := by
    rw [RingEquiv.symm_apply_eq]; exact (ocHom_rootK C).symm
  simp only [evPtσ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, this,
    AdjoinRoot.lift_root]

lemma evPtσ_algebraMap (f : (Poly K)) (hf : Risch.GC.K.superF C = some f) (gw : (GoodWK K))
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) {L : Type*} [Field L] [CharZero L]
    (τ : K →+* L) (a b : L) (hab : b ^ C.n = (CPolynomial.toPoly f).eval₂ τ a) (q : K[X]) :
    evPtσ C f hf gw hgw τ a b hab (algebraMap K[X] (Risch.GC.K.OC C) q) = q.eval₂ τ a := by
  have : (ocEquivK C f hf gw hgw).symm (algebraMap K[X] (Risch.GC.K.OC C) q) = AdjoinRoot.of _ q := by
    rw [RingEquiv.symm_apply_eq]; exact (ocHom_ofK C q).symm
  simp only [evPtσ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, this,
    AdjoinRoot.lift_of, coe_eval₂RingHom]

end Risch.G5.K
