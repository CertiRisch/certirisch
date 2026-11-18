import Risch.G5.PsiReg

/-!
# ADR 0038 P4, part 4: `OC C ≅ ℚ[x][Y]/(Yⁿ − f)` and evaluation at points

By P3a the map `ℚ[x][Y]/(Yⁿ − f) → OC C`, `Y ↦ y`, is onto, and it is injective because
`1, y, …, y^{n−1}` are independent over `ℚ(x)` (`ocEquiv`). So every point `(a, b)` of
`bⁿ = f(a)` in a field `L` gives a ring hom `OC C → L`, `x ↦ a`, `y ↦ b` (`evPt`).
-/

namespace Risch.G5

open Risch.GC Polynomial IsDedekindDomain CompPoly

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

lemma yOC_root : aeval (yOC C) C.toPoly = 0 := by
  apply Subtype.ext
  rw [Polynomial.aeval_subalgebra_coe]
  exact aeval_yF_toPoly C

/-- `ℚ[x][Y]/(Yⁿ − f) → OC C`, `Y ↦ y`. -/
noncomputable def ocHom : AdjoinRoot C.toPoly →+* OC C :=
  AdjoinRoot.lift (algebraMap ℚ[X] (OC C)) (yOC C) (by rw [← aeval_def]; exact yOC_root C)

lemma ocHom_root : ocHom C (AdjoinRoot.root _) = yOC C := AdjoinRoot.lift_root _

lemma ocHom_of (a : ℚ[X]) : ocHom C (AdjoinRoot.of _ a) = algebraMap ℚ[X] (OC C) a :=
  AdjoinRoot.lift_of _


lemma ocHom_surjective (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) : Function.Surjective (ocHom C) := by
  intro z
  obtain ⟨b, hb⟩ := inR_of_regular C f hf gw hgw (z : FF C) (fun v => by
    show v.valuation (FF C) (algebraMap (OC C) (FF C) z) ≤ 1
    exact HeightOneSpectrum.valuation_le_one v z)
  refine ⟨∑ j : Fin C.n, AdjoinRoot.of _ (b j) * AdjoinRoot.root _ ^ (j : ℕ), ?_⟩
  apply Subtype.ext
  rw [map_sum, hb]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, ocHom_of, ocHom_root]
  push_cast
  rw [← IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) (FF C)]
  rfl

lemma ocHom_injective (f : PQ) (hf : superF C = some f) : Function.Injective (ocHom C) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective a
  have hmon := toPoly_monic C
  have hdeg : C.toPoly.natDegree = C.n := by
    rw [toPoly_of_superF C hf, natDegree_X_pow_sub_C]
  set g := C.toPoly
  have hmk : AdjoinRoot.mk g P = AdjoinRoot.mk g (P %ₘ g) := by
    rw [AdjoinRoot.mk_eq_mk]
    exact ⟨P /ₘ g, by have := modByMonic_add_div P g; linear_combination -this⟩
  rw [hmk] at ha ⊢
  set Q := P %ₘ g
  have hQdeg : Q.natDegree < C.n := by
    have := natDegree_modByMonic_lt P hmon (fun h => by
      have := congrArg natDegree h; rw [hdeg, natDegree_one] at this
      have := two_le_n_of_superF hf; omega)
    rwa [hdeg] at this
  -- `Σ Q_j(x) yʲ = 0` in `FF C`
  have h1 : ocHom C (AdjoinRoot.mk g Q) = aeval (yOC C) Q := by
    rw [ocHom, AdjoinRoot.lift_mk, aeval_def]
  rw [h1] at ha
  have h2 : (aeval (yF C) Q : FF C) = 0 := by
    have := congrArg Subtype.val ha
    rwa [Polynomial.aeval_subalgebra_coe] at this
  rw [aeval_eq_sum_range' hQdeg] at h2
  -- the power basis is independent
  have hdim : (pbY C).dim = C.n := by
    rw [AdjoinRoot.powerBasis_dim, Curve.toPolyK, natDegree_map_eq_of_injective
      (IsFractionRing.injective ℚ[X] (RatFunc ℚ)), hdeg]
  have hli := (pbY C).basis.linearIndependent
  rw [Fintype.linearIndependent_iff] at hli
  have hzero := hli (fun i => algebraMap ℚ[X] (RatFunc ℚ) (Q.coeff i)) (by
    rw [← h2]
    simp only [PowerBasis.coe_basis]
    rw [Fin.sum_univ_eq_sum_range (fun i => algebraMap ℚ[X] (RatFunc ℚ) (Q.coeff i) •
      (pbY C).gen ^ i) (pbY C).dim, hdim]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pbY_gen, Algebra.smul_def, Algebra.smul_def, ← IsScalarTower.algebraMap_apply])
  have hQ0 : Q = 0 := by
    refine Polynomial.ext fun i => ?_
    by_cases hi : i < C.n
    · have := hzero ⟨i, by rw [hdim]; exact hi⟩
      rw [coeff_zero]
      exact (map_eq_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).1 this
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_zero]
  rw [hQ0, map_zero]


/-- **`OC C ≅ ℚ[x][Y]/(Yⁿ − f)`** (P3a). -/
noncomputable def ocEquiv (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) : AdjoinRoot C.toPoly ≃+* OC C :=
  RingEquiv.ofBijective (ocHom C) ⟨ocHom_injective C f hf, ocHom_surjective C f hf gw hgw⟩

/-- **Evaluation at a point** `(a, b)`, `bⁿ = f(a)`, of a field `L`. -/
noncomputable def evPt (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) {L : Type*} [Field L] [CharZero L]
    (a b : L) (hab : b ^ C.n = aeval a (CPolynomial.toPoly f)) : OC C →+* L :=
  (AdjoinRoot.lift (Polynomial.eval₂RingHom (algebraMap ℚ L) a) b (by
    rw [toPoly_of_superF C hf, eval₂_sub, eval₂_X_pow, eval₂_C, coe_eval₂RingHom, ← aeval_def, hab,
      sub_self])).comp (ocEquiv C f hf gw hgw).symm.toRingHom

lemma evPt_yOC (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) {L : Type*} [Field L] [CharZero L]
    (a b : L) (hab : b ^ C.n = aeval a (CPolynomial.toPoly f)) :
    evPt C f hf gw hgw a b hab (yOC C) = b := by
  have : (ocEquiv C f hf gw hgw).symm (yOC C) = AdjoinRoot.root _ := by
    rw [RingEquiv.symm_apply_eq]; exact (ocHom_root C).symm
  simp only [evPt, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, this,
    AdjoinRoot.lift_root]

lemma evPt_algebraMap (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) {L : Type*} [Field L] [CharZero L]
    (a b : L) (hab : b ^ C.n = aeval a (CPolynomial.toPoly f)) (q : ℚ[X]) :
    evPt C f hf gw hgw a b hab (algebraMap ℚ[X] (OC C) q) = aeval a q := by
  have : (ocEquiv C f hf gw hgw).symm (algebraMap ℚ[X] (OC C) q) = AdjoinRoot.of _ q := by
    rw [RingEquiv.symm_apply_eq]; exact (ocHom_of C q).symm
  simp only [evPt, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, this,
    AdjoinRoot.lift_of, coe_eval₂RingHom, aeval_def]

end Risch.G5
