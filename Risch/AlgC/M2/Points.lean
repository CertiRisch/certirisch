import Risch.G5.K.RedCard
import Risch.G5.K.RedDefs

/-!
# ADR 0058 part A, S3: points over places (for bridges B2, B3)

On a superelliptic curve over `K`, with `τ : K →+* L` into an algebraically closed field:
* `pt_place_unique`: a point lies over at most one finite place (`pt_ker_eq`: the place is the kernel of
  evaluation at any of its points, `evPtσ`; every element of `OC` has coordinates, `coOC_specK`);
* `pt_exists_over`: every finite place has a point over it (the residue field is finite over `K`,
  Zariski's lemma, so it embeds in `L` over `τ`, `IsAlgClosed.lift`).
-/

/-!
# ADR 0058 part A S3, bridges B2/B3 (unsigned helpers): points over finite places

On a superelliptic curve over `K`, with an embedding `τ : K →+* L` into an algebraically closed field:
* `pt_place_unique`: a point lies over at most one finite place;
* `pt_exists_over`: every finite place has an `L`-point over it.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open Polynomial Risch.GC Risch.GC.K CompPoly IsDedekindDomain Risch.G5.K

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)

/-- At a point over `v`, `v`'s prime is the kernel of evaluation at the point. -/
theorem pt_ker_eq (hf : Risch.GC.K.superF C = some f)
    (gw : GoodWK K) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) {L : Type*} [Field L] [CharZero L] (τ : K →+* L)
    (v : HeightOneSpectrum (Risch.GC.K.OC C)) (ξ η : L)
    (hP : OverPlσ τ C f (.inl v) (some (ξ, η))) :
    v.asIdeal = RingHom.ker (evPtσ C f hf gw hgw τ ξ η hP.1) := by
  refine v.isMaximal.eq_of_le (RingHom.ker_ne_top _) fun z hz => ?_
  rw [RingHom.mem_ker, evPt_inRσ C f hf gw hgw τ ξ η hP.1 z _ (coOC_specK C hf gw hgw z)]
  refine hP.2 (z : FF C) _ (coOC_specK C hf gw hgw z) ?_
  show v.valuation (FF C) (algebraMap (Risch.GC.K.OC C) (FF C) z) < 1
  rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]
  exact hz

/-- **(ii) Points determine places.** -/
theorem pt_place_unique (hf : Risch.GC.K.superF C = some f)
    (gw : GoodWK K) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) {L : Type*} [Field L] [CharZero L] (τ : K →+* L)
    (v v' : HeightOneSpectrum (Risch.GC.K.OC C)) (ξ η : L)
    (hP : OverPlσ τ C f (.inl v) (some (ξ, η))) (hP' : OverPlσ τ C f (.inl v') (some (ξ, η))) :
    v = v' :=
  HeightOneSpectrum.ext ((pt_ker_eq C f hf gw hgw τ v ξ η hP).trans
    (pt_ker_eq C f hf gw hgw τ v' ξ η hP').symm)

/-- `z = Σ bₖ yᵏ` in `OC C`. -/
lemma pt_sum_of_inRK (g : Risch.GC.K.OC C) (c : Fin C.n → K[X]) (hg : InRK C (g : FF C) c) :
    g = ∑ k : Fin C.n, algebraMap K[X] (Risch.GC.K.OC C) (c k) * Risch.GC.K.yOC C ^ (k : ℕ) := by
  apply Subtype.ext
  rw [hg]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← IsScalarTower.algebraMap_apply]; rfl

set_option synthInstance.maxHeartbeats 200000 in
/-- **(i) A point over every finite place.** -/
theorem pt_exists_over (hf : Risch.GC.K.superF C = some f) {L : Type*} [Field L] [IsAlgClosed L] [CharZero L] (τ : K →+* L)
    (v : HeightOneSpectrum (Risch.GC.K.OC C)) :
    ∃ ξ η : L, OverPlσ τ C f (.inl v) (some (ξ, η)) := by
  let _ : Algebra K L := τ.toAlgebra
  let _ : Field (Risch.GC.K.OC C ⧸ v.asIdeal) := Ideal.Quotient.field _
  have : Algebra.FiniteType K (Risch.GC.K.OC C) :=
    Algebra.FiniteType.trans (S := K[X]) inferInstance inferInstance
  have : Algebra.FiniteType K (Risch.GC.K.OC C ⧸ v.asIdeal) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K v.asIdeal)
      (Ideal.Quotient.mkₐ_surjective K v.asIdeal)
  have := finite_of_finite_type_of_isJacobsonRing K (Risch.GC.K.OC C ⧸ v.asIdeal)
  set ψ := IsAlgClosed.lift (R := K) (S := Risch.GC.K.OC C ⧸ v.asIdeal) (M := L)
  set φ : Risch.GC.K.OC C →+* L := ψ.toRingHom.comp (Ideal.Quotient.mk v.asIdeal)
  have hK : ∀ a : K, φ (algebraMap K (Risch.GC.K.OC C) a) = τ a := fun a => ψ.commutes a
  set ξ := φ (algebraMap K[X] (Risch.GC.K.OC C) X)
  set η := φ (Risch.GC.K.yOC C)
  have hpoly : ∀ q : K[X], φ (algebraMap K[X] (Risch.GC.K.OC C) q) = q.eval₂ τ ξ := by
    have : φ.comp (algebraMap K[X] (Risch.GC.K.OC C)) = eval₂RingHom τ ξ := by
      refine Polynomial.ringHom_ext (fun a => ?_) ?_
      · rw [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C, ← hK a,
          IsScalarTower.algebraMap_apply K K[X] (Risch.GC.K.OC C), Polynomial.algebraMap_apply,
          Algebra.algebraMap_self_apply]
      · rw [RingHom.comp_apply, coe_eval₂RingHom, eval₂_X]
    exact fun q => RingHom.congr_fun this q
  have hon : η ^ C.n = (CPolynomial.toPoly f).eval₂ τ ξ := by
    have h := congrArg φ (yOC_rootK C)
    rw [toPoly_of_superFK C hf, map_sub, map_pow, aeval_X, aeval_C, map_sub, map_pow, map_zero,
      hpoly, sub_eq_zero] at h
    exact h
  refine ⟨ξ, η, hon, fun z b hz hval => ?_⟩
  set g : Risch.GC.K.OC C := ⟨z, mem_OC_of_inRK C hz⟩
  have hgv : g ∈ v.asIdeal := by
    rw [← HeightOneSpectrum.intValuation_lt_one_iff_mem, ← HeightOneSpectrum.valuation_of_algebraMap
      (K := FF C)]
    exact hval
  have h0 : φ g = 0 := by
    show ψ (Ideal.Quotient.mk v.asIdeal g) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hgv, map_zero]
  rw [pt_sum_of_inRK C g b hz, map_sum φ] at h0
  rw [← h0, evKσ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, hpoly]

end Risch.AlgC.M2
