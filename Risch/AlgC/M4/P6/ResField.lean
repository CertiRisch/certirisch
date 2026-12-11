import Risch.G5.K.PlaceWit
import Risch.AlgC.M4.Normality

/-!
# ADR 0062 P6 (§2.27, A): the residue field of a finite place of P

Milestone 3's K0-H13 `exists_resFieldK` and K0-H5 `ringHom_ext_OCK` on class P: `OC C = K[x][y]` by `normal_main`
(in place of the Kummer integral basis), and the image of `y` is integral over `K` through `K[x̄]` (in place of
`yⁿ = f`). Characteristic `0` (`normal_main`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial Risch.GC Risch.GC.K Risch.G5.K CompPoly IsDedekindDomain IntermediateField

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

section ResField

variable (C : Curve K) [Fact (Irreducible C.toPolyK)]

lemma aeval_yOC : aeval (yOC C) C.toPoly = 0 := by
  apply Subtype.ext
  have h := Polynomial.aeval_algHom_apply (OC C).val (yOC C) C.toPoly
  show (OC C).val (aeval (yOC C) C.toPoly) = (OC C).val 0
  rw [← h, map_zero]
  exact Risch.G5.K.aeval_yF_toPolyK (C := C)

/-- Every element of `OC` is `Σ bₖ(x)·yᵏ` on class P (`normal_main`). -/
lemma exists_sum_OC_P (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (g : OC C) :
    ∃ b : Fin C.n → K[X], g = ∑ k : Fin C.n, algebraMap K[X] (OC C) (b k) * yOC C ^ (k : ℕ) := by
  obtain ⟨b, hb⟩ := Risch.AlgC.M4.normal_main C hsm g
  refine ⟨b, ?_⟩
  apply Subtype.ext
  rw [hb]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF C)]
  rfl

set_option synthInstance.maxHeartbeats 200000 in
/-- **`ringHom_ext_OCK` on P.** -/
theorem ringHom_ext_OC_P (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    {R : Type*} [CommRing R] {g₁ g₂ : OC C →+* R}
    (h₁ : ∀ a : Polynomial K, g₁ (algebraMap (Polynomial K) (OC C) a) = g₂ (algebraMap (Polynomial K) (OC C) a))
    (h₂ : g₁ (yOC C) = g₂ (yOC C)) : g₁ = g₂ := by
  refine RingHom.ext fun z => ?_
  obtain ⟨b, rfl⟩ := exists_sum_OC_P C hsm z
  rw [map_sum g₁, map_sum g₂]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul g₁, map_mul g₂, map_pow g₁, map_pow g₂, h₁, h₂]

end ResField

set_option synthInstance.maxHeartbeats 200000 in
/-- **K0-H13 on P.** The residue field of a finite place, with a `K`-linear surjection. -/
theorem exists_resField_P (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (π : Poly K) (hπm : (CPolynomial.toPoly π).Monic)
    (v : IsDedekindDomain.HeightOneSpectrum (OC C))
    (hv : v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π})) :
    ∃ μ : Poly K, (CPolynomial.toPoly μ).Monic ∧ Irreducible (CPolynomial.toPoly μ) ∧
      ∃ φ : OC C →+* Kμ μ, Function.Surjective φ ∧ RingHom.ker φ = v.asIdeal ∧
        ∀ a : K, φ (algebraMap (Polynomial K) (OC C) (Polynomial.C a)) = algebraMap K (Kμ μ) a := by
  classical
  have := v.isMaximal
  let _ := Ideal.Quotient.field v.asIdeal
  set q : OC C →ₐ[K] (OC C ⧸ v.asIdeal) := Ideal.Quotient.mkₐ K v.asIdeal
  set ψ : K[X] →ₐ[K] (OC C ⧸ v.asIdeal) := q.comp (IsScalarTower.toAlgHom K K[X] (OC C))
  set xb : (OC C ⧸ v.asIdeal) := ψ X
  set yb : (OC C ⧸ v.asIdeal) := q (yOC C)
  have hψ : ∀ a : K[X], ψ a = aeval xb a := by
    intro a
    have : ψ = aeval xb := Polynomial.algHom_ext (by simp [xb])
    rw [this]
  have hψq : ∀ a : K[X], ψ a = q (algebraMap K[X] (OC C) a) := fun a => rfl
  have hπmem : algebraMap K[X] (OC C) (CPolynomial.toPoly π) ∈ v.asIdeal := by
    have h := (Ideal.liesOver_iff _ _).1 hv
    have : CPolynomial.toPoly π ∈ Ideal.under K[X] v.asIdeal := by
      rw [← h]; exact Ideal.subset_span rfl
    exact this
  have hxint : IsIntegral K xb := by
    refine ⟨CPolynomial.toPoly π, hπm, ?_⟩
    rw [← aeval_def, ← hψ, hψq]
    exact (Ideal.Quotient.eq_zero_iff_mem).2 hπmem
  have hyint : IsIntegral K yb := by
    set A0 := Algebra.adjoin K ({xb} : Set (OC C ⧸ v.asIdeal)) with hA0
    have : Algebra.IsIntegral K A0 := Algebra.IsIntegral.adjoin (by
      intro x hx; rw [Set.mem_singleton_iff.1 hx]; exact hxint)
    have hmemA : ∀ a : K[X], ψ a ∈ A0 := fun a => by
      rw [hψ]; exact Polynomial.aeval_mem_adjoin_singleton K xb
    let ψ' : K[X] →+* A0 :=
      { toFun := fun a => ⟨ψ a, hmemA a⟩
        map_one' := by ext; simp
        map_mul' := fun a b => by ext; simp
        map_zero' := by ext; simp
        map_add' := fun a b => by ext; simp }
    refine isIntegral_trans (A := A0) yb ⟨C.toPoly.map ψ', ?_, ?_⟩
    · exact (Risch.GC.K.toPoly_monic C).map ψ'
    · have hc : (algebraMap A0 (OC C ⧸ v.asIdeal)).comp ψ' =
          (Ideal.Quotient.mk v.asIdeal).comp (algebraMap K[X] (OC C)) := RingHom.ext fun a => rfl
      rw [eval₂_map, hc, show yb = Ideal.Quotient.mk v.asIdeal (yOC C) from rfl, ← Polynomial.hom_eval₂,
        ← aeval_def, aeval_yOC C, map_zero]
  have hymem : yb ∈ Algebra.adjoin K ({xb, yb} : Set (OC C ⧸ v.asIdeal)) :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hxmem : ∀ a : K[X], ψ a ∈ Algebra.adjoin K ({xb, yb} : Set (OC C ⧸ v.asIdeal)) := fun a => by
    rw [hψ]
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
      (Polynomial.aeval_mem_adjoin_singleton K xb)
  have htop : Algebra.adjoin K ({xb, yb} : Set (OC C ⧸ v.asIdeal)) = ⊤ := by
    refine eq_top_iff.2 fun k _ => ?_
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective k
    obtain ⟨b, rfl⟩ := exists_sum_OC_P C hsm g
    have : Ideal.Quotient.mk v.asIdeal
        (∑ k : Fin C.n, algebraMap K[X] (OC C) (b k) * yOC C ^ (k : ℕ)) =
        ∑ k : Fin C.n, ψ (b k) * yb ^ (k : ℕ) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_pow, hψq]; rfl
    rw [this]
    exact Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ (hxmem _) (Subalgebra.pow_mem _ hymem _)
  have hfin : Module.Finite K (OC C ⧸ v.asIdeal) := by
    have h1 := Algebra.finite_adjoin_of_finite_of_isIntegral (R := K)
      (s := ({xb, yb} : Set (OC C ⧸ v.asIdeal))) (Set.toFinite _) (by
        intro x hx
        rcases hx with h | h
        · rw [h]; exact hxint
        · rw [Set.mem_singleton_iff.1 h]; exact hyint)
    refine Module.Finite.of_surjective
      (Algebra.adjoin K ({xb, yb} : Set (OC C ⧸ v.asIdeal))).val.toLinearMap ?_
    intro k
    have : k ∈ Algebra.adjoin K ({xb, yb} : Set (OC C ⧸ v.asIdeal)) := by rw [htop]; trivial
    exact ⟨⟨k, this⟩, rfl⟩
  have := hfin
  obtain ⟨μ, hμm, hirr, ⟨e⟩⟩ := exists_kmu_equivK (K := K) (OC C ⧸ v.asIdeal)
  refine ⟨μ, hμm, hirr, (e.symm.toRingEquiv.toRingHom).comp (Ideal.Quotient.mk v.asIdeal),
    e.symm.surjective.comp Ideal.Quotient.mk_surjective, ?_, fun a => ?_⟩
  · rw [RingHom.ker_comp_of_injective _ e.symm.injective, Ideal.mk_ker]
  · show e.symm (Ideal.Quotient.mk v.asIdeal (algebraMap K[X] (OC C) (Polynomial.C a))) = _
    rw [← AlgEquiv.commutes e.symm a]
    congr 1

end Risch.AlgC.M4.P6
