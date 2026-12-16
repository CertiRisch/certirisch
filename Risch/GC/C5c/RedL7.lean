import Risch.GC.C5c.RedL5
import Risch.GC.C5b.Steps

/-!
# ADR 0065 C5c-4, L7's remaining steps: `A` is a degree-one place, and values at `A`

* `placeDeg_eq_one_of_surj` (any field): a place whose residue field is reached by constants has degree 1;
* `LamF_sub_value_mem`: at `A` (`x − x_A`, `wᵢ − aᵢ ∈ A`), `Σ uᵢ(x)·wᵢ − Σ uᵢ(x_A)·aᵢ ∈ A`;
* `placeDeg_A`: `deg A = 1`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch Risch.GC Risch.GC.C5 Risch.GC.C5b Risch.GC.K Polynomial IsDedekindDomain

section Gen

variable {F : Type} [Field F] [DecidableEq F] (D : Curve F) [Fact (Irreducible D.toPolyK)]

lemma placeDeg_eq_one_of_surj (v : HeightOneSpectrum (K.OC D))
    (h : ∀ z : K.OC D, ∃ r : F, z - algebraMap F[X] (K.OC D) (Polynomial.C r) ∈ v.asIdeal) :
    placeDeg D (.inl v) = 1 := by
  show Module.finrank F (K.OC D ⧸ v.asIdeal) = 1
  have hsurj : Function.Surjective (Algebra.linearMap F (K.OC D ⧸ v.asIdeal)) := fun y => by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨r, hr⟩ := h z
    refine ⟨r, ?_⟩
    rw [Algebra.linearMap_apply, ← Ideal.Quotient.mk_algebraMap, IsScalarTower.algebraMap_apply F F[X] (K.OC D)]
    exact (Ideal.Quotient.eq.2 hr).symm
  haveI : Nontrivial (K.OC D ⧸ v.asIdeal) := Ideal.Quotient.nontrivial_iff.2 v.isPrime.ne_top
  have hinj : Function.Injective (Algebra.linearMap F (K.OC D ⧸ v.asIdeal)) :=
    (algebraMap F (K.OC D ⧸ v.asIdeal)).injective
  rw [← (LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_self]

end Gen

section ValueA

variable {C : Curve ℚ} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ}

set_option synthInstance.maxHeartbeats 200000 in
/-- **Values at `A`.** `Σ uᵢ(x)·wᵢ ≡ Σ uᵢ(x_A)·aᵢ` modulo `A`. -/
lemma LamF_sub_value_mem (hA : AC.checkAccept C B mc Bi mci δ = true) (v : HeightOneSpectrum (K.OC C))
    {xA : ℚ} {a : List ℚ} (hv : IsPlaceA C B v xA a) (u : Fin C.n → ℚ[X]) (z : K.OC C)
    (hz : (z : FF C) = LamF C B u - algebraMap ℚ[X] (FF C)
      (Polynomial.C (∑ i : Fin C.n, (u i).eval xA * a.getD i 0))) : z ∈ v.asIdeal := by
  classical
  set wO : Fin C.n → K.OC C := fun i => ⟨B.elemR C i, elemR_mem_OC hA i⟩
  set aO : Fin C.n → K.OC C := fun i => algebraMap ℚ[X] (K.OC C) (Polynomial.C (a.getD i 0))
  have hwi : ∀ i, wO i - aO i ∈ v.asIdeal := fun i => hv.2 i _ (by
    simp only [wO, aO, AddSubgroupClass.coe_sub]
    congr 1
    show algebraMap ℚ[X] (FF C) (Polynomial.C _) = _
    rw [IsScalarTower.algebraMap_apply ℚ ℚ[X] (FF C)]
    rfl)
  have hxi : ∀ r : ℚ[X], algebraMap ℚ[X] (K.OC C) r - algebraMap ℚ[X] (K.OC C) (Polynomial.C (r.eval xA)) ∈ v.asIdeal :=
    fun r => by
      obtain ⟨t, ht⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := xA) (p := r)
      rw [← map_sub, ht, map_mul]
      exact v.asIdeal.mul_mem_right _ hv.1
  have hzO : z = ∑ i, algebraMap ℚ[X] (K.OC C) (u i) * wO i -
      algebraMap ℚ[X] (K.OC C) (Polynomial.C (∑ i : Fin C.n, (u i).eval xA * a.getD i 0)) := by
    apply Subtype.ext; rw [hz]; simp [LamF, wO]
  rw [← Ideal.Quotient.eq_zero_iff_mem, hzO, map_sub, map_sum, sub_eq_zero]
  have hterm : ∀ i, Ideal.Quotient.mk v.asIdeal (algebraMap ℚ[X] (K.OC C) (u i) * wO i) =
      Ideal.Quotient.mk v.asIdeal (algebraMap ℚ[X] (K.OC C) (Polynomial.C ((u i).eval xA * a.getD i 0))) := fun i => by
    rw [map_mul, Ideal.Quotient.eq.2 (hxi (u i)), Ideal.Quotient.eq.2 (hwi i), ← map_mul, ← map_mul,
      ← Polynomial.C_mul]
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← map_sum, ← map_sum, ← map_sum]

end ValueA

end Risch.GC.C5c
