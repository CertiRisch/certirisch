import Risch.GC.C5c.RedL7
import Risch.GC.C6.C5c.SDVR
import Risch.GC.C6.C5b.Defs
import Risch.GC.C6.C5c.RedL5
import Risch.GC.C6.C5b.Steps

/-!
# ADR 0065 C5c-4, L7's remaining steps: `A` is a degree-one place, and values at `A`

* `placeDeg_eq_one_of_surj` (any field): a place whose residue field is reached by constants has degree 1;
* `LamF_sub_value_mem`: at `A` (`x − x_A`, `wᵢ − aᵢ ∈ A`), `Σ uᵢ(x)·wᵢ − Σ uᵢ(x_A)·aᵢ ∈ A`;
* `placeDeg_A`: `deg A = 1`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c.OverK

open Risch.GC.C6 Risch.GC.C5b.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open CompPoly Risch Risch.GC Risch.GC.K Polynomial IsDedekindDomain

section ValueA

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}

set_option synthInstance.maxHeartbeats 200000 in
/-- **Values at `A`.** `Σ uᵢ(x)·wᵢ ≡ Σ uᵢ(x_A)·aᵢ` modulo `A`. -/
lemma LamF_sub_value_mem (hA : AC.checkAccept C B mc Bi mci δ = true) (v : HeightOneSpectrum (Risch.GC.K.OC C))
    {xA : K} {a : List K} (hv : IsPlaceAK C B v xA a) (u : Fin C.n → K[X]) (z : Risch.GC.K.OC C)
    (hz : (z : FF C) = LamF C B u - algebraMap K[X] (FF C)
      (Polynomial.C (∑ i : Fin C.n, (u i).eval xA * a.getD i 0))) : z ∈ v.asIdeal := by
  classical
  set wO : Fin C.n → Risch.GC.K.OC C := fun i => ⟨B.elemR C i, elemR_mem_OC hA i⟩
  set aO : Fin C.n → Risch.GC.K.OC C := fun i => algebraMap K[X] (Risch.GC.K.OC C) (Polynomial.C (a.getD i 0))
  have hwi : ∀ i, wO i - aO i ∈ v.asIdeal := fun i => by
    refine hv.2 i (wO i - aO i) ?_
    have e : ((aO i : Risch.GC.K.OC C) : FF C) = algebraMap K (FF C) (a.getD i 0) :=
      (IsScalarTower.algebraMap_apply K K[X] (FF C) _).symm
    rw [AddSubgroupClass.coe_sub, e]
  have hxi : ∀ r : K[X], algebraMap K[X] (Risch.GC.K.OC C) r - algebraMap K[X] (Risch.GC.K.OC C) (Polynomial.C (r.eval xA)) ∈ v.asIdeal :=
    fun r => by
      obtain ⟨t, ht⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := xA) (p := r)
      rw [← map_sub, ht, map_mul]
      exact v.asIdeal.mul_mem_right _ hv.1
  have hzO : z = ∑ i, algebraMap K[X] (Risch.GC.K.OC C) (u i) * wO i -
      algebraMap K[X] (Risch.GC.K.OC C) (Polynomial.C (∑ i : Fin C.n, (u i).eval xA * a.getD i 0)) := by
    apply Subtype.ext; rw [hz]; simp [LamF, wO]
  rw [← Ideal.Quotient.eq_zero_iff_mem, hzO, map_sub, map_sum, sub_eq_zero]
  have hterm : ∀ i, Ideal.Quotient.mk v.asIdeal (algebraMap K[X] (Risch.GC.K.OC C) (u i) * wO i) =
      Ideal.Quotient.mk v.asIdeal (algebraMap K[X] (Risch.GC.K.OC C) (Polynomial.C ((u i).eval xA * a.getD i 0))) := fun i => by
    rw [map_mul, Ideal.Quotient.eq.2 (hxi (u i)), Ideal.Quotient.eq.2 (hwi i), ← map_mul, ← map_mul,
      ← Polynomial.C_mul]
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← map_sum, ← map_sum, ← map_sum]

end ValueA

end Risch.GC.C5c.OverK
