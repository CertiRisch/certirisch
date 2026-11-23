import Risch.AlgC.M1.RunM1Total
import Risch.AlgC.M1.DPlaceOver

/-!
# ADR 0054 stage M1g-b: the `notElementary` answers (M1-S25a and the remainder)

* `embR_poly`: `embR` of a polynomial in `x` is its value at `R.x`.
* **M1-S25a `res_unseen`** (amendment F v3): at a place of `L` that sees no nonzero element of
  `FF C`, the `y^{≥1}` part has residue `0`.
-/

namespace Risch.AlgC.M1

open Risch Risch.GC Risch.GCInt Risch.G5 Risch.Hyp.Laurent Polynomial CompPoly
open scoped Differential

variable {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] {Ck L : Type} [Field Ck] [IsAlgClosed Ck]
  [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L]

/-- `embR` of `g(x)` is `g(R.x)` (the review's `embR_poly`, `~/scratch/review-m1s25/Cex.lean`). -/
lemma embR_poly (R : AlgReal inp Ck L) (g : ℚ[X]) :
    embR R (algebraMap ℚ[X] (FF inp.C) g) = aeval R.x g := by
  have : (embR R).comp (algebraMap ℚ[X] (FF inp.C)) = (aeval R.x : ℚ[X] →ₐ[ℚ] L).toRingHom := by
    refine Polynomial.ringHom_ext (fun q => ?_) ?_
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
      rw [show algebraMap ℚ[X] (FF inp.C) (Polynomial.C q) = (q : FF inp.C) from
        algebraMap_C_eq_ratCast q, map_ratCast, eq_ratCast]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
      rw [← xF_eq_algebraMap, embR_x]
  exact congrArg (· g) this

/-- The `y^{≥1}` part is `embR` of an element of `FF C`. -/
lemma exists_embR_upper (R : AlgReal inp Ck L) :
    ∃ a : FF inp.C, embR R a = R.gVal - g0Val R := by
  set ιA := algebraMap ℚ[X] (FF inp.C)
  refine ⟨((∑ i ∈ Finset.range inp.num.length, ιA (CPolynomial.toPoly (inp.num.getD i 0)) * yF inp.C ^ i) -
    ιA (CPolynomial.toPoly (inp.num.getD 0 0))) / ιA (CPolynomial.toPoly inp.den), ?_⟩
  have hv : ∀ p : PQ, embR R (ιA (CPolynomial.toPoly p)) = R.vx p := fun p => by
    rw [embR_poly, aeval_def]; rfl
  rw [map_div₀, map_sub, map_sum, hv, hv, AlgReal.gVal, g0Val, sub_div]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, hv, map_pow, embR_y]

/-- **M1-S25a `res_unseen` (amendment F v3).** At a place of `L` that sees no nonzero element of
`FF C`, the `y^{≥1}` part has residue `0`: `x` has order `0` there, so `w = ld(φ x)` and
`φ(g − g₀)` have no negative terms. -/
theorem res_unseen (R : AlgReal inp Ck L) (q : DPlace Ck L)
    (hq : ∀ a : FF inp.C, a ≠ 0 → (q.φ (embR R a)).order = 0) :
    q.res (R.gVal - g0Val R) = 0 := by
  have hx0 : R.x ≠ 0 := fun h => by
    have := R.x_deriv; rw [h, map_zero] at this; exact zero_ne_one this
  have hxF0 : xF inp.C ≠ 0 := fun h => hx0 (by rw [← embR_x R, h, map_zero])
  have hNNx : NN (q.φ R.x) := Or.inr (by rw [← embR_x R, hq _ hxF0])
  have hw : q.w = ld (q.φ R.x) := by
    have := q.deriv R.x
    rw [R.x_deriv, map_one, one_mul] at this
    exact this.symm
  have hNNw : NN q.w := by
    rw [hw]
    by_cases h : ld (q.φ R.x) = 0
    · exact Or.inl h
    · exact Or.inr (order_ld_nonneg hNNx h)
  have hNNg : NN (q.φ (R.gVal - g0Val R)) := by
    obtain ⟨a, ha⟩ := exists_embR_upper R
    rw [← ha]
    by_cases h : a = 0
    · left; rw [h, map_zero, map_zero]
    · right; rw [hq a h]
  rw [DPlace.res]
  exact res_eq_zero_of_NN (NN_mul hNNg hNNw)

end Risch.AlgC.M1
