import Risch.AlgC.M4.P7.ResDivP
import Risch.AlgC.M1.DescentFin
import Risch.AlgC.M1.DPlaceOver
import Risch.K0.DivToK

/-!
# ADR 0062 P7 (D, for P7-S5): the center of a `DPlace` over a finite place is a point over it

For a realization `R`, a `DPlace` `p` over a finite place `v` of `C` (`DOver R p (.inl v) k`) has `ord φ(x) ≥ 0`,
`ord φ(y) ≥ 0`, and its center `(φ(x)₀, φ(y)₀)` lies over `v` (`OverPlσP` with `ℚ → Ck`; `center_over_fin`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P7

open Polynomial CompPoly Risch.GC Risch.GCInt IsDedekindDomain Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M4 Risch.AlgC.M4.P6

variable {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
  [Field L] [Differential L] [Algebra Ck L] [CharZero L]

/-- At a place over which `z` has value `≤ 1`, `φ(z)` has order `≥ 0`. -/
lemma ord_nonneg_of_val (R : AlgReal inp Ck L) (p : DPlace Ck L) {P : Place inp.C} {k : ℕ} (hP : DOver R p P k)
    (z : FF inp.C) (hz : Place.val inp.C P z ≤ 1) : (0 : WithTop ℤ) ≤ (p.φ (embR R z)).orderTop := by
  by_cases hz0 : z = 0
  · rw [hz0, map_zero, map_zero, HahnSeries.orderTop_zero]; exact le_top
  have hv0 : Place.val inp.C P z ≠ 0 := by
    cases P <;> simp [Place.val, hz0, map_eq_zero_iff _ (phiInf inp.C).injective]
  obtain ⟨j, hj⟩ : ∃ j : ℤ, Place.val inp.C P z = WithZero.exp (-j) :=
    ⟨-WithZero.log (Place.val inp.C P z), by rw [neg_neg, WithZero.exp_log hv0]⟩
  have hj0 : 0 ≤ j := by
    have := hz; rw [hj, ← WithZero.exp_zero, WithZero.exp_le_exp] at this; omega
  have hne : p.φ (embR R z) ≠ 0 := (map_ne_zero_iff _ (p.φ.comp (embR R)).injective).2 hz0
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne, hP.2 z j hz0 hj]
  exact_mod_cast mul_nonneg (Nat.cast_nonneg k) hj0

/-- At a place over which `z` has value `< 1`, `φ(z)` has constant coefficient `0`. -/
lemma coeff0_of_val_lt (R : AlgReal inp Ck L) (p : DPlace Ck L) {P : Place inp.C} {k : ℕ} (hP : DOver R p P k)
    (z : FF inp.C) (hz : Place.val inp.C P z < 1) : (p.φ (embR R z)).coeff 0 = 0 := by
  by_cases hz0 : z = 0
  · rw [hz0, map_zero, map_zero, HahnSeries.coeff_zero]
  have hv0 : Place.val inp.C P z ≠ 0 := by
    cases P <;> simp [Place.val, hz0, map_eq_zero_iff _ (phiInf inp.C).injective]
  obtain ⟨j, hj⟩ : ∃ j : ℤ, Place.val inp.C P z = WithZero.exp (-j) :=
    ⟨-WithZero.log (Place.val inp.C P z), by rw [neg_neg, WithZero.exp_log hv0]⟩
  have hj1 : 1 ≤ j := by
    have := hz; rw [hj, ← WithZero.exp_zero, WithZero.exp_lt_exp] at this; omega
  have hne : p.φ (embR R z) ≠ 0 := (map_ne_zero_iff _ (p.φ.comp (embR R)).injective).2 hz0
  have hord := hP.2 z j hz0 hj
  apply HahnSeries.coeff_eq_zero_of_lt_order
  rw [hord]
  have := hP.1
  nlinarith

/-- `φ` of a polynomial `Q(x, y)` over `ℚ`, at nonnegative orders: nonnegative order, and constant coefficient
`Q(α, β)`. -/
lemma phi_eval_bivar (R : AlgReal inp Ck L) (p : DPlace Ck L) (hx : (0 : WithTop ℤ) ≤ (p.φ R.x).orderTop)
    (hy : (0 : WithTop ℤ) ≤ (p.φ R.y).orderTop) (Q : ℚ[X][X]) :
    (0 : WithTop ℤ) ≤ (p.φ (Q.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ L) R.x) R.y)).orderTop ∧
      (p.φ (Q.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ L) R.x) R.y)).coeff 0 =
        evalAt (Q.map (mapRingHom (algebraMap ℚ Ck))) ((p.φ R.x).coeff 0) ((p.φ R.y).coeff 0) := by
  classical
  set d := Q.natDegree + 1
  have hφ : p.φ (Q.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ L) R.x) R.y) =
      ∑ k : Fin d, Polynomial.aeval (p.φ R.x) (Q.coeff k) * (p.φ R.y) ^ (k : ℕ) := by
    rw [Polynomial.eval₂_eq_sum_range, map_sum, Fin.sum_univ_eq_sum_range
      (fun k => Polynomial.aeval (p.φ R.x) (Q.coeff k) * (p.φ R.y) ^ k) d]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂, Polynomial.aeval_def,
      RingHom.ext_rat (p.φ.comp (algebraMap ℚ L)) (algebraMap ℚ (LaurentSeries Ck))]
  have h := coeff0_sum_aeval hx hy (fun k : Fin d => Q.coeff k)
  rw [hφ]
  refine ⟨h.1, h.2.trans ?_⟩
  rw [evalAt, Polynomial.eval_eq_sum_range' (n := d) (by
      calc _ ≤ (Q.map (mapRingHom (algebraMap ℚ Ck))).natDegree := natDegree_map_le
        _ ≤ Q.natDegree := natDegree_map_le
        _ < d := Nat.lt_succ_self _),
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_map, coeff_map, coe_evalRingHom, coe_mapRingHom, eval_map]

/-- **The center of a `DPlace` over a finite place is a point over it.** -/
theorem center_over_fin (R : AlgReal inp Ck L) (p : DPlace Ck L) {v : HeightOneSpectrum (OC inp.C)} {k : ℕ}
    (hP : DOver R p (.inl v) k) :
    (0 : WithTop ℤ) ≤ (p.φ R.x).orderTop ∧ (0 : WithTop ℤ) ≤ (p.φ R.y).orderTop ∧
      OverPlσP (algebraMap ℚ Ck) inp.C (.inl v) (.inl ((p.φ R.x).coeff 0, (p.φ R.y).coeff 0)) := by
  classical
  have hxv : Place.val inp.C (.inl v) (xF inp.C) ≤ 1 := Risch.AlgC.M2.val_xF_le_one inp.C v
  have hyv : Place.val inp.C (.inl v) (yF inp.C) ≤ 1 := by
    show v.valuation (FF inp.C) (algebraMap (OC inp.C) (FF inp.C) (yOC inp.C)) ≤ 1
    rw [HeightOneSpectrum.valuation_of_algebraMap]; exact v.intValuation_le_one _
  have hx := ord_nonneg_of_val R p hP _ hxv
  have hy := ord_nonneg_of_val R p hP _ hyv
  rw [embR_x] at hx
  rw [embR_y] at hy
  refine ⟨hx, hy, ?_, fun z b hb hz => ?_⟩
  · have h := phi_eval_bivar R p hx hy inp.C.toPoly
    rw [R.curve, map_zero, HahnSeries.coeff_zero] at h
    exact h.2.symm
  · have hz' : Place.val inp.C (.inl v) z < 1 := by
      rw [← Risch.K0.Wrap.placeVal_eq]; exact hz
    have h0 := coeff0_of_val_lt R p hP z hz'
    rw [hb, phi_embR_sum] at h0
    rw [(coeff0_sum_aeval hx hy b).2] at h0
    exact h0

end Risch.AlgC.M4.P7
