import Risch.AlgC.M2.RB.ChainK
import Risch.AlgC.M1.ResDivLocal
import Risch.GC.K.PrinComplete
import Risch.GC.K.G3b

/-!
# ADR 0058 part B, B3: orders at a `DPlace` over a `Kᵢ`-place (for M2-S19K's residues)

`embRK` on polynomials and `y`; at `p` over the finite `Kᵢ`-place `v` via `τ` (`DOverK`, index `e`),
`ord_p = e·ord_v` (`order_of_DOverK`): integral elements have nonnegative order, elements of `v`'s
prime have constant coefficient `0`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 IsDedekindDomain


section Pt

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]
variable (K : Type) [Field K] [DecidableEq K] [CharZero K]
  [Fact (Irreducible (inp.C.baseChange K).toPolyK)]

lemma embRK_poly (R : AlgReal inp Ck L) (τ : K →+* Ck) (q : K[X]) :
    embRK K R τ (algebraMap K[X] (FF (inp.C.baseChange K)) q) = q.eval₂ ((algebraMap Ck L).comp τ) R.x := by
  rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF (inp.C.baseChange K))]
  unfold embRK
  rw [show algebraMap (RatFunc K) (FF (inp.C.baseChange K)) = AdjoinRoot.of _ from rfl, AdjoinRoot.lift_of]
  have := RatFunc.liftRingHom_apply_div (Polynomial.eval₂RingHom ((algebraMap Ck L).comp τ) R.x)
    (fun _ hp => mem_nonZeroDivisors_of_ne_zero (eval₂_x_ne_zero K R τ (nonZeroDivisors.ne_zero hp))) q 1
  rw [map_one, div_one, map_one, div_one] at this
  exact this

lemma embRK_y (R : AlgReal inp Ck L) (τ : K →+* Ck) : embRK K R τ (yF (inp.C.baseChange K)) = R.y :=
  AdjoinRoot.lift_root _

lemma phi_poly (R : AlgReal inp Ck L) (τ : K →+* Ck) (p : DPlace Ck L) (q : K[X]) :
    p.φ (q.eval₂ ((algebraMap Ck L).comp τ) R.x) =
      q.eval₂ ((HahnSeries.C (Γ := ℤ) (R := Ck)).comp τ) (p.φ R.x) := by
  rw [hom_eval₂]
  congr 1
  ext c
  simp [p.φ_C]

/-- Orders at `p` over a finite `Kᵢ`-place: `e·(−log v(z))`. -/
lemma order_of_DOverK (R : AlgReal inp Ck L) (τ : K →+* Ck) (p : DPlace Ck L)
    (v : HeightOneSpectrum (Risch.GC.K.OC (inp.C.baseChange K))) {e : ℕ}
    (hD : DOverK K R τ p (.inl v) e) (z : FF (inp.C.baseChange K)) (hz : z ≠ 0) :
    (p.φ (embRK K R τ z)).order =
      (e : ℤ) * (-WithZero.log (v.valuation (FF (inp.C.baseChange K)) z)) := by
  have hne : v.valuation (FF (inp.C.baseChange K)) z ≠ 0 := (Valuation.ne_zero_iff _).2 hz
  exact hD.2 z _ hz (by
    simp only [Risch.GC.K.Place.val]
    rw [neg_neg, WithZero.exp_log hne])

/-- Integral at `v`: nonnegative order at `p`. -/
lemma orderTop_nonneg_of_DOverK (R : AlgReal inp Ck L) (τ : K →+* Ck) (p : DPlace Ck L)
    (v : HeightOneSpectrum (Risch.GC.K.OC (inp.C.baseChange K))) {e : ℕ}
    (hD : DOverK K R τ p (.inl v) e) (z : FF (inp.C.baseChange K))
    (hz : v.valuation (FF (inp.C.baseChange K)) z ≤ 1) :
    (0 : WithTop ℤ) ≤ (p.φ (embRK K R τ z)).orderTop := by
  by_cases hz0 : z = 0
  · rw [hz0, map_zero, map_zero, HahnSeries.orderTop_zero]; exact le_top
  have hne : v.valuation (FF (inp.C.baseChange K)) z ≠ 0 := (Valuation.ne_zero_iff _).2 hz0
  have hΦ0 : p.φ (embRK K R τ z) ≠ 0 := (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 hz0)
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hΦ0, order_of_DOverK K R τ p v hD z hz0]
  have hl : WithZero.log (v.valuation (FF (inp.C.baseChange K)) z) ≤ 0 := by
    rw [← WithZero.exp_le_exp, WithZero.exp_log hne, WithZero.exp_zero]; exact hz
  exact_mod_cast (by nlinarith)

/-- In `v`'s prime: constant coefficient `0` at `p`. -/
lemma coeff_zero_of_DOverK (R : AlgReal inp Ck L) (τ : K →+* Ck) (p : DPlace Ck L)
    (v : HeightOneSpectrum (Risch.GC.K.OC (inp.C.baseChange K))) {e : ℕ}
    (hD : DOverK K R τ p (.inl v) e) (z : FF (inp.C.baseChange K))
    (hz : v.valuation (FF (inp.C.baseChange K)) z < 1) :
    (p.φ (embRK K R τ z)).coeff 0 = 0 := by
  by_cases hz0 : z = 0
  · rw [hz0, map_zero, map_zero]; rfl
  have hne : v.valuation (FF (inp.C.baseChange K)) z ≠ 0 := (Valuation.ne_zero_iff _).2 hz0
  apply HahnSeries.coeff_eq_zero_of_lt_order
  rw [order_of_DOverK K R τ p v hD z hz0]
  have hl : WithZero.log (v.valuation (FF (inp.C.baseChange K)) z) ≤ -1 := by
    have : WithZero.log (v.valuation (FF (inp.C.baseChange K)) z) < 0 := by
      rw [← WithZero.exp_lt_exp, WithZero.exp_log hne, WithZero.exp_zero]; exact hz
    omega
  have : (1 : ℤ) ≤ e := by exact_mod_cast hD.1
  nlinarith

end Pt

end Risch.AlgC.M2
