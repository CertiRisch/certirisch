import Risch.AlgC.M2.RB.ChainK
import Risch.AlgC.M1.ResDivLocal
import Risch.G5.K.InfBound
import Risch.GC.K.PrinComplete
import Risch.GC.K.G3b

/-!
# ADR 0058 part B, B3: a `DPlace` over a `Kᵢ`-place sits over its point (for M2-S19K's residues)

`overPlσ_of_DOverK`: if `p` lies over the finite `Kᵢ`-place `v` via `τ` (`DOverK`), its centre
`(x(p), y(p))` (the constant coefficients of `φ(x)`, `φ(y)`) is a point over `v` through `τ`
(`OverPlσ`): on the curve, and every element of `v`'s prime vanishes there.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 IsDedekindDomain

section Laurent

variable {Ck : Type} [Field Ck]

/-- Constant coefficients multiply on series of nonnegative order. -/
lemma lc0_mul (a b : LaurentSeries Ck) (ha : (0 : WithTop ℤ) ≤ a.orderTop) (hb : (0 : WithTop ℤ) ≤ b.orderTop) :
    (0 : WithTop ℤ) ≤ (a * b).orderTop ∧ (a * b).coeff 0 = a.coeff 0 * b.coeff 0 := by
  have hab : (0 : WithTop ℤ) ≤ (a * b).orderTop := by
    rw [HahnSeries.orderTop_mul]; exact add_nonneg ha hb
  refine ⟨hab, ?_⟩
  rcases ha.lt_or_eq with ha' | ha'
  · rw [HahnSeries.coeff_eq_zero_of_lt_orderTop ha', zero_mul]
    apply HahnSeries.coeff_eq_zero_of_lt_orderTop
    rw [HahnSeries.orderTop_mul]
    exact lt_of_lt_of_le (by simpa using ha') (le_add_of_nonneg_right hb)
  rcases hb.lt_or_eq with hb' | hb'
  · rw [HahnSeries.coeff_eq_zero_of_lt_orderTop hb', mul_zero]
    apply HahnSeries.coeff_eq_zero_of_lt_orderTop
    rw [HahnSeries.orderTop_mul]
    exact lt_of_lt_of_le (by simpa using hb') (le_add_of_nonneg_left ha)
  have ha0 : a ≠ 0 := by intro h; rw [h, HahnSeries.orderTop_zero] at ha'; exact WithTop.top_ne_coe ha'.symm
  have hb0 : b ≠ 0 := by intro h; rw [h, HahnSeries.orderTop_zero] at hb'; exact WithTop.top_ne_coe hb'.symm
  have hoa : a.order = 0 := by
    have := HahnSeries.order_eq_orderTop_of_ne_zero ha0; rw [← ha'] at this; exact_mod_cast this
  have hob : b.order = 0 := by
    have := HahnSeries.order_eq_orderTop_of_ne_zero hb0; rw [← hb'] at this; exact_mod_cast this
  have := HahnSeries.coeff_mul_order_add_order a b
  rw [hoa, hob, add_zero, HahnSeries.leadingCoeff_of_ne_zero ha0, HahnSeries.leadingCoeff_of_ne_zero hb0] at this
  rw [this]
  congr 2
  · exact (WithTop.untop_eq_iff _).2 ha'.symm
  · exact (WithTop.untop_eq_iff _).2 hb'.symm

end Laurent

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

/-- **A `DPlace` over a finite `Kᵢ`-place sits over its centre.** -/
theorem overPlσ_of_DOverK (R : AlgReal inp Ck L) (τ : K →+* Ck) (p : DPlace Ck L)
    (v : HeightOneSpectrum (Risch.GC.K.OC (inp.C.baseChange K))) (e : ℕ)
    (hD : DOverK K R τ p (.inl v) e) {f : Poly K}
    (hf : Risch.GC.K.superF (inp.C.baseChange K) = some f) :
    Risch.G5.K.OverPlσ τ (inp.C.baseChange K) f (.inl v) (some ((p.φ R.x).coeff 0, (p.φ R.y).coeff 0)) := by
  classical
  set Φ : FF (inp.C.baseChange K) →+* LaurentSeries Ck := p.φ.comp (embRK K R τ) with hΦ
  have he := hD.1
  -- orders through the valuation
  have hj : ∀ z : FF (inp.C.baseChange K), z ≠ 0 → (Φ z).order = (e : ℤ) * (-WithZero.log (v.valuation (FF (inp.C.baseChange K)) z)) := by
    intro z hz
    have hne : v.valuation (FF (inp.C.baseChange K)) z ≠ 0 := (Valuation.ne_zero_iff _).2 hz
    exact hD.2 z _ hz (by
      simp only [Risch.GC.K.Place.val]
      rw [neg_neg, WithZero.exp_log hne])
  have hnn : ∀ z : FF (inp.C.baseChange K), v.valuation (FF (inp.C.baseChange K)) z ≤ 1 → (0 : WithTop ℤ) ≤ (Φ z).orderTop := by
    intro z hz
    by_cases hz0 : z = 0
    · rw [hz0, map_zero, HahnSeries.orderTop_zero]; exact le_top
    have hne : v.valuation (FF (inp.C.baseChange K)) z ≠ 0 := (Valuation.ne_zero_iff _).2 hz0
    have hΦ0 : Φ z ≠ 0 := (map_ne_zero Φ).2 hz0
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hΦ0, hj z hz0]
    have hl : WithZero.log (v.valuation (FF (inp.C.baseChange K)) z) ≤ 0 := by
      rw [← WithZero.exp_le_exp, WithZero.exp_log hne, WithZero.exp_zero]; exact hz
    exact_mod_cast (by nlinarith)
  have hlt : ∀ z : FF (inp.C.baseChange K), v.valuation (FF (inp.C.baseChange K)) z < 1 → (Φ z).coeff 0 = 0 := by
    intro z hz
    by_cases hz0 : z = 0
    · rw [hz0, map_zero]; rfl
    have hne : v.valuation (FF (inp.C.baseChange K)) z ≠ 0 := (Valuation.ne_zero_iff _).2 hz0
    apply HahnSeries.coeff_eq_zero_of_lt_order
    rw [hj z hz0]
    have hl : WithZero.log (v.valuation (FF (inp.C.baseChange K)) z) ≤ -1 := by
      have : WithZero.log (v.valuation (FF (inp.C.baseChange K)) z) < 0 := by
        rw [← WithZero.exp_lt_exp, WithZero.exp_log hne, WithZero.exp_zero]; exact hz
      omega
    have : (1 : ℤ) ≤ e := by exact_mod_cast he
    nlinarith
  -- `x` and `y`
  have hxΦ : Φ (algebraMap K[X] (FF (inp.C.baseChange K)) X) = p.φ R.x := by
    rw [hΦ, RingHom.comp_apply, embRK_poly, eval₂_X]
  have hyΦ : Φ (yF (inp.C.baseChange K)) = p.φ R.y := by rw [hΦ, RingHom.comp_apply, embRK_y]
  have hx : (0 : WithTop ℤ) ≤ (p.φ R.x).orderTop := by
    rw [← hxΦ]; exact hnn _ (Risch.GC.K.val_poly_le_one v X)
  have hy : (0 : WithTop ℤ) ≤ (p.φ R.y).orderTop := by
    rw [← hyΦ]
    refine hnn _ ?_
    rw [show yF (inp.C.baseChange K) = algebraMap (Risch.GC.K.OC (inp.C.baseChange K)) (FF (inp.C.baseChange K)) (Risch.GC.K.yOC (inp.C.baseChange K)) from rfl,
      HeightOneSpectrum.valuation_of_algebraMap]
    exact v.intValuation_le_one _
  have hpoly : ∀ q : K[X], Φ (algebraMap K[X] (FF (inp.C.baseChange K)) q) =
      q.eval₂ ((HahnSeries.C (Γ := ℤ) (R := Ck)).comp τ) (p.φ R.x) := by
    intro q; rw [hΦ, RingHom.comp_apply, embRK_poly, phi_poly]
  refine ⟨?_, fun z b hzb hzv => ?_⟩
  · -- on the curve
    have hc := congrArg Φ (Risch.G5.K.yF_pow_nK (inp.C.baseChange K) hf)
    rw [map_pow, hyΦ] at hc
    erw [hpoly] at hc
    obtain ⟨-, h1⟩ := coeff_zero_eval₂ τ (p.φ R.x) hx (CPolynomial.toPoly f)
    obtain ⟨-, h2⟩ := coeff_zero_eval₂ (RingHom.id Ck) (p.φ R.y) hy (X ^ (inp.C.baseChange K).n)
    simp only [eval₂_X_pow] at h2
    rw [← h1, ← hc]
    exact h2.symm
  · -- every element of the prime vanishes
    have h0 := hlt z hzv
    rw [hzb, map_sum, HahnSeries.coeff_sum] at h0
    rw [← h0]
    unfold Risch.G5.K.evKσ
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, ← IsScalarTower.algebraMap_apply, hpoly, hyΦ]
    obtain ⟨hb0, hb1⟩ := coeff_zero_eval₂ τ (p.φ R.x) hx (b k)
    obtain ⟨hy0, hy1⟩ := coeff_zero_eval₂ (RingHom.id Ck) (p.φ R.y) hy (X ^ (k : ℕ))
    simp only [eval₂_X_pow] at hy0 hy1
    rw [(lc0_mul _ _ hb0 hy0).2, hb1, hy1]

end Pt

end Risch.AlgC.M2
