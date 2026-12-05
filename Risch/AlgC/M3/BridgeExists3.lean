import Risch.AlgC.M3.BridgeId3

/-!
# ADR 0060 stage S4: a place at infinity over each point `.inr u` (D-S2 at `∞`, existence)

The branch's place (`branch_place`) lies over `u`: a polynomial in `z₀` in its maximal ideal has a branch
image of positive order, whose coefficient `0` is the polynomial's value at `u` (`coeff0_eval₂`).
Two places at infinity with the same valuations are equal (`infPlace_eq_of_log`).
-/

namespace Risch.AlgC.M3

open Polynomial Risch.GC CompPoly IsDedekindDomain Risch.AlgC.M1

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {C : Curve K} [Fact (Irreducible C.toPolyK)]
variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

omit [DecidableEq K] [CharZero K] [IsAlgClosed Ck] [CharZero Ck] in
/-- Coefficient `0` of a polynomial evaluated at a series of nonnegative order. -/
lemma coeff0_eval₂ (σ : K →+* Ck) (ζ : LaurentSeries Ck) (hζ : (0 : WithTop ℤ) ≤ ζ.orderTop) (P : K[X]) :
    (0 : WithTop ℤ) ≤ (P.eval₂ ((HahnSeries.C : Ck →+* LaurentSeries Ck).comp σ) ζ).orderTop ∧
      (P.eval₂ ((HahnSeries.C : Ck →+* LaurentSeries Ck).comp σ) ζ).coeff 0 = P.eval₂ σ (ζ.coeff 0) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval₂_add, eval₂_add, HahnSeries.coeff_add, hp.2, hq.2]
    exact ⟨le_trans (le_min hp.1 hq.1) HahnSeries.min_orderTop_le_orderTop_add, rfl⟩
  | monomial k c =>
    rw [eval₂_monomial, eval₂_monomial]
    induction k with
    | zero =>
      simp only [pow_zero, mul_one, RingHom.comp_apply]
      refine ⟨?_, by rw [HahnSeries.C_apply, HahnSeries.coeff_single_same]⟩
      rw [HahnSeries.C_apply]; exact HahnSeries.orderTop_single_le
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, pow_succ, ← mul_assoc]
      refine ⟨le_trans (by simpa using add_le_add ih.1 hζ) HahnSeries.orderTop_add_le_mul, ?_⟩
      rw [coeff_zero_mul ih.1 hζ, ih.2]

/-- Two places at infinity with the same valuations are equal. -/
lemma infPlace_eq_of_log (w w' : Risch.GC.K.InfPlace C)
    (h : ∀ a : FF C, a ≠ 0 → WithZero.log (Risch.GC.K.Place.val C (.inr w) a) =
      WithZero.log (Risch.GC.K.Place.val C (.inr w') a)) : w = w' := by
  apply Subtype.ext
  apply HeightOneSpectrum.ext
  ext c
  by_cases hc : (c : FF C.atInf) = 0
  · have : c = 0 := Subtype.ext hc
    subst this
    simp only [Submodule.zero_mem]
  have ha : (Risch.GC.K.phiInf C).symm c ≠ 0 := (RingEquiv.map_ne_zero_iff _).2 hc
  have e := h _ ha
  simp only [Risch.GC.K.Place.val, RingEquiv.apply_symm_apply] at e
  have key : ∀ x y : WithZero (Multiplicative ℤ), x ≠ 0 → y ≠ 0 → WithZero.log x = WithZero.log y →
      (x < 1 ↔ y < 1) := by
    intro x y hx hy hxy
    have : x = y := by rw [← WithZero.exp_log hx, hxy, WithZero.exp_log hy]
    rw [this]
  rw [← w.1.valuation_lt_one_iff_mem (K := FF C.atInf), ← w'.1.valuation_lt_one_iff_mem (K := FF C.atInf)]
  exact key _ _ ((Valuation.ne_zero_iff _).2 hc) ((Valuation.ne_zero_iff _).2 hc) e

variable {f : Poly K} (hf : Risch.GC.K.superF C = some f) (σ : K →+* Ck)
  (X Y : LaurentSeries Ck) (hX : Risch.Hyp.IsTransc X)
  (hY : Y ^ C.n = (CPolynomial.toPoly f).eval₂ ((HahnSeries.C : Ck →+* LaurentSeries Ck).comp σ) X)

include hf hX hY in
/-- **The branch's place lies over `u`.** -/
theorem branch_overPl_exists (u : Ck)
    (hXo : X.orderTop = ((-((C.n / Nat.gcd C.n f.natDegree : ℕ) : ℤ) : ℤ) : WithTop ℤ))
    (hz : (Y ^ (zExpK1 C.n f.natDegree).1 * (X ^ (zExpK1 C.n f.natDegree).2)⁻¹).orderTop = 0)
    (hzv : (Y ^ (zExpK1 C.n f.natDegree).1 * (X ^ (zExpK1 C.n f.natDegree).2)⁻¹).coeff 0 = u)
    (hunif : ∃ α β : ℕ, (Y ^ α * (X ^ β)⁻¹).orderTop = 1) :
    ∃ w : Risch.GC.K.InfPlace C,
      ∀ P : K[X], Risch.GC.K.Place.val C (.inr w) (Polynomial.aeval (z0FK C f) P) < 1 → P.eval₂ σ u = 0 := by
  obtain ⟨-, -, -, -, he, -, -, -⟩ := infK_arith hf
  obtain ⟨w, hw⟩ := branch_place hf σ X Y hX hY he hXo hunif
  refine ⟨w, fun P hP => ?_⟩
  set Φ := branchEmb hf σ X Y hX hY with hΦ
  set ζ := Y ^ (zExpK1 C.n f.natDegree).1 * (X ^ (zExpK1 C.n f.natDegree).2)⁻¹ with hζ
  have hΦz : Φ (z0FK C f) = ζ := by
    rw [z0FK, div_eq_mul_inv, map_mul, map_pow, map_inv₀, map_pow, branchEmb_y, branchEmb_x]
  have hcomp : Φ.comp (algebraMap K (FF C)) = (HahnSeries.C : Ck →+* LaurentSeries Ck).comp σ := by
    ext c
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply K K[X] (FF C), Polynomial.algebraMap_eq,
      branchEmb_C]
    rfl
  have hΦP : Φ (Polynomial.aeval (z0FK C f) P) =
      P.eval₂ ((HahnSeries.C : Ck →+* LaurentSeries Ck).comp σ) ζ := by
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hcomp, hΦz]
  obtain ⟨-, hc0⟩ := coeff0_eval₂ σ ζ (by rw [hz]) P
  rw [← hzv, ← hc0, ← hΦP]
  by_cases ha : Polynomial.aeval (z0FK C f) P = 0
  · rw [ha, map_zero, HahnSeries.coeff_zero]
  have hΦ0 : Φ (Polynomial.aeval (z0FK C f) P) ≠ 0 := (_root_.map_ne_zero _).2 ha
  have hv0 : Risch.GC.K.Place.val C (.inr w) (Polynomial.aeval (z0FK C f) P) ≠ 0 := by
    show w.1.valuation (FF C.atInf) _ ≠ 0
    exact (Valuation.ne_zero_iff _).2 ((RingEquiv.map_ne_zero_iff _).2 ha)
  have hlog : WithZero.log (Risch.GC.K.Place.val C (.inr w) (Polynomial.aeval (z0FK C f) P)) < 0 := by
    rw [← WithZero.exp_lt_exp, WithZero.exp_log hv0, WithZero.exp_zero]; exact hP
  apply HahnSeries.coeff_eq_zero_of_lt_order
  rw [hw _ ha]
  omega

end Risch.AlgC.M3
