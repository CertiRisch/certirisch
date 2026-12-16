import Risch.GC.C5c.Riemann
import Risch.GC.R2Accept
import Risch.GC.K.InfLocal
import Risch.G5.NormCount

/-!
# ADR 0065 C5c-2, L1c: the span count `ℓ(m·(x)_∞) ≥ n·m + 1 − g` (§19.7)

Part 1: C1's `φ` (`AC.phiInf`, an explicit lift) is GC/K's `phiInf` (a classical choice): both send `x ↦ 1/t`,
`y ↦ t^{−E}·w`. So C1's δ relation `Bi_j = t^{δ_j}·φ(B_j)` (`AC.delta_elem`) holds with GC/K's `phiInf`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch.GC Risch.GC.K IsDedekindDomain Polynomial

variable {F : Type} [Field F] [DecidableEq F] [PerfectField F] (C : Curve F) [Fact (Irreducible C.toPolyK)]
  [Algebra.IsSeparable (RatFunc F) (FF C)]

/-- C1's `φ` is GC/K's `phiInf`. -/
lemma phiInf_eq_AC : (K.phiInf C : FF C →+* FF C.atInf) = AC.phiInf C := by
  refine AdjoinRoot.ringHom_ext ?_ ?_
  · refine RingHom.ext fun r => ?_
    simp only [RingHom.comp_apply, RingHom.coe_coe]
    rw [← AdjoinRoot.algebraMap_eq, K.phiInf_algebraMap, AC.phiInf_of]
  · change K.phiInf C (yF C) = AC.phiInf C (yF C)
    rw [K.phiInf_yF, AC.phiInf_y, AC.tInvE, mul_comm, xF, ← map_pow, ← map_inv₀, AdjoinRoot.algebraMap_eq]

/-! ## The valuation of `t` at a place at infinity -/

local notation "pX" => (Ideal.span {(Polynomial.X : Polynomial F)})

/-- `ord_w t = e_w`: the valuation of `t` at a place at infinity is `exp (−e_w)`. -/
lemma intValuation_t (w : K.InfPlace C) :
    w.1.intValuation (algebraMap (Polynomial F) (K.OC C.atInf) Polynomial.X) = WithZero.exp (-(eInf C w : ℤ)) := by
  have hX := tInf_ne_zero C
  have := liesOver_inf C w
  have hp : (pX : Ideal (Polynomial F)) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact Polynomial.X_ne_zero
  have hmap : Ideal.map (algebraMap (Polynomial F) (K.OC C.atInf)) pX =
      Ideal.span {algebraMap (Polynomial F) (K.OC C.atInf) Polynomial.X} := by
    rw [Ideal.map_span, Set.image_singleton]
  have hmap0 : Ideal.map (algebraMap (Polynomial F) (K.OC C.atInf)) pX ≠ ⊥ := by
    rw [hmap, Ne, Ideal.span_singleton_eq_bot]; exact hX
  rw [Risch.G5.intValuation_eq_count w.1 hX, eInf,
    ← Ideal.ramificationIdx'_eq_ramificationIdx (p := pX) w.1.asIdeal hp,
    Ideal.IsDedekindDomain.ramificationIdx'_eq_normalizedFactors_count hmap0 w.1.isPrime w.1.ne_bot, hmap]

/-- The same in the function field. -/
lemma val_t (w : K.InfPlace C) :
    w.1.valuation (FF C.atInf) (algebraMap (Polynomial F) (FF C.atInf) Polynomial.X) =
      WithZero.exp (-(eInf C w : ℤ)) := by
  rw [IsScalarTower.algebraMap_apply (Polynomial F) (K.OC C.atInf) (FF C.atInf),
    HeightOneSpectrum.valuation_of_algebraMap, intValuation_t]

end Risch.GC.C5c
