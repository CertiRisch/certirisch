import Risch.GC.C2.Bound

/-!
# ADR 0065 C2, P3′: assembling the transported place witness

* **`epsC_int`**: an expansion with `ε(x) = xs`, `ε(θ) = Yθ` and `d(xs)(0) ≠ 0` maps `O` into power series
  (`d·w ∈ K[x][θ]`, A-S1).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C2

open Risch.GC Risch.GC.K CompPoly Polynomial

local notation "tp" => CPolynomial.toPoly
local notation "ofPS" => HahnSeries.ofPowerSeries ℤ

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}

/-- **`O` goes into power series.** -/
theorem epsC_int (hmax : Risch.GC.K.BasisFacts C B mc) (hspan : B.span C = (Risch.GC.K.OC C).toSubmodule)
    (u : List (Poly K)) {L : Type} [Field L] [Algebra K L] (ε : FF C →+* LaurentSeries L) (xs Yθ : PowerSeries L)
    (hεx : ε (xF C) = ofPS L xs) (hεK : ∀ a : K, ε (algebraMap K (FF C) a) = HahnSeries.C (algebraMap K L a))
    (hεθ : ε (thetaF hmax u) = ofPS L Yθ)
    (hD0 : PowerSeries.constantCoeff (Polynomial.aeval xs (tp (thetaDet C.n mc u))) ≠ 0)
    (w : Risch.GC.K.OC C) : ∃ W : PowerSeries L, ε (w : FF C) = ofPS L W := by
  have hmem := det_smul_mem_adjoin (bOC hmax hspan) (Risch.GC.K.zOC hmax u) w
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨q, hq⟩ := hmem
  set A := Polynomial.aeval xs (tp (thetaDet C.n mc u))
  have hdet : (bOC hmax hspan).det (fun i : Fin C.n => Risch.GC.K.zOC hmax u ^ (i : ℕ)) = tp (thetaDet C.n mc u) :=
    (toPoly_thetaDet hmax hspan u).symm
  rw [hdet] at hq
  have h1 := congrArg (fun v : Risch.GC.K.OC C => ε (v : FF C)) hq
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1
  -- the right side
  have hR : ε (((Polynomial.aeval (Risch.GC.K.zOC hmax u)) q : Risch.GC.K.OC C) : FF C) =
      ofPS L (Polynomial.eval₂ (Polynomial.aeval xs).toRingHom Yθ q) := by
    show ε ((Risch.GC.K.OC C).val (Polynomial.aeval (Risch.GC.K.zOC hmax u) q)) = _
    rw [← Polynomial.aeval_algHom_apply (Risch.GC.K.OC C).val, Polynomial.aeval_def, Polynomial.hom_eval₂,
      Polynomial.hom_eval₂]
    have hθ' : ε ((Risch.GC.K.OC C).val (Risch.GC.K.zOC hmax u)) = ofPS L Yθ := hεθ
    rw [hθ']
    congr 1
    refine RingHom.ext fun p => ?_
    rw [RingHom.comp_apply, RingHom.comp_apply]
    exact eps_poly ε xs hεx hεK p
  -- the left side
  have hL : ε (((tp (thetaDet C.n mc u)) • w : Risch.GC.K.OC C) : FF C) = ofPS L A * ε (w : FF C) := by
    rw [SetLike.val_smul, Algebra.smul_def, map_mul, eps_poly ε xs hεx hεK]
  rw [hL, hR] at h1
  set E := Polynomial.eval₂ (Polynomial.aeval xs).toRingHom Yθ q
  refine ⟨A⁻¹ * E, ?_⟩
  have hAA : A * A⁻¹ = 1 := PowerSeries.mul_inv_cancel A hD0
  calc ε (w : FF C) = ofPS L (A * A⁻¹) * ε (w : FF C) := by rw [hAA, map_one, one_mul]
    _ = ofPS L A⁻¹ * (ofPS L A * ε (w : FF C)) := by rw [map_mul, mul_comm (ofPS L A), mul_assoc]
    _ = ofPS L (A⁻¹ * E) := by rw [← h1, map_mul]

end Risch.GC.C2
