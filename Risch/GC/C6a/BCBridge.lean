import Risch.GC.C6a.BCDefs
import Risch.GC.CheckMap

/-!
# ADR 0065 C6a-3 (a): bridges (signed, §27.9; draft `4f4df082…`)

Class C's maps at `Rat.castHom K` are P8's base change (`mapC_rat`, `mapB_rat`, `mapMC_rat`); the basis facts over
`K`, finite and at infinity, and the span over `K`, from the ℚ checks `checkMax`/`checkMaxAt`.
-/

set_option autoImplicit false

open Polynomial CompPoly Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P6 Risch.AlgC.M4.P8
open IsDedekindDomain Risch.NumField

namespace Risch.GC.C6a

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
  {W₀ : Type} [Inhabited W₀]

/-! ## (a) Bridges -/

/-- **C6a-3-S1.** Class C's maps at `Rat.castHom K` are P8's base change. -/
theorem mapC_rat (C : Curve) : CM.mapC (Rat.castHom K) C = C.baseChange K := by
  rfl

theorem mapB_rat (B : OrderBasis) : CM.mapB (Rat.castHom K) B = OrderBasis.bc (K := K) B := by
  rfl

theorem mapMC_rat (mc : MaxCert) : CM.mapMC (Rat.castHom K) mc = MaxCert.bc (K := K) mc := by
  rfl

/-- **C6a-3-S2.** Basis facts over `K`, finite and at infinity, from the ℚ checks (`checkMax`, `checkMaxAt`), so that
they apply to the accepted certificate (`checkAccept` contains both) and to C4's `resSuppC` bases (`R2.finite`). -/
theorem basisFacts_bcC (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    {B Bi : OrderBasis} {mc mci : MaxCert} (hB : checkMax C B mc = true)
    (hBi : checkMaxAt C.atInf Bi mci = true) :
    Risch.GC.K.BasisFacts (C.baseChange K) (OrderBasis.bc B) (MaxCert.bc mc) ∧
      Risch.GC.K.BasisFacts (C.baseChange K).atInf (OrderBasis.bc Bi) (MaxCert.bc mci) := by
  refine ⟨cb_basisFacts_transfer C (C.baseChange K) (bcMap K C) (bcMap_y K C) (bcMap_algebraMap K C) rfl rfl
    (Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)), ?_⟩
  exact cb_basisFacts_transfer C.atInf (C.baseChange K).atInf (bcMapInf K C) (bcMapInf_y K C)
    (cb_bcMapInf_algebraMap K C) (by rw [atInf_baseChange]; rfl) (by rw [atInf_baseChange]; rfl)
    (Risch.GC.K.checkMaxAt_basis hBi)

/-- **C6a-3-S3.** The span over `K` (P8's `span_bcP` without smoothness), from `checkMax` over ℚ. -/
theorem span_bcC (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    {B : OrderBasis} {mc : MaxCert} (hB : checkMax C B mc = true) :
    (OrderBasis.bc (K := K) B).span (C.baseChange K) =
      (integralClosure (Polynomial K) (FF (C.baseChange K))).toSubmodule := by
  have h := CM.checkMax_map (Rat.castHom K) C B mc
  rw [mapC_rat, mapB_rat, mapMC_rat, hB] at h
  exact Risch.GC.K.span_eq_integralClosure (C.baseChange K) (OrderBasis.bc B) (MaxCert.bc mc) h

end Risch.GC.C6a
