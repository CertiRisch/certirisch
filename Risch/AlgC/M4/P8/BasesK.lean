import Risch.AlgC.M4.P7.BaseChP
import Risch.AlgC.M4.P7.BasePtP
import Risch.AlgC.M4.P6.SuppFactsP
import Risch.AlgC.M2.Bases

/-!
# ADR 0062 P8 (§2.29.2 step 2): P6's bases on P, base-changed to a field `K`

`OrderBasis.bc (powBK n) = powBK n`, so the base-changed power basis is P6's power basis on `C.baseChange K`. Its
`BasisFacts` transfer along `bcMap` (`cb_basisFacts_transfer`); its span is the integral closure over `K[x]`
(P6's `span_powP` on `C.baseChange K`, smooth by `BaseChP`). The same at infinity.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P8

open Polynomial CompPoly Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P6 Risch.AlgC.M4.P7

variable (K : Type) [Field K] [DecidableEq K] [CharZero K]

lemma bc_powBK (n : ℕ) : OrderBasis.bc (K := K) (powBK n) = powBK n := by
  simp only [OrderBasis.bc, powBK, List.map_map, List.map_replicate, map_one]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, List.map_map]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply]
  split_ifs <;> simp

variable (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]

/-- **The base-changed power basis over `K`** (finite places). -/
theorem basisFacts_bcP (hC : ClassP C) :
    Risch.GC.K.BasisFacts (C.baseChange K) (OrderBasis.bc (K := K) (powBK C.n))
      (MaxCert.bc (K := K) (mcPowP C)) :=
  cb_basisFacts_transfer C (C.baseChange K) (bcMap K C) (bcMap_y K C) (bcMap_algebraMap K C) rfl rfl
    (basisFacts_powP C hC.1.2.1 (by have := hC.1.1; omega))

/-- **The base-changed basis at infinity over `K`.** -/
theorem basisFacts_bcP_inf (hC : ClassP C) [Fact (Irreducible C.atInf.toPolyK)] :
    Risch.GC.K.BasisFacts (C.baseChange K).atInf (OrderBasis.bc (K := K) (powBK C.atInf.n))
      (MaxCert.bc (K := K) (mcPowP C.atInf)) :=
  cb_basisFacts_transfer C.atInf (C.baseChange K).atInf (bcMapInf K C) (bcMapInf_y K C)
    (cb_bcMapInf_algebraMap K C) (by rw [atInf_baseChange]; rfl) (by rw [atInf_baseChange]; rfl)
    (basisFacts_powP C.atInf (Risch.AlgC.M4.atInf_low_length C) (by show 2 ≤ C.n; have := hC.1.1; omega))

/-- **The span over `K`**: the base-changed power basis spans the integral closure of `K[x]`. -/
theorem span_bcP (hC : ClassP C) :
    OrderBasis.span (C.baseChange K) (OrderBasis.bc (K := K) (powBK C.n)) =
      Subalgebra.toSubmodule (integralClosure (Polynomial K) (FF (C.baseChange K))) := by
  rw [bc_powBK]
  have hsm := smoothProjP_curveMap (algebraMap ℚ K) C hC
  rw [← baseChange_eq_curveMap] at hsm
  exact span_powP (C.baseChange K) (by simpa [Curve.baseChange] using hC.1.2.1)
    (by show 2 ≤ C.n; have := hC.1.1; omega) hsm

end Risch.AlgC.M4.P8
