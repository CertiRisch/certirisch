import Risch.AlgC.M3.Real

/-!
# ADR 0060 stage S3: generated K1 texts proved from generalized milestone 1 lemmas

* `checkC01_mcPow3` (M1-S4c on K1): from `checkC01_mcPow_of` (generalized in place).
-/

section
namespace Risch.AlgC.M1
open CompPoly Risch.GC Risch.GCInt Risch.NumField Risch.AlgC Risch.G5 IsDedekindDomain Polynomial
open scoped Differential
open Risch.AlgC.M3
set_option quotPrecheck false in
local notation "tp" => CPolynomial.toPoly
set_option quotPrecheck false in
local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)
/-- **M3-K1-checkC01_mcPow (`checkC01_mcPow`; source: M1-S4c [the structure constants pass [c0] and [c1]]).** Generated K1 text (ADR 0060 part 2). -/
theorem checkC01_mcPow3 (C : Curve) (h : kumSqf C = true) :
    checkC01 C (powB C.n) (mcPow C) = true := by
  cases hT : superF C with
  | none => simp [Risch.AlgC.M3.kumSqf, hT] at h
  | some T =>
    haveI : Fact (Irreducible C.toPolyK) :=
      ⟨irreducible_of_checkEis' C _ (Risch.AlgC.M3.checkEis_eisOf_kum C h)⟩
    exact checkC01_mcPow_of hT
end Risch.AlgC.M1
end
