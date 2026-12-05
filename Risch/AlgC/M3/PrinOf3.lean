import Risch.AlgC.M3.PrinOfInf3

/-!
# ADR 0060 stage S1b: `prinOf3`'s soundness half

`prinOf_spec3` (M1-S11's K1 text, restated in S5a on `precP3`) has two halves. The soundness half holds for
any body ending in the self-check: an answer passes `checkPrinP3`, the run's own last test. Proved here for
S5a's `prinOf3` (M3-D27 v2); the completeness half is S5a's (`PrinOfSpec3`).
-/

namespace Risch.AlgC.M3

open CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1

/-- **`prinOf_spec3`'s first half:** every answer of `prinOf3` passes `checkPrinP3`. -/
theorem prinOf3_sound (C : Curve) (s : WSupp) (mD : Mults) (pc : PCert)
    (h : prinOf3 C s mD = some pc) : checkPrinP3 C s mD (Mults.zeroOn s) pc = true := by
  unfold prinOf3 at h
  simp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split_ifs at h with hc
      cases h
      exact hc

end Risch.AlgC.M3
