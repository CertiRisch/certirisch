import Risch.AlgC.M3.Bodies

/-!
# ADR 0060 stage S1b: `prinOf3`'s soundness half

`prinOf_spec3` (M1-S11's K1 text) has two halves. Its completeness half is S5's: `prinOf3`'s stand-in body
reads one place at infinity (`dinf := mD.inf.getD 0 0`), so it holds only where `gcd(n, d) = 1` until S5
supplies the body (ADR 0060 §9.6). Its soundness half holds for the stand-in now: an answer passes
`checkPrinP3`, the run's own last test. Proved here; the full text is proved with S5.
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
