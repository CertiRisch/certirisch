import Risch.GC.C6c7.Run
import Risch.GC.C6c.SoundIrr
import Risch.GC.R2Accept

/-!
# ADR 0065 C6c-7 (part 5): in-scope inputs, decided (signed text, draft v1)

Definition, statement and docstrings verbatim from the signed draft v1 (`~/scratch/adr65/c6c/d7/Draft.lean`): H1
`inSCB` (untrusted helper) and S10 `SC_of_inSCB`, for the statement check's R1 probes.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Risch.GC.C6c7

open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField Risch.GC.C6c
open scoped Differential Risch

/-! ## In-scope inputs, decided (for the statement check's R1 probes) -/

/-- **C6c-7-H1 (untrusted helper).** A Boolean test for `SC`: a valid curve, a nonzero denominator, and an
acceptance certificate from `absIrrDecide` that passes `checkAccept`. -/
def inSCB (inp : AlgInput) : Bool :=
  inp.C.Valid && inp.den != 0 &&
    match R2.absIrrDecide inp.C with
    | .accept B mc Bi mci δ => AC.checkAccept inp.C B mc Bi mci δ
    | _ => false

/-- **C6c-7-S10.** `inSCB` is sound for `SC` (`irreducible_of_accept`, `AC.accept_sound`), so a `#guard inSCB inp`
exhibits an input in scope (R1). -/
theorem SC_of_inSCB (inp : AlgInput) (h : inSCB inp = true) : SC inp := by
  simp only [inSCB, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨hv, hd⟩, hA⟩ := h
  split at hA
  · rename_i B mc Bi mci δ _
    exact ⟨⟨hv, irreducible_of_accept hA, hd⟩, AC.accept_sound _ _ _ _ _ _ hA⟩
  · exact absurd hA (by decide)

end Risch.GC.C6c7
