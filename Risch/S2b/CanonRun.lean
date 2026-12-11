import Risch.S2b.CompleteOn
import Risch.FF.Canon

/-!
# ADR 0051 route A (A2-S8): C-S2 for the executed run with the computable representative

`repCanon` (`Risch/FF/Canon.lean`) is lawful (A2-S7), so C-S2 (`integrateE_completeOn`) covers
`runE (towerBuilderFQ k) repCanon` with no unproved hypothesis about the representative.
-/

set_option autoImplicit false

namespace Risch.S2b

open Risch Risch.S2 Risch.FF Risch.TB

/-- **A2-S8 (ADR 0063 S3-S4: on `S2bInW repCanon`; S4-S8b: on `S2bInW₂ repCanon`).** C-S2 for `runE` with `repCanon`. -/
theorem integrateE_completeOn_repCanon {k : ℕ} :
    ExpCompleteOn (S2bInW₂ repCanon) (runE (towerBuilderFQ k) repCanon) :=
  integrateE_completeOn repCanon (fun x => repCanon_lawful x)

end Risch.S2b
