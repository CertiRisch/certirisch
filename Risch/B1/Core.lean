import Risch.B1.System

/-!
# B1 (ADR 0007, signed off 2026-11-07): D3, B1 at one exp step, and S3

Ported verbatim from the signed-off draft v3 (`notes/decisions/0007-partB-integration-oracle.md`,
Appendix A; branch `partB-adr`, `94078c4`), stage P1 of the approved proof plan. Proofs marked
"adopted" were written by the ADR 0007 reviews (attribution in each docstring and in the ADR).
-/

namespace Risch.B1

open Risch Risch.Exp Risch.Run Risch.P11b CompPoly.CPolynomial
open scoped Differential

/-- **D3. B1 at one exp step**, given the integrations of `η` and `α` one level down.
**No root found answers `undecided`** (the lead's condition; R2 would make it `no`). -/
def b1Core {j : ℕ} (T : Tower j) (η α : Lvl j) (iη : IntOut T η) (iα : IntOut T α) :
    ExpLogDerivAns (Lvl j) :=
  if α = 0 then .yes 0 1 else
  match iη with
  | .int cη =>
    if cη.roots ≠ [] then .undecided else
    match iα with
    | .no => .no
    | .int cα =>
      if cα.roots ≠ [] then .undecided else
      match b1Target T cη cα with
      | none => .no
      | some (m, N, u) =>
        match nthRootC j N u with
        | some z => if z ≠ 0 ∧ α = (m : Lvl j) * η + T.D z / z then .yes m z else .undecided
        | none => .undecided
    | .other => .undecided
  | _ => .undecided

end Risch.B1
