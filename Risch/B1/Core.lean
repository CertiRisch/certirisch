import Risch.B1.NoRoot
import Risch.B1.RootComplete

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
**No root found answers `no`** (ADR 0007, the D3-branch change: R2 `noRoot_no`, with R1
`nthRootC_complete` proved in P4; until then the lead's condition made it `undecided`). -/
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
        | none => .no
    | .other => .undecided
  | _ => .undecided

/-- **S3. `b1Core` is correct** given correct integrations one level down: a `yes` solves, a `no`
is correct (on a regular `T`, at a regular `η`). **Proof adopted from the ADR 0007 review** (forked agent of the review session). -/
theorem b1Core_correct (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {j : ℕ} (T : Tower j)
    (hreg : IsRegularTower T) (η α : Lvl j)
    (hηr : letI : Differential (Lvl j) := ⟨T.D⟩; ¬ IsLogDerivRadical η) :
    letI : Differential (Lvl j) := ⟨T.D⟩
    match b1Core T η α (integrateWith orc T η) (integrateWith orc T α) with
    | .yes m z => z ≠ 0 ∧ α = (m : Lvl j) * η + T.D z / z
    | .no => ¬ IsExpLogDerivElt η α
    | .undecided => True := by
  letI : Differential (Lvl j) := ⟨T.D⟩
  generalize hiη : integrateWith orc T η = iη
  generalize hiα : integrateWith orc T α = iα
  unfold b1Core
  by_cases h0 : α = 0
  · rw [if_pos h0]
    refine ⟨one_ne_zero, ?_⟩
    rw [h0, T.D.map_one_eq_zero]; simp
  rw [if_neg h0]
  cases iη with
  | no => trivial
  | other => trivial
  | int cη =>
    by_cases hrη : cη.roots = []
    swap
    · simp only [ne_eq, hrη, not_false_eq_true, if_true]
    simp only [hrη, ne_eq, not_true_eq_false, if_false]
    cases iα with
    | no => exact notElem_exit orc hc T hreg η α cη hiη hiα
    | other => trivial
    | int cα =>
      by_cases hrα : cα.roots = []
      swap
      · simp only [ne_eq, hrα, not_false_eq_true, if_true]
      simp only [hrα, ne_eq, not_true_eq_false, if_false]
      cases ht : b1Target T cη cα with
      | none =>
        exact b1Target_none T hreg η α hηr cη cα (integrateWith_int hiη) (integrateWith_int hiα)
          hrη hrα ht
      | some t =>
        obtain ⟨m, N, u⟩ := t
        simp only
        cases hz : nthRootC j N u with
        | none =>
          exact noRoot_no nthRootC_complete T hreg η α hηr cη cα (integrateWith_int hiη)
            (integrateWith_int hiα) hrη hrα m N u ht hz
        | some z =>
          simp only
          split_ifs with hchk
          · exact hchk
          · trivial

end Risch.B1
