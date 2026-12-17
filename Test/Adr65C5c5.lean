import Risch.GC.C5c.NonWeierC

/-!
# ADR 0065 C5c-5: tests

Permanent tests for the two statements the build had to correct (ADR 0065 §19.32), and sanity checks on the index set
that L8-C's functions `xᵃwᵢ*` run over.
-/

open Risch.GC Risch.GC.C5b Risch.GC.C5c Risch.GC.K

/-! ## Draft L8-P without `δ.length = n` is false -/

-- `n = 1`, `δ = [0, 2]`: `taylorC` has no rows (`detK [] = 1 ≠ 0`) but `genusC δ = 1`, so a left inverse would
-- need one row whose product with the empty matrix is `1`.
#guard (holoIdxC 1 [0, 2]).length == 0
#guard genusC [0, 2] == 1
#guard Risch.GC.K.detK ([] : List (List ℚ)) == 1

/-! ## Draft L8-P without `R.Realizes σ` is false -/

-- A `DegOnePrime` whose `isInt` rejects everything admits no left inverse, even of the `1 × 1` identity.
example : ∀ L : List (List ℚ), leftInvPK (⟨5, fun _ => false, fun _ => 0⟩ : DegOnePrime ℚ) L [[1]] 1 = false := by
  intro L
  simp [leftInvPK, pIntK]

/-! ## `holoIdxC`: the index set of L8-C's functions -/

-- `δ = [0, 2, 3]`: `w₁` contributes `a = 0`, `w₂` contributes `a = 0, 1`; `g = 3`.
#guard holoIdxC 3 [0, 2, 3] == [(1, 0), (2, 0), (2, 1)]
#guard genusC [0, 2, 3] == 3
#guard (holoIdxC 3 [0, 2, 3]).length == genusC [0, 2, 3]
-- `δᵢ = 1` contributes nothing (genus-0 components).
#guard holoIdxC 3 [0, 1, 1] == []
#guard genusC [0, 1, 1] == 0
example : (holoIdxC 4 [0, 3, 2, 4]).Nodup := nodup_holoIdxC 4 [0, 3, 2, 4]
example : (holoIdxC 4 [0, 3, 2, 4]).length = genusC [0, 3, 2, 4] := length_holoIdxC 4 _ rfl
