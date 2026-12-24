import Risch.AlgC.M1.Lin
import Risch.Algebraic.Generic.AlgC.M1.Lin

/-!
# ADR 0065 GK group 3 (over a field `K`): ADR 0054 stage P4 (M1⁰): the rational part's linear system (M1-D17, M1-S15)

Ported from `Risch/AlgC/M1/Lin.lean` (ADR 0065 §28.49, route R): only the declarations in the closure of class C's old ℚ run
(`integrateMCc`, removed in ADR 0065 §28.59) and its completeness proof that are specific to `ℚ`, with a constant field `K` for `ℚ`; same bodies and
proofs, the generic twins (`Risch.GC.K`) in place of the ℚ lemmas. The ℚ file is unchanged. Its original description
follows.

`linOf` expands `checkLinG`'s polynomial identities coefficientwise (rows `(k, m)`: coordinate `k`,
coefficient of `xᵐ`, `m < linBound`), solves the system over `K` with `Risch/Linear`'s `solve`, and
returns its solution or its inconsistency vector; `checkLinG_linOf` (M1-S15, verbatim) shows the
check passes on any certificate (`solve_spec`, and the degree bound `linBound`).
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.M1

open Risch.AlgC.M1 hiding lget_natDegree_lt linBound linMat linVec natDegree_lt_linBound



variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open CompPoly Risch.GC Risch.GCInt

/-- The coefficient bound of the system: `1 +` the largest degree of a column entry or of `rhs`. -/
def linBound (cols : List (List (Poly K))) (rhs : List (Poly K)) : ℕ :=
  ((cols.flatMap id ++ rhs).map (·.natDegree)).foldl max 0 + 1

/-- The coefficient matrix: row `(k, m)` is the `xᵐ`-coefficient of coordinate `k`. -/
def linMat (n M : ℕ) (cols : List (List (Poly K))) : Matrix (Fin (n * M)) (Fin cols.length) K :=
  fun r j => (lget (cols.getD j []) (finProdFinEquiv.symm r).1).coeff (finProdFinEquiv.symm r).2

def linVec (n M : ℕ) (rhs : List (Poly K)) : Fin (n * M) → K :=
  fun r => (lget rhs (finProdFinEquiv.symm r).1).coeff (finProdFinEquiv.symm r).2

lemma natDegree_lt_linBound {cols : List (List (Poly K))} {rhs : List (Poly K)} {q : (Poly K)}
    (hq : q ∈ cols.flatMap id ++ rhs) : q.natDegree < linBound cols rhs := by
  have := (le_foldl_max ((cols.flatMap id ++ rhs).map (·.natDegree)) 0).2 _ (List.mem_map_of_mem hq)
  unfold linBound; omega

lemma lget_natDegree_lt {cols : List (List (Poly K))} {rhs : List (Poly K)} {u : List (Poly K)}
    (hu : u ∈ cols ∨ u = rhs) (k : ℕ) : (lget u k).natDegree < linBound cols rhs := by
  by_cases hk : k < u.length
  · have hmem : lget u k ∈ u := by
      rw [lget, List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
    apply natDegree_lt_linBound
    rcases hu with hu | rfl
    · exact List.mem_append_left _ (List.mem_flatMap.2 ⟨u, hu, hmem⟩)
    · exact List.mem_append_right _ hmem
  · rw [Risch.GC.K.lget_eq_zero (by omega)]
    have : (0 : (Poly K)).natDegree = 0 := by
      rw [CPolynomial.natDegree_toPoly, CPolynomial.toPoly_zero, Polynomial.natDegree_zero]
    rw [this]; unfold linBound; omega

end Risch.GK.M1
