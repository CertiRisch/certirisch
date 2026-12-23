import Risch.AlgC.M1.FibreQ

/-!
# ADR 0065 GK group 3 (over a field `K`): a factor's coordinates, the separators, a linear `π`

Ported from `Risch/AlgC/M1/FibreDefs.lean` (`coordsQ`, `sepsOf`) and `Risch/AlgC/M1/FibreQ.lean` (`toPoly_lin`)
(ADR 0065 §28.49, route R): the declarations M4's fibre over a linear `π` uses that are specific to `ℚ`, with a
constant field `K` for `ℚ`; same bodies and proofs. The ℚ files are unchanged.
-/

set_option autoImplicit false

namespace Risch.GK.M1

open CompPoly Risch.GC Polynomial

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K]

/-- A polynomial in `Y` over `K` as coordinates (length `n`). -/
def coordsQ (n : ℕ) (g : Poly K) : List (Poly K) := (List.range n).map fun k => pCK (g.coeff k)

/-- The separators, in `checkFibre`'s pair order (`i < j`, lexicographic): the coordinates of the
`i`-th factor. -/
def sepsOf (cs : List (List (Poly K))) : List (List (Poly K)) :=
  let r := cs.length
  ((List.range r).flatMap fun i => ((List.range r).filter (i < ·)).map fun j => (i, j)).map
    fun ij => cs.getD ij.1 []

/-- A monic `π` of degree `≤ 1` that is irreducible is `x − a`, `a = −π₀`. -/
lemma toPoly_lin {π : Poly K} (hπ : π.leadingCoeff = 1) (hirr : Irreducible (tp π)) (h1 : π.natDegree ≤ 1) :
    tp π = X - Polynomial.C (-π.coeff 0) ∧ π.natDegree = 1 := by
  have hm := Risch.GC.K.monic_of_lc hπ
  have hd : (tp π).natDegree = 1 := by
    have := hirr.natDegree_pos; rw [CPolynomial.natDegree_toPoly] at h1; omega
  refine ⟨?_, by rw [CPolynomial.natDegree_toPoly]; exact hd⟩
  rw [hm.eq_X_add_C hd, Polynomial.C_neg, sub_neg_eq_add, CPolynomial.coeff_toPoly]

end Risch.GK.M1
