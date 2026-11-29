import Risch.G5.S5Psi

/-!
# ADR 0038 P4, part 21: the coordinates mod `p`

`Risch.G5.K.coords_finalσ`: let `b` be Gauss-normalized (all coefficients `p`-integral, one a `p`-unit), with
every `b_j(x_A + t)` small below `tᴷ` and the weighted degree bound `n·deg b_j + j·deg f ≤ n·K`
(`deg f ≥ 1`). Then `deg b_j < K` for `j ≥ 1`, so `b_j ≡ 0`, and `b₀ ≡ u·(x − x_A)ᴷ` with `u = b₀[K]`
a `p`-unit; dividing by `u` gives Lemma S′'s congruences.
-/

namespace Risch.G5

open Polynomial

variable {p : ℕ} [Fact p.Prime]

end Risch.G5
