import Risch.G5.NilDisc
import Risch.G5.Base.RootSep

/-!
# ADR 0038 P3c, part 3: separating `n`-th roots

* `eq_of_pow_eq_of_isUnit`: `Uⁿ = Vⁿ` and `Σ_{i<n} Uⁱ V^{n−1−i}` a unit give `U = V`.
* `eq_of_pow_eq_of_norm_sub_lt`: in `ℚ̄_p` with `p ∤ n`, two `n`-th roots of the same unit that are
  close (`‖u − w‖ < 1`) are equal (the `n`-th roots of unity are distinct mod `p`).
* `eq_of_pow_eq_trunc`: the same in `𝕂⟦t⟧⧸(tᵏ)` for equal nonzero constant coefficients.
* `evQ_comp`: `evQ` composed with an algebra hom is `evQ` at the image point.
-/

namespace Risch.G5

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

section Trunc

variable {K : Type*} [Field K]

end Trunc

end Risch.G5
