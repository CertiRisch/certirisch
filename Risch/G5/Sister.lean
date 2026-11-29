import Risch.G5.Unram

/-!
# ADR 0038 P4, part 7: the place through a point of `A`'s fibre

For the fibre `fw` over `x − x_A` (checked) and a point `(x_A, η)` of the curve over `ℚ_p` with
`η ≠ 0`, the kernel of evaluation at the point is a prime above `x − x_A`, hence one of `fw`'s places
`w` (`fibre_complete`); the residue map of `w` factors the evaluation (`RingHom.liftOfSurjective`), so
`w` has a root `z₀ ∈ ℚ_p` of `μ` with `α(z₀) = x_A`, `ys₀(z₀) = η`; and `e_w = 1` (`e_eq_one`).
These are P3b's hypotheses at the point (`exists_place_of_point` (deleted in debt 21 S7)).
-/

namespace Risch.G5

open Risch.GC Polynomial IsDedekindDomain CompPoly

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

variable {p : ℕ} [Fact p.Prime]

end Risch.G5
