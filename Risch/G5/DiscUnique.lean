import Risch.G5.DiscPlace

/-!
# ADR 0038 P4, part 12: one disc place per fibre

Two places of one checked fibre that both pass `inDisc` coincide (`disc_place_unique` (deleted in debt 21 S7)): over a root
`ρ` of `π` each has a point `(ρ, η)` with `η` the `n`-th root of `f(ρ)` close to `y_A` (the same `η`),
so both primes are the kernel of evaluation at that point (`ker_evPt`).
-/

namespace Risch.G5

open Risch.GC Risch.GCInt Polynomial IsDedekindDomain CompPoly

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

end Risch.G5
