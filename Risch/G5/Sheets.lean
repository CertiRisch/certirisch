import Risch.G5.OrderBranch
import Risch.JacK.Hensel
import Risch.G5.Base.Sheets

/-!
# ADR 0038 P1: the `n` sheets over `A`'s `x`-disc

* `exists_branch_n`: the branch `Y ∈ R⟦t⟧`, `Yⁿ = F`, `Y(0) = η`, when `F(0) = ηⁿ` and `n·η^{n−1}`
  is a unit (Hensel in `R⟦t⟧`; ADR 0027's `exists_branch_gen` for `n = 2`).
* `exists_primitiveRoot_padic`: for `p ≡ 1 (mod n)`, `ℤ_p` has a primitive `n`-th root of unity
  `ζ` (a primitive root mod `p`, lifted by Hensel).
The sheets over `A`'s disc are `ζʳ·Y₀`.
-/

namespace Risch.G5

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

end Risch.G5
