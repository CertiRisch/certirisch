import Risch.G5.Sheets
import Risch.JacK.EvAt
import Risch.G5.Base.EvQ

/-!
# ADR 0038 P3c, part 1: evaluating `ℤ_p⟦s⟧` modulo a power of a root

`evQ m a`: for a distinguished `m ∈ ℤ_p[s]` and a root `a` of `m` in any `ℤ_p`-algebra `A`, the ring
hom `ℤ_p⟦s⟧ → ℤ_p⟦s⟧⧸(m) ≃ ℤ_p[s]⧸(m) → A` (ADR 0027's `evAt` with a general target). It agrees with
polynomial evaluation (`evQ_coe`). Used with `A = 𝕂⟦t⟧⧸(tᵏ)` and `a = β + c·t`, it reads the
Taylor expansion of a disc series at an algebraic point `β` to order `k`.

`X_sub_C_pow_dvd_iff`: `(X − β)ᵏ ∣ r` iff `r(β + c·t)` vanishes to order `k` (`c ≠ 0`).
-/

namespace Risch.G5

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

end Risch.G5
