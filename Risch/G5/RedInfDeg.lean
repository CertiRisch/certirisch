import Risch.G5.RedBridge
import Risch.GC.Div.Band
import Risch.G5.Base.RedInfDeg

/-!
# G5c milestone 2 (C2-br): the degree of the norm, through the sheets at infinity

Over an algebraically closed `K` with `n ≠ 0` in `K` and `gcd(n, deg F) = 1`: for `b ≠ 0`,
`deg N(b) = max_k (n·deg bₖ + k·deg F)` over `bₖ ≠ 0` (`natDegree_nrmK_eq`). In `K((s))` with
`x = s⁻ⁿ`, `F(s⁻ⁿ) = Yⁿ` with `Y = s^{−deg F}·U(s)`, `U` a unit power series (`U ⁿ = F*`, the reversed
`F` at `sⁿ`); the norm is the product of the `n` sheet sums `Σₖ bₖ(s⁻ⁿ)(ζʲY)ᵏ`, whose terms have the
distinct orders `−(n·deg bₖ + k·deg F)` (`gcd = 1`), so each sheet sum has order `−max`.
-/

namespace Risch.G5

open Polynomial

section

variable {K : Type*} [Field K]

local notation "ofPS" => HahnSeries.ofPowerSeries ℤ K

lemma invRH_ne_zero (n : ℕ) (hn : 0 < n) (P : K[X]) (hP : P ≠ 0) : invRH n P ≠ 0 := by
  intro h0
  have := orderTop_invRH n hn P hP
  rw [h0, HahnSeries.orderTop_zero] at this
  exact WithTop.top_ne_coe this

end

section Alg

variable {K : Type*} [Field K]

local notation "ofPS" => HahnSeries.ofPowerSeries ℤ K

variable [IsAlgClosed K]

end Alg

end Risch.G5
