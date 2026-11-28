import Risch.G5.Base.RedGood
import Risch.JacK.NewtonPoly
import Risch.JacK.UnramPair
import Risch.JacK.F8Spec

/-! Moved verbatim from `Risch.G5.RedDisc` (debt 21 S4, pure moves): the declarations of that module the generic
`Risch.G5.K` chain reuses, so that the chain does not import a module whose ℚ proofs become wrappers. -/

namespace Risch.G5

open Polynomial Valued Risch.JacK Risch.JacK.Unram

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

variable {S : Subring (PadicAlgCl p)} [IsLocalRing S] [IsAdicComplete (IsLocalRing.maximalIdeal S) S]

lemma shiftK_ne_zero {K : Type*} [Field K] (Q : K[X]) (hQ : Q ≠ 0) (ξ : K) : shiftK Q ξ ≠ 0 := by
  intro h0
  have h1 : (shiftK Q ξ).order = Q.rootMultiplicity ξ := order_shiftK Q hQ ξ
  rw [h0, PowerSeries.order_zero] at h1
  exact ENat.top_ne_natCast _ h1

end Risch.G5
