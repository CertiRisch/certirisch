import Risch.G5.Base.RedDisc

/-! Moved verbatim from `Risch.G5.RedSpec` (debt 21 S4, pure moves): the declarations of that module the generic
`Risch.G5.K` chain reuses, so that the chain does not import a module whose ℚ proofs become wrappers. -/

namespace Risch.G5

open Polynomial Valued Risch.GC CompPoly Risch.JacK Risch.JacK.Unram

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)
local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

/-- Off the roots of the norm every order on the fibre is `0` (`K` algebraically closed). -/
lemma ordK_eq_zero_of_not_root {K : Type*} [Field K] [IsAlgClosed K] (n : ℕ) (hn : (n : K) ≠ 0)
    (F : K[X]) (b : Fin n → K[X]) (hN : nrmK n F b ≠ 0) (ξ η : K) (hη : η ^ n = F.eval ξ)
    (hξ : (nrmK n F b).eval ξ ≠ 0) : ordK n F b (some (ξ, η)) = 0 := by
  classical
  have hn1 : 0 < n := Nat.pos_of_ne_zero fun h => hn (by rw [h, Nat.cast_zero])
  have hs := sum_fibre n hn F b hN ξ
  rw [rootMultiplicity_eq_zero hξ, Nat.cast_zero, WithTop.coe_zero] at hs
  have hmem : η ∈ (nthRoots n (F.eval ξ)).toFinset := Multiset.mem_toFinset.2 ((mem_nthRoots hn1).2 hη)
  exact le_antisymm ((Finset.single_le_sum (fun i _ => ordK_nonneg_aff n F b ξ i) hmem).trans hs.le)
    (ordK_nonneg_aff n F b ξ η)

section DS1

variable {n : ℕ} {f : PQ} {gw : GoodW} (hgood : goodRed5 p n f gw = true)
  (hgcd : Nat.gcd n f.natDegree = 1) (b : Fin n → Polynomial ℚ)
  (hb : ∀ k i, pInt p ((b k).coeff i) = true) (hb0 : ∃ k i, pUnit p ((b k).coeff i) = true)
include hgood hgcd hb hb0

end DS1

end Risch.G5
