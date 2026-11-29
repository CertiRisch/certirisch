import Risch.G5.TaylorRowSpec
import Risch.G5.Base.RankLeftInv
import Risch.G5.K.RankLeftInv
import Risch.K0.G5Compat

/-!
# ADR 0038 P7, part 3: the rank from `leftInvP`

`Risch.G5.K.rank_of_leftInvPσ`: if `L·M ≡ I_K (mod p)` (`leftInvP`), every `p`-integral `x ∈ ℚ_pᴷ` with a unit
entry has `M·x` with a unit entry (otherwise `x ≡ L·M·x ≡ 0`).
-/

namespace Risch.G5

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

lemma norm_rat_lt_one_of_pZero (q : ℚ) (h : pZero p q = true) : ‖((q : ℚ) : ℚ_[p])‖ < 1 := by
  have := Risch.G5.K.norm_rat_lt_one_of_pZeroσ (Risch.K0.G5C.Rp p) (Risch.K0.G5C.realizes_alg (p := p)) q ((Risch.K0.G5C.pZeroK_eq q).trans h)
  have h2 : ‖(algebraMap ℚ ℚ_[p]) q‖ < 1 := this
  rwa [eq_ratCast] at h2

end Risch.G5
