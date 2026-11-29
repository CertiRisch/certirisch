import Risch.G5.PolySmall
import Risch.G5.Base.S5Prep
import Risch.G5.K.S5Prep
import Risch.K0.G5Compat

/-!
# ADR 0038 P4, part 18: small facts for Lemma S′'s assembly

* `pInt_of_norm`, `pZero_of_norm`: the converses of `norm_rat_le_one_of_pInt` and of `pZero`'s norm
  (wrappers of `Risch.G5.K`'s `pInt_of_normσ`, `pZero_of_normσ` at `σ = algebraMap ℚ ℚ_[p]`).
-/

namespace Risch.G5

open Risch.GC Risch.GCInt Polynomial IsDedekindDomain CompPoly

section Padic
variable {p : ℕ} [hp : Fact p.Prime]

lemma pInt_of_norm (q : ℚ) (h : ‖((q : ℚ) : ℚ_[p])‖ ≤ 1) : pInt p q = true := by
  have := Risch.G5.K.pInt_of_normσ (Risch.K0.G5C.Rp p) (Risch.K0.G5C.realizes_alg (p := p)) q
    (by have h2 : ‖(algebraMap ℚ ℚ_[p]) q‖ ≤ 1 := by rwa [eq_ratCast]
        exact h2)
  exact (Risch.K0.G5C.pIntK_eq q).symm.trans this

lemma pZero_of_norm (q : ℚ) (h : ‖((q : ℚ) : ℚ_[p])‖ < 1) : pZero p q = true := by
  have := Risch.G5.K.pZero_of_normσ (Risch.K0.G5C.Rp p) (Risch.K0.G5C.realizes_alg (p := p)) q
    (by have h2 : ‖(algebraMap ℚ ℚ_[p]) q‖ < 1 := by rwa [eq_ratCast]
        exact h2)
  exact (Risch.K0.G5C.pZeroK_eq q).symm.trans this

end Padic

end Risch.G5
