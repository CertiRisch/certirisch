import Risch.G5.DistProd
import Risch.G5.Base.SheetInt
import Risch.G5.K.SheetInt
import Risch.K0.G5Compat
import Risch.K0.DivToK

/-!
# ADR 0038 P3c, part 8: the sheet expansion is integral

Under good reduction (G5-D3) and a `p`-unit `y_A` on the branch (`Y₀ⁿ = f(x_A + s)`, `Y₀(0) = y_A`):
`x_A` is `p`-integral (`Risch.G5.K.norm_xA_le_oneσ`: `f(x_A) = y_Aⁿ` is a unit, `lc f` is a unit; `deg f = 0`
would make `Yⁿ − f` reducible), the shifts `a(x_A + s)` of `p`-integral polynomials are integral,
`Y₀` is integral (`intPS_branch`), and so is the sheet expansion of `Σ b_k(x) yᵏ` with
`p`-integral `b_k` (`Risch.G5.K.intPS_sheetExpσ`).
-/

namespace Risch.G5

open Risch.GC Polynomial CompPoly

variable {p : ℕ} [hp : Fact p.Prime]

lemma norm_coeff_map_le (a : PQ) (ha : polyInt p a = true) (i : ℕ) :
    ‖((CPolynomial.toPoly a).map (algebraMap ℚ ℚ_[p])).coeff i‖ ≤ 1 :=
  Risch.G5.K.norm_coeff_map_leσ (Risch.K0.G5C.Rp p) (Risch.K0.G5C.realizes_alg (p := p)) a ((Risch.K0.G5C.polyIntK_eq a).trans ha) i

lemma norm_rat_le_one_of_pInt (q : ℚ) (h : pInt p q = true) : ‖((q : ℚ) : ℚ_[p])‖ ≤ 1 := by
  have h2 : ‖(algebraMap ℚ ℚ_[p]) q‖ ≤ 1 :=
    Risch.G5.K.norm_rat_le_one_of_pIntσ (Risch.K0.G5C.Rp p) (Risch.K0.G5C.realizes_alg (p := p)) q ((Risch.K0.G5C.pIntK_eq q).trans h)
  rwa [eq_ratCast] at h2

end Risch.G5
