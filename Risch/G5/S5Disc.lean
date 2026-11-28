import Risch.G5.S5Coords
import Risch.G5.K.S5Disc
import Risch.K0.G5Compat

/-!
# ADR 0038 P4, part 22: `discAll` per place, and the branch `Y₀`

* `Risch.G5.K.discAll_specK`: `E ≥ 0`, `E = 0` at infinity, and every listed place with `E(w) ≠ 0` passes
  `inDisc`.
* `exists_Y0`: the branch `Y₀ ∈ ℚ_p⟦t⟧` with `Y₀ⁿ = f(x_A + t)`, `Y₀(0) = y_A` (Hensel, `y_A ≠ 0`).
-/

namespace Risch.G5

open Risch.GC Polynomial CompPoly

/-- **The branch `Y₀`.** -/
theorem exists_Y0 {p : ℕ} [Fact p.Prime] (C : Curve) (f : PQ) (xA yA : ℚ) (hy0 : yA ≠ 0)
    (hn : 1 ≤ C.n) (hfy : yA ^ C.n = (CPolynomial.toPoly f).eval xA) :
    ∃ Y₀ : PowerSeries ℚ_[p], Y₀ ^ C.n = shiftQp p f xA ∧
      PowerSeries.constantCoeff Y₀ = (yA : ℚ_[p]) := by
  have e : Risch.G5.K.shiftQpσ (algebraMap ℚ ℚ_[p]) f xA = shiftQp p f xA := by
    unfold Risch.G5.K.shiftQpσ shiftQp Risch.G5.K.qpPolyσ qpPoly; rw [eq_ratCast]
  rw [← e, ← eq_ratCast (algebraMap ℚ ℚ_[p]) yA]
  exact Risch.G5.K.exists_Y0σ (algebraMap ℚ ℚ_[p]) C f xA yA hy0 hn hfy

end Risch.G5
