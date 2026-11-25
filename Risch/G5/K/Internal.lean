import Risch.G5.K.RedDefs

/-!
# K0-3: G5's internal definitions over `K` (`main`'s `Risch.G5.Defs`, section `Internal`)

Proof-internal (no headline statement mentions them). `main`'s read `ℚ → ℚ_p` by
`algebraMap ℚ ℚ_[p]`; over `K` they read through an embedding `σ₀ : K →+* ℚ_[p]` (D-5's kind 1).
`InR` is `InRK` (`Risch.G5.K.RedDefs`, Appendix D.5); `IntPS` is over `ℚ_[p]` only and is reused.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Polynomial Risch.GC Risch.GC.K CompPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

section Internal

variable {p : ℕ} [Fact p.Prime]

/-- `Poly K` into `ℚ_[p][X]` through `σ₀` (`main`'s `qpPoly`). -/
noncomputable def qpPolyσ (σ₀ : K →+* ℚ_[p]) (a : Poly K) : Polynomial ℚ_[p] :=
  (CPolynomial.toPoly a).map σ₀

/-- The expansion of `Σ b_k(x)·yᵏ` at `x = x_A + t` on the branch `y = Y(t)`, coefficients through
`σ₀` (`main`'s `sheetExp`). -/
noncomputable def sheetExpσ (σ₀ : K →+* ℚ_[p]) (xA : K) (Y : PowerSeries ℚ_[p]) {n : ℕ}
    (b : Fin n → Polynomial K) : PowerSeries ℚ_[p] :=
  ∑ k, ((((b k).map σ₀).comp (Polynomial.X + Polynomial.C (σ₀ xA)) : Polynomial ℚ_[p]) :
    PowerSeries ℚ_[p]) * Y ^ (k : ℕ)

/-- `f(x_A + t)` as a power series over `ℚ_p`, through `σ₀` (`main`'s `shiftQp`). -/
noncomputable def shiftQpσ (σ₀ : K →+* ℚ_[p]) (a : Poly K) (xA : K) : PowerSeries ℚ_[p] :=
  (((qpPolyσ σ₀ a).comp (Polynomial.X + Polynomial.C (σ₀ xA)) : Polynomial ℚ_[p]) :
    PowerSeries ℚ_[p])

end Internal

/-- `A`'s witness on the extended support, as `checkK5K` reads it (`main`'s `baseW`). -/
def baseWK (inp : TorInput5K K W) (c : KCert5K K W) : PlaceWK K W :=
  ((extSK (Risch.GC.K.repS inp.s c.rep) c.ext).fins.getD c.A.1 default).places.getD c.A.2 default

/-- `π̂ = π/lc π` in `K(x)` (`main`'s `piHat`). -/
noncomputable def piHatK (π : Poly K) : RatFunc K :=
  algebraMap (Polynomial K) (RatFunc K) (Polynomial.C (π.coeff π.natDegree)⁻¹ * CPolynomial.toPoly π)

end Risch.G5.K
