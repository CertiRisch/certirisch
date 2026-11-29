import Risch.G5.Branch
import Risch.G5.Base.OrderBranch
import Risch.G5.K.OrderBranch
import Risch.K0.G5Compat
import Risch.K0.DivToK

/-!
# ADR 0038 P3b: the order at a `ℚ_p`-point on a branch

`order_on_branch`: at a witnessed unramified place `v` with a `ℚ_p`-point (a root `z₀` of `μ` where
`x = x_A` and `y = η`, a unit), `ord_v z ≥ k` iff `z`'s expansion on the branch `Y` (`Y(0) = η`)
vanishes to order `k`. The place's expansion `ε` specialized at `θ ↦ z₀` (`ε′ = lmap σ ∘ ε`) has
`x ↦ x_A + c₀t`, and its `y`-series is `Y(c₀t)` (`pow_eq_pow_unique`); `x − x_A` has `ε′`-order `1`,
so `Risch.G5.K.mem_pow_iff_specK` reads `ord_v` from `ε′`.
-/

namespace Risch.G5

open Risch.GC Risch.GCInt Polynomial IsDedekindDomain CompPoly

section Internal

variable {p : ℕ} [Fact p.Prime]

/-- **P3b (the bridge: the order at a `ℚ_p`-point on a branch).** Let `w` be a witness of the finite
place `v` (`PlaceIs`, unramified), and `z₀ ∈ ℚ_p` a root of its `μ` at which the residues are
`x = x_A` and `y = η`, with `η` a `p`-adic unit; let `Y` be the branch of `yⁿ = f(x_A + t)` with
`Y(0) = η`. Then for `z ∈ R`, `ord_v z ≥ k` iff `z`'s expansion on `Y` vanishes to order `k`.
Used at `A` (`η = y_A`, sheet 0) and at the points `(x_A, ζʳ y_A)`, `r ≠ 0` (step 3: `φ` has no zero
or pole there, because check (i) puts `E` on sheet 0). -/
theorem order_on_branch (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ)
    (hf : superF C = some f) (v : HeightOneSpectrum (OC C)) (w : PlaceW)
    (hw : PlaceIs C w v.asIdeal) (he : w.e = 1) (xA : ℚ) (η z₀ : ℚ_[p]) (hη : ‖η‖ = 1)
    (hμ : (qpPoly p w.μ).eval z₀ = 0) (hα : (qpPoly p w.α).eval z₀ = (xA : ℚ_[p]))
    (hys : (qpPoly p (lget w.ys 0)).eval z₀ = η)
    (Y : PowerSeries ℚ_[p]) (hY : Y ^ C.n = shiftQp p f xA) (hY0 : PowerSeries.constantCoeff Y = η)
    (b : Fin C.n → Polynomial ℚ) (z : FF C) (hz : InR C z b) (k : ℕ) :
    Place.val C (.inl v) z ≤ WithZero.exp (-(k : ℤ)) ↔
      ∀ i < k, PowerSeries.coeff i (sheetExp xA Y b) = 0 := by
  have := Risch.G5.K.order_on_branchσ (algebraMap ℚ ℚ_[p]) C f hf v (Risch.GC.K.PlaceW.toK w)
    ((Risch.K0.Wrap.placeIs_iff C w _).2 hw) he xA η z₀ hη hμ (by rw [eq_ratCast]; exact hα) hys Y
    (by rw [Risch.K0.G5C.shiftQpσ_eq]; exact hY) hY0 b z hz k
  rw [Risch.K0.Wrap.placeVal_eq, Risch.K0.G5C.sheetExpσ_eq] at this
  exact this

end Internal

end Risch.G5
