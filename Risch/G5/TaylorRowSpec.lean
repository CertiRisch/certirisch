import Risch.G5.PowSer
import Risch.G5.K.TaylorRowSpec
import Risch.K0.G5Compat

/-!
# ADR 0038 P7, part 2: `taylorRow` is the Taylor expansion of `ω_{ij}` on sheet `0`

`taylorRow_spec`: on the branch `Y₀` (`Y₀ⁿ = f(x_A + t)`, `Y₀(0) = y_A`, `Y₀·Y⁻¹ = 1`), entry `k < K`
of `taylorRow n f x_A y_A K (i, j)` is the coefficient `k` of `(x_A + t)ⁱ·Y₀^{−j}`.
(`shiftC` is Taylor's formula; `powSer` computes `(f(x_A + t)/f(x_A))^{−j/n}`, which is
`y_Aʲ·Y₀^{−j}` by the differential equation, `Risch.G5.K.powSer_specσ`; `sMul` is the product.)
-/

namespace Risch.G5

open Risch.GC Polynomial CompPoly

variable {p : ℕ} [Fact p.Prime]

lemma list_sum_range (h : ℕ → ℚ) (n : ℕ) : ((List.range n).map h).sum = ∑ i ∈ Finset.range n, h i :=
  Risch.G5.K.list_sum_rangeK h n

/-- **`taylorRow` is the Taylor expansion of `(x_A + t)ⁱ·Y₀^{−j}`.** -/
theorem taylorRow_spec (n : ℕ) (hn : 1 ≤ n) (f : PQ) (xA yA : ℚ) (hy : yA ≠ 0)
    (Y₀ Yinv : PowerSeries ℚ_[p]) (hY : Y₀ ^ n = shiftQp p f xA)
    (hY0 : PowerSeries.constantCoeff Y₀ = (yA : ℚ_[p])) (hYi : Y₀ * Yinv = 1) (K : ℕ)
    (i j : ℕ) :
    ∀ k < K, (((sget (taylorRow n f xA yA K (i, j)) k : ℚ)) : ℚ_[p]) =
      PowerSeries.coeff k (shHom xA ((X : ℚ[X]) ^ i) * Yinv ^ j) := by
  have e : Risch.G5.K.shiftQpσ (algebraMap ℚ ℚ_[p]) f xA = shiftQp p f xA := by
    unfold Risch.G5.K.shiftQpσ shiftQp Risch.G5.K.qpPolyσ qpPoly; rw [eq_ratCast]
  have := Risch.G5.K.taylorRow_specσ (algebraMap ℚ ℚ_[p]) n hn f xA yA hy Y₀ Yinv (e ▸ hY)
    (by rw [hY0, eq_ratCast]) hYi K i j
  intro k hk
  have h := this k hk
  rw [eq_ratCast] at h
  exact h

end Risch.G5
