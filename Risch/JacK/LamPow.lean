import Risch.JacK.DiscSums
import Risch.JacK.PowerSums
import Risch.Jac.Disc.TinyAbel

/-!
# ADR 0027 K5 (Step 5): `λ` of a disc through power sums

`lam_pow`: a disc datum with zeros `W^N` and poles `V^N` (rational pair discs: `pair_roots`; Weierstrass
and `∞` discs with `V = X^d`, whose power sums vanish for `n ≥ 1`) has
`λ = N·Σₙ Fₙ (Sₙ(W) − Sₙ(V))` (T4 `res_psum`, `psR_pow`).
-/

open Polynomial

namespace Risch.JacK

open Risch.Jac.Padic (Disc Dist)

variable {p : ℕ} [hp : Fact p.Prime]

lemma psumZ_pow {W : ℤ_[p][X]} (hW : W.Monic) (N n : ℕ) :
    psumZ (W ^ N) n = N * psumZ W n := by
  rw [psumZ, psumZ, ← psR, ← psR, psR_pow hW]; push_cast; ring

/-- **Step 5 for a disc with zeros `W^N` and poles `V^N`**:
`λ = N·Σₙ Fₙ (Sₙ(W) − Sₙ(V))`. -/
theorem lam_pow {δ : Disc p} (h : δ.Hyp) {W V : ℤ_[p][X]} (hW : Dist W) (hV : Dist V) {N : ℕ}
    (hZ : δ.Z = W ^ N) (hD : δ.D = V ^ N) :
    Summable (fun n => PowerSeries.coeff n δ.F * (psumZ W n - psumZ V n)) ∧
    δ.lam = N * ∑' n, PowerSeries.coeff n δ.F * (psumZ W n - psumZ V n) := by
  have hF := h.F_growth
  obtain ⟨sW, -⟩ := res_psum hW hF
  obtain ⟨sV, -⟩ := res_psum hV hF
  have hsub := sW.sub sV
  refine ⟨by simpa only [mul_sub] using hsub, ?_⟩
  rw [Disc.lam, hZ, hD, (res_psum (hW.pow N) hF).2, (res_psum (hV.pow N) hF).2]
  simp only [psumZ_pow hW.1, psumZ_pow hV.1]
  have e1 : ∀ n, PowerSeries.coeff n δ.F * ((N : ℚ_[p]) * psumZ W n) =
      (N : ℚ_[p]) * (PowerSeries.coeff n δ.F * psumZ W n) := fun n => by ring
  have e2 : ∀ n, PowerSeries.coeff n δ.F * ((N : ℚ_[p]) * psumZ V n) =
      (N : ℚ_[p]) * (PowerSeries.coeff n δ.F * psumZ V n) := fun n => by ring
  simp only [e1, e2]
  rw [← (sW.mul_left (N : ℚ_[p])).tsum_sub (sV.mul_left (N : ℚ_[p])), ← tsum_mul_left]
  congr 1; ext n; ring

end Risch.JacK
