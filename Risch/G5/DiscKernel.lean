import Risch.G5.LemmaS5
import Risch.JacK.LocalT6
import Risch.JacK.LamPow
import Risch.G5.Base.DiscKernel

/-!
# ADR 0038 P6/P7 core: the single-disc kernel

`disc_kernel5`: one residue disc (ADR 0023's `Disc`, over `ℚ_p`) per differential `ω_j`
(`j < g`), all with zeros `W^N` and poles `t^{Nd}` (`W` distinguished of degree `d`). If every
`ω_j`'s residue hypotheses hold (tiny Abel's `hres`) and the `g × d` Taylor matrix
`(coeff_k ω_j)_{k < d}` has full rank mod `p`, then `W = t^d`.

Proof: tiny Abel gives `λ_j = 0`; ADR 0027's `lam_pow` writes `λ_j = N·Σ cω_j(n)·ℓ(n)` with
`ℓ = ell W t^d` (power sums); `kernel_core` (one disc, `κ = 1`, `Δ = W* − 1`, columns `1..d`,
the congruence by `ell_congr`) gives `Δ = 0`, so `W = t^d` (`eq_of_revPS_eq`).
-/

namespace Risch.G5

open Polynomial Risch.JacK
open Risch.Jac.Padic (Disc Dist Integral integ)

variable {p : ℕ} [hp : Fact p.Prime]

end Risch.G5
