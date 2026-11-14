import Risch.JacK.PairDisc
import Risch.JacK.Trace

/-!
# ADR 0027 K5 (Step 5): power sums of a disc's zero polynomial

`psR` (`Sₙ = resP W (Xⁿ W′)`) commutes with ring maps for monic `W` (`psR_map`), so over `ℚ̄_p` it
is the power sum of the roots; hence `Sₙ(W^N) = N·Sₙ(W)` (`psR_pow`): a disc whose zero polynomial
is `W^N` (`pair_roots`, `exists_root_poly`) contributes `N·Σ Fₙ Sₙ(W)` to tiny Abel's `λ`.
-/

open Polynomial

namespace Risch.JacK

open Risch.Jac.Padic

lemma psR_map {R S : Type*} [CommRing R] [Nontrivial R] [CommRing S] [Nontrivial S] (φ : R →+* S)
    {W : R[X]} (hW : W.Monic) (n : ℕ) : φ (psR W n) = psR (W.map φ) n := by
  rw [psR, psR, resP_def, resP_def, ← coeff_map, map_modByMonic φ hW, Polynomial.map_mul,
    Polynomial.map_pow, map_X, derivative_map, hW.natDegree_map]

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)

/-- **`Sₙ(W^N) = N·Sₙ(W)`** for monic `W` over `ℤ_p`. -/
theorem psR_pow {W : ℤ_[p][X]} (hW : W.Monic) (N n : ℕ) : psR (W ^ N) n = N * psR W n := by
  apply psi_injective
  have hWN : (W ^ N).Monic := hW.pow N
  rw [psR_map ψ hWN, map_mul, map_natCast, psR_map ψ hW, Polynomial.map_pow]
  have hWK : (W.map ψ).Monic := hW.map ψ
  rw [← rootPS_eq_psR (hWK.pow N), ← rootPS_eq_psR hWK, rootPS, rootPS, roots_pow,
    Multiset.map_nsmul, Multiset.sum_nsmul, nsmul_eq_mul]

end Risch.JacK

namespace Risch.JacK

open Polynomial

/-- `Sₙ(W^N) = N·Sₙ(W)` over a domain embedded in an algebraically closed field. -/
theorem psR_pow_of_inj {R K : Type*} [CommRing R] [IsDomain R] [Field K] [IsAlgClosed K]
    (f : R →+* K) (hf : Function.Injective f) {W : R[X]} (hW : W.Monic) (N n : ℕ) :
    psR (W ^ N) n = N * psR W n := by
  apply hf
  have hWN : (W ^ N).Monic := hW.pow N
  rw [psR_map f hWN, map_mul, map_natCast, psR_map f hW, Polynomial.map_pow]
  have hWK : (W.map f).Monic := hW.map f
  rw [← rootPS_eq_psR (hWK.pow N), ← rootPS_eq_psR hWK, rootPS, rootPS, roots_pow,
    Multiset.map_nsmul, Multiset.sum_nsmul, nsmul_eq_mul]

end Risch.JacK
