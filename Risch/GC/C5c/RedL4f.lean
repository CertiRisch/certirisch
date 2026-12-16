import Risch.GC.C5c.RedL4e

/-!
# ADR 0065 C5c-4, L4 (part f): the Taylor identity and F-S1 at a rank-one tube (`eq_dA_of_rank`)
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch Risch.GC Risch.GC.C5 Risch.GC.C5b Risch.GC.K Polynomial IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

variable {F : Type} [Field F]

lemma coeff_mul_trunc_of_lt {d t : ℕ} (ht : t < d) (f e : PowerSeries F) :
    PowerSeries.coeff t (f * (PowerSeries.trunc d e : PowerSeries F)) = PowerSeries.coeff t (f * e) := by
  have h := PowerSeries.trunc_trunc_mul (n := d) e f
  have h2 := congrArg (fun p : F[X] => p.coeff t) h
  simp only [PowerSeries.coeff_trunc, if_pos ht] at h2
  rw [mul_comm, h2, mul_comm]

/-- **The Taylor identity.** If `b ≡ λ·ε̃ (mod (x − ξ)^d)` and `deg(xᵃ·b) < d − 1`, then
`Σ_{k<d} [sᵏ]((ξ + s)ᵃ·ε)·[s^{d−1−k}] λ(ξ + s) = 0`. -/
lemma taylor_identity (ξ : F) {d : ℕ} (hd : 1 ≤ d) (a : ℕ) (b lam c : F[X]) (ε : PowerSeries F)
    (hb : b - lam * taylor (-ξ) (PowerSeries.trunc d ε) = (X - C ξ) ^ d * c)
    (hdeg : (X ^ a * b).natDegree < d - 1 ∨ b = 0) :
    ∑ k : Fin d, PowerSeries.coeff (k : ℕ) ((PowerSeries.C ξ + PowerSeries.X) ^ a * ε) *
      (taylor ξ lam).coeff (d - 1 - k) = 0 := by
  classical
  -- `taylor ξ (xᵃ·b)` has no `s^{d−1}` term
  have hL : (taylor ξ (X ^ a * b)).coeff (d - 1) = 0 := by
    rcases hdeg with h | h
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; exact h)
    · rw [h, mul_zero, map_zero, Polynomial.coeff_zero]
  have hb' : X ^ a * b = X ^ a * lam * taylor (-ξ) (PowerSeries.trunc d ε) + X ^ a * ((X - C ξ) ^ d * c) := by
    rw [← hb]; ring
  have hT : taylor ξ (X ^ a * b) = (X + C ξ) ^ a * taylor ξ lam * (PowerSeries.trunc d ε) +
      (X + C ξ) ^ a * (X ^ d * taylor ξ c) := by
    rw [hb', ← taylorAlgHom_apply, map_add, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_sub,
      taylorAlgHom_apply, taylorAlgHom_apply, taylorAlgHom_apply, taylorAlgHom_apply, taylorAlgHom_apply,
      taylor_X, taylor_C, add_sub_cancel_right, taylor_taylor, add_neg_cancel, taylor_zero]
  have h2 : ((X + C ξ) ^ a * (X ^ d * taylor ξ c)).coeff (d - 1) = 0 := by
    rw [mul_left_comm, Polynomial.coeff_X_pow_mul', if_neg (by omega)]
  rw [hT, Polynomial.coeff_add, h2, add_zero] at hL
  -- as a power series coefficient
  have hPS : PowerSeries.coeff (d - 1) (((PowerSeries.C ξ + PowerSeries.X) ^ a * ε) *
      ((taylor ξ lam : F[X]) : PowerSeries F)) = 0 := by
    have hc : ((((X + C ξ) ^ a * taylor ξ lam * PowerSeries.trunc d ε : F[X])) : PowerSeries F) =
        (((X + C ξ) ^ a : F[X]) : PowerSeries F) * ((taylor ξ lam : F[X]) : PowerSeries F) *
          (PowerSeries.trunc d ε : PowerSeries F) := by push_cast; rfl
    have h1 := congrArg (PowerSeries.coeff (d - 1)) hc
    rw [Polynomial.coeff_coe, hL, coeff_mul_trunc_of_lt (by omega)] at h1
    have hA : (((X + C ξ) ^ a : F[X]) : PowerSeries F) = (PowerSeries.C ξ + PowerSeries.X) ^ a := by
      push_cast; rw [add_comm]
    rw [hA] at h1
    have hcomm : (PowerSeries.C ξ + PowerSeries.X) ^ a * ε * ((taylor ξ lam : F[X]) : PowerSeries F) =
        (PowerSeries.C ξ + PowerSeries.X) ^ a * ((taylor ξ lam : F[X]) : PowerSeries F) * ε := by ring
    rw [hcomm]; exact h1.symm
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one,
    Nat.sub_add_cancel hd] at hPS
  rw [← hPS, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_coe]

end Risch.GC.C5c
