import Risch.Rational.Derivation
import Risch.DifferentialAlgebra.Monomial

/-!
# Logarithmic derivatives in `K(x)` are proper

In `K(x)` with `x′ = 1` over constants, `v′/v = p′/p − q′/q` for `v = p/q`,
and `p′q − pq'` has degree below `deg p + deg q`. So a nonzero polynomial is
never a logarithmic derivative (`logDeriv_ne_algebraMap_polynomial`), and is
never the logarithmic derivative of a `K(x)`-radical in characteristic 0
(`not_isLogDerivRadical_algebraMap_polynomial`). The second is the
regularity step for `exp(−x²)` (ADR 0004 D7: `−2x` is not one).
-/

namespace Risch

open Polynomial
open scoped Differential

variable {K : Type*} [Field K]

/-- `deg (p′·q) ≤ deg p + deg q − 1`, including when `p` is constant. -/
lemma natDegree_derivative_mul_le (p q : K[X]) :
    (derivative p * q).natDegree ≤ p.natDegree + q.natDegree - 1 := by
  by_cases hp : p.natDegree = 0
  · rw [derivative_of_natDegree_zero hp, zero_mul, natDegree_zero]
    exact Nat.zero_le _
  · have h1 := natDegree_mul_le (p := derivative p) (q := q)
    have h2 := natDegree_derivative_le p
    omega

variable [Differential K] [Fact (∀ c : K, c′ = 0)]

/-- `(p/1)′ = p′/1`, through the scoped instance. -/
lemma deriv_algebraMap_polynomial (p : K[X]) :
    (algebraMap K[X] (RatFunc K) p)′ = algebraMap K[X] (RatFunc K) (derivative p) :=
  ratDeriv_algebraMap p

/-- In `K(x)`, a nonzero polynomial is not a logarithmic derivative. -/
theorem logDeriv_ne_algebraMap_polynomial (v : RatFunc K) {r : K[X]} (hr : r ≠ 0) :
    Differential.logDeriv v ≠ algebraMap K[X] (RatFunc K) r := by
  intro h
  by_cases hv : v = 0
  · rw [hv, Differential.logDeriv_zero, eq_comm, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
      at h
    exact hr h
  obtain ⟨p, hpd⟩ : ∃ p, p = v.num := ⟨_, rfl⟩
  obtain ⟨q, hqd⟩ : ∃ q, q = v.denom := ⟨_, rfl⟩
  have hp : p ≠ 0 := hpd ▸ RatFunc.num_ne_zero hv
  have hq : q ≠ 0 := hqd ▸ RatFunc.denom_ne_zero v
  have hp' : algebraMap K[X] (RatFunc K) p ≠ 0 := RatFunc.algebraMap_ne_zero hp
  have hq' : algebraMap K[X] (RatFunc K) q ≠ 0 := RatFunc.algebraMap_ne_zero hq
  have hvpq : v = RatFunc.mk p q := by
    rw [RatFunc.mk_eq_div, hpd, hqd, RatFunc.num_div_denom]
  rw [Differential.logDeriv, hvpq] at h
  change ratDeriv (RatFunc.mk p q) / RatFunc.mk p q = _ at h
  rw [ratDeriv_mk p q hq, RatFunc.mk_eq_div] at h
  simp only [ratDerivAux] at h
  -- clear denominators: `p′q − pq′ = r·p·q`
  have key : derivative p * q - p * derivative q = r * p * q := by
    apply IsFractionRing.injective K[X] (RatFunc K)
    simp only [map_sub, map_mul]
    field_simp at h
    linear_combination h
  by_cases hN : p.natDegree + q.natDegree = 0
  · have h0 : derivative p = 0 := derivative_of_natDegree_zero (by omega)
    have h1 : derivative q = 0 := derivative_of_natDegree_zero (by omega)
    rw [h0, h1, zero_mul, mul_zero, sub_zero, eq_comm] at key
    exact mul_ne_zero (mul_ne_zero hr hp) hq key
  · have hle : (derivative p * q - p * derivative q).natDegree ≤
        p.natDegree + q.natDegree - 1 := by
      refine (natDegree_sub_le _ _).trans (max_le (natDegree_derivative_mul_le p q) ?_)
      rw [mul_comm]
      have := natDegree_derivative_mul_le q p
      omega
    rw [key, natDegree_mul (mul_ne_zero hr hp) hq, natDegree_mul hr hp] at hle
    omega

/-- In characteristic 0, a nonzero polynomial is not the logarithmic
derivative of a `K(x)`-radical (Bronstein SI-I Def. 3.4.3, p.97). -/
theorem not_isLogDerivRadical_algebraMap_polynomial [CharZero K] {r : K[X]} (hr : r ≠ 0) :
    ¬ IsLogDerivRadical (algebraMap K[X] (RatFunc K) r) := by
  rintro ⟨n, v, hn, -, h⟩
  refine logDeriv_ne_algebraMap_polynomial v (r := Polynomial.C (n : K) * r) ?_ ?_
  · exact mul_ne_zero (by simpa using hn) hr
  · rw [← h, map_mul, RatFunc.algebraMap_C, map_intCast]

end Risch
