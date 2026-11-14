import Risch.JacK.Hermite
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# ADR 0027 K5 (Step 7, Lemma R): the per-disc triangular change of basis

A disc's columns are the first `m` coefficients of `h(c + τ(w))·u(w)` with `τ = w·U`, `U(0) ≠ 0`
(pair discs: `τ = t`, `u = 1/Y`; Weierstrass discs and `∞` in `w = s²`: `u = 2(wU₀)′`). On the
first `m` Taylor coefficients of `h` at `c` this map is triangular with nonzero diagonal, hence onto
(`triMap_surjective`): with T5 (`rank_hermite`) the column map is onto.
-/

open Polynomial

namespace Risch.JacK

variable {k : Type*} [Field k]

/-- The truncated substitution `q ↦ (coeff_i (q(τ)·u))_{i<m}` on polynomials of degree `< m`. -/
noncomputable def triMap (τ u : PowerSeries k) (m : ℕ) : degreeLT k m →ₗ[k] (Fin m → k) where
  toFun q i := PowerSeries.coeff i (aeval τ (q : k[X]) * u)
  map_add' q q' := by ext i; simp [map_add, add_mul]
  map_smul' a q := by
    ext i
    simp only [Submodule.coe_smul, map_smul, smul_mul_assoc, smul_eq_mul,
      RingHom.id_apply, Pi.smul_apply]

/-- Lowest-order term of `q(τ)·u` for `τ = X·U`, `U(0) ≠ 0`, `u(0) ≠ 0`. -/
lemma coeff_aeval_mul_lowest {U u : PowerSeries k} {q : k[X]} {i₀ : ℕ} (hq : ∀ i < i₀, q.coeff i = 0) :
    (∀ i < i₀, PowerSeries.coeff i (aeval (PowerSeries.X * U) q * u) = 0) ∧
      PowerSeries.coeff i₀ (aeval (PowerSeries.X * U) q * u) =
        q.coeff i₀ * PowerSeries.constantCoeff U ^ i₀ * PowerSeries.constantCoeff u := by
  -- `q = X^{i₀} q₁`
  obtain ⟨q₁, rfl⟩ : X ^ i₀ ∣ q := by
    rw [X_pow_dvd_iff]; exact hq
  have e : aeval (PowerSeries.X * U) (X ^ i₀ * q₁) * u =
      PowerSeries.X ^ i₀ * (U ^ i₀ * aeval (PowerSeries.X * U) q₁ * u) := by
    rw [map_mul, map_pow, aeval_X]; ring
  rw [e]
  refine ⟨fun i hi => by rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega)], ?_⟩
  rw [PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff,
    map_mul, map_mul, map_pow]
  have hc : (X ^ i₀ * q₁).coeff i₀ = q₁.coeff 0 := by
    have := coeff_mul_X_pow q₁ i₀ 0
    rwa [zero_add, mul_comm] at this
  rw [hc]
  have : PowerSeries.constantCoeff (aeval (PowerSeries.X * U) q₁) = q₁.coeff 0 := by
    rw [aeval_def, eval₂_eq_sum_range, map_sum, Finset.sum_range_succ', Finset.sum_eq_zero]
    · simp
    · intro i _
      simp [pow_succ, mul_pow]
  rw [this]; ring

/-- **The triangular change of basis is onto.** -/
theorem triMap_surjective {U u : PowerSeries k} (hU : PowerSeries.constantCoeff U ≠ 0)
    (hu : PowerSeries.constantCoeff u ≠ 0) (m : ℕ) :
    Function.Surjective (triMap (PowerSeries.X * U) u m) := by
  have hdim : Module.finrank k (degreeLT k m) = Module.finrank k (Fin m → k) := by
    rw [LinearEquiv.finrank_eq (degreeLTEquiv k m)]
  rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim]
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro q hq0
  by_contra hne
  have hqne : (q : k[X]) ≠ 0 := fun h => hne (Subtype.ext h)
  set i₀ := (q : k[X]).natTrailingDegree
  have hlow : ∀ i < i₀, (q : k[X]).coeff i = 0 := fun i hi => coeff_eq_zero_of_lt_natTrailingDegree hi
  have hi₀ : i₀ < m := by
    have h1 : i₀ ≤ (q : k[X]).natDegree := natTrailingDegree_le_natDegree _
    have h2 := (mem_degreeLT.1 q.2)
    rw [degree_eq_natDegree hqne] at h2
    exact lt_of_le_of_lt h1 (by exact_mod_cast h2)
  have hc := (coeff_aeval_mul_lowest (U := U) (u := u) hlow).2
  have h0 := congrFun hq0 ⟨i₀, hi₀⟩
  simp only [triMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0
  rw [h0] at hc
  have hlc : (q : k[X]).coeff i₀ ≠ 0 := by
    rw [← trailingCoeff]; exact mt trailingCoeff_eq_zero.1 hqne
  exact (mul_ne_zero (mul_ne_zero hlc (pow_ne_zero _ hU)) hu) hc.symm

end Risch.JacK
