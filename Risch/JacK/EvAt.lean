import Risch.JacK.NewtonPoly
import Risch.JacK.DistRoots
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation

/-!
# ADR 0027 K3 (M-1): evaluating `ℤ_p⟦t⟧` at an algebraic point of the open unit disc

`ℚ̄_p` is not complete, so a power series over `ℤ_p` is evaluated at an algebraic `β` (`‖β‖ < 1`)
through Weierstrass division: for a distinguished `m ∈ ℤ_p[t]` with `m(β) = 0`,
`ℤ_p⟦t⟧ → ℤ_p⟦t⟧⧸(m) ≃ ℤ_p[t]⧸(m) → ℚ̄_p` (Mathlib's
`Polynomial.IsDistinguishedAt.algEquivQuotient`, then `aeval β`). This ring hom (`evAt`) agrees
with polynomial evaluation (`evAt_coe`). It transports the realization's orders at algebraic points
to the disc series (M-1), as the library's `evz` does at rational points.
-/

open Polynomial

namespace Risch.JacK

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- **Evaluation at an algebraic point** `β` with `m(β) = 0`, `m` distinguished. -/
noncomputable def evAt (m : ℤ_[p][X]) (hm : m.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) (β : 𝕂)
    (hβ : aeval β m = 0) : PowerSeries ℤ_[p] →ₐ[ℤ_[p]] 𝕂 :=
  (Ideal.Quotient.liftₐ (Ideal.span {m}) (aeval β) (fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, hβ, mul_zero])).comp
    (hm.algEquivQuotient.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℤ_[p] _))

lemma evAt_coe (m : ℤ_[p][X]) (hm : m.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) (β : 𝕂)
    (hβ : aeval β m = 0) (r : ℤ_[p][X]) : evAt m hm β hβ (r : PowerSeries ℤ_[p]) = aeval β r := by
  have : hm.algEquivQuotient.symm (Ideal.Quotient.mk _ (r : PowerSeries ℤ_[p])) =
      Ideal.Quotient.mk _ r := by
    rw [AlgEquiv.symm_apply_eq]; rfl
  simp only [evAt, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.liftₐ_apply]
  erw [this, Ideal.Quotient.lift_mk]

section Props

variable {m : Polynomial ℤ_[p]} (hm : m.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]))
  {β : PadicAlgCl p} (hβ : aeval β m = 0)
include hm hβ

/-- `evAt` through any remainder: `G = m·q + r` gives `evAt G = r(β)`. -/
lemma evAt_eq_of_eq {G q : PowerSeries ℤ_[p]} {r : ℤ_[p][X]}
    (h : G = (m : PowerSeries ℤ_[p]) * q + r) : evAt m hm β hβ G = aeval β r := by
  rw [h, map_add, map_mul, evAt_coe, evAt_coe, hβ, zero_mul, zero_add]

/-- A multiple of `m` evaluates to `0`. -/
lemma evAt_eq_zero_of_dvd {G : PowerSeries ℤ_[p]} (h : (m : PowerSeries ℤ_[p]) ∣ G) :
    evAt m hm β hβ G = 0 := by
  obtain ⟨q, rfl⟩ := h
  rw [map_mul, evAt_coe, hβ, zero_mul]

/-- **Values are integral, and reduce like the constant coefficient** (`‖β‖ < 1`). -/
lemma evAt_integral (hβ1 : ‖β‖ < 1) (hdeg : 1 ≤ m.natDegree) (G : PowerSeries ℤ_[p]) :
    ‖evAt m hm β hβ G‖ ≤ 1 ∧
      rd (evAt m hm β hβ G) = rd (algebraMap ℤ_[p] 𝕂 (PowerSeries.constantCoeff G)) := by
  have hg : (m : PowerSeries ℤ_[p]).map (IsLocalRing.residue ℤ_[p]) ≠ 0 := by
    intro h0
    have h1 : (m : PowerSeries ℤ_[p]).map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal ℤ_[p])) = 0 :=
      h0
    rw [← Polynomial.polynomial_map_coe, hm.map_eq_X_pow, Polynomial.coe_pow, Polynomial.coe_X] at h1
    exact pow_ne_zero _ PowerSeries.X_ne_zero h1
  obtain ⟨q, r, -, hqr⟩ := PowerSeries.exists_isWeierstrassDivision (f := G) hg
  rw [evAt_eq_of_eq hm hβ hqr]
  -- `r(β) = r₀ + β·(…)`, all integral
  have hzp : ∀ z : ℤ_[p], ‖algebraMap ℤ_[p] 𝕂 z‖ ≤ 1 := fun z => by
    rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] 𝕂, norm_algebraMap']; exact z.2
  have hev : aeval β r = algebraMap ℤ_[p] 𝕂 (r.coeff 0) +
      β * ∑ i ∈ Finset.range r.natDegree, algebraMap ℤ_[p] 𝕂 (r.coeff (i + 1)) * β ^ i := by
    rw [aeval_eq_sum_range, Finset.sum_range_succ', Finset.mul_sum]
    simp only [pow_zero, Algebra.smul_def, mul_one, pow_succ]
    rw [add_comm]; congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  have hsum : ‖∑ i ∈ Finset.range r.natDegree, algebraMap ℤ_[p] 𝕂 (r.coeff (i + 1)) * β ^ i‖ ≤ 1 :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by
      rw [norm_mul, norm_pow]
      exact mul_le_one₀ (hzp _) (by positivity) (pow_le_one₀ (norm_nonneg _) hβ1.le)
  have hβs : ‖β * ∑ i ∈ Finset.range r.natDegree, algebraMap ℤ_[p] 𝕂 (r.coeff (i + 1)) * β ^ i‖ < 1 := by
    rw [norm_mul]
    calc ‖β‖ * _ ≤ ‖β‖ * 1 := mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hβ1
  rw [hev]
  refine ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hzp _) hβs.le), ?_⟩
  rw [rd_add (hzp _) hβs.le, (rd_eq_zero_iff hβs.le).2 hβs, add_zero]
  -- `r₀ ≡ G₀ (mod p)`: `G₀ − r₀ = m₀·q₀` with `m₀ ∈ (p)`
  have h0 := congrArg PowerSeries.constantCoeff hqr
  have hc : PowerSeries.constantCoeff (m : PowerSeries ℤ_[p]) = m.coeff 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
  have hcr : PowerSeries.constantCoeff (r : PowerSeries ℤ_[p]) = r.coeff 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
  rw [map_add, map_mul, hc, hcr] at h0
  have hm0 : ‖algebraMap ℤ_[p] 𝕂 (m.coeff 0 * PowerSeries.constantCoeff q)‖ < 1 := by
    rw [map_mul, norm_mul]
    have h1 := norm_coeff_lt_of_mem_max (hm.mem (by omega : 0 < m.natDegree))
    calc _ ≤ ‖algebraMap ℤ_[p] 𝕂 (m.coeff 0)‖ * 1 := mul_le_mul_of_nonneg_left (hzp _) (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact h1
  rw [h0, map_add, rd_add hm0.le (hzp _), (rd_eq_zero_iff hm0.le).2 hm0, zero_add]

end Props

end Risch.JacK
