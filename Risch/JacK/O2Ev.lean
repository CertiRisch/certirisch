import Risch.JacK.O2
import Risch.JacK.EvAt

/-!
# ADR 0027 K1b: evaluating `𝒪₂⟦t⟧` at an algebraic point of the open unit disc

The copy of `EvAt.lean` over `𝒪₂ = QP2.R` (a complete local ring, `O2.lean`) in place of `ℤ_p`:
`evAt2 m hm β hβ : 𝒪₂⟦t⟧ → 𝕂` through Weierstrass division by a distinguished `m` with `m(β) = 0`.
-/

open Polynomial

namespace Risch.JacK.O2

variable {p : ℕ} [hp : Fact p.Prime] {Q : QP2 p}

local notation "𝕂" => PadicAlgCl p

open Risch.JacK (rd rd_add rd_eq_zero_iff)

/-- **Evaluation at an algebraic point** `β` with `m(β) = 0`, `m` distinguished. -/
noncomputable def evAt2 (m : Polynomial Q.R) (hm : m.IsDistinguishedAt (IsLocalRing.maximalIdeal Q.R)) (β : 𝕂)
    (hβ : aeval β m = 0) : PowerSeries Q.R →ₐ[Q.R] 𝕂 :=
  (Ideal.Quotient.liftₐ (Ideal.span {m}) (aeval β) (fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, hβ, mul_zero])).comp
    (hm.algEquivQuotient.symm.toAlgHom.comp (Ideal.Quotient.mkₐ Q.R _))

lemma evAt2_coe (m : Polynomial Q.R) (hm : m.IsDistinguishedAt (IsLocalRing.maximalIdeal Q.R)) (β : 𝕂)
    (hβ : aeval β m = 0) (r : Polynomial Q.R) : evAt2 m hm β hβ (r : PowerSeries Q.R) = aeval β r := by
  have : hm.algEquivQuotient.symm (Ideal.Quotient.mk _ (r : PowerSeries Q.R)) =
      Ideal.Quotient.mk _ r := by
    rw [AlgEquiv.symm_apply_eq]; rfl
  simp only [evAt2, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.liftₐ_apply]
  erw [this, Ideal.Quotient.lift_mk]

section Props

variable {m : Polynomial Q.R} (hm : m.IsDistinguishedAt (IsLocalRing.maximalIdeal Q.R))
  {β : PadicAlgCl p} (hβ : aeval β m = 0)
include hm hβ

/-- `evAt2` through any remainder: `G = m·q + r` gives `evAt2 G = r(β)`. -/
lemma evAt2_eq_of_eq {G q : PowerSeries Q.R} {r : Polynomial Q.R}
    (h : G = (m : PowerSeries Q.R) * q + r) : evAt2 m hm β hβ G = aeval β r := by
  rw [h, map_add, map_mul, evAt2_coe, evAt2_coe, hβ, zero_mul, zero_add]

/-- A multiple of `m` evaluates to `0`. -/
lemma evAt2_eq_zero_of_dvd {G : PowerSeries Q.R} (h : (m : PowerSeries Q.R) ∣ G) :
    evAt2 m hm β hβ G = 0 := by
  obtain ⟨q, rfl⟩ := h
  rw [map_mul, evAt2_coe, hβ, zero_mul]

/-- **Values are integral, and reduce like the constant coefficient** (`‖β‖ < 1`). -/
lemma evAt2_integral (hβ1 : ‖β‖ < 1) (hdeg : 1 ≤ m.natDegree) (G : PowerSeries Q.R) :
    ‖evAt2 m hm β hβ G‖ ≤ 1 ∧
      rd (evAt2 m hm β hβ G) = rd (algebraMap Q.R 𝕂 (PowerSeries.constantCoeff G)) := by
  have hg : (m : PowerSeries Q.R).map (IsLocalRing.residue Q.R) ≠ 0 := by
    intro h0
    have h1 : (m : PowerSeries Q.R).map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal Q.R)) = 0 :=
      h0
    rw [← Polynomial.polynomial_map_coe, hm.map_eq_X_pow, Polynomial.coe_pow, Polynomial.coe_X] at h1
    exact pow_ne_zero _ PowerSeries.X_ne_zero h1
  obtain ⟨q, r, -, hqr⟩ := PowerSeries.exists_isWeierstrassDivision (f := G) hg
  rw [evAt2_eq_of_eq hm hβ hqr]
  -- `r(β) = r₀ + β·(…)`, all integral
  have hzp : ∀ z : Q.R, ‖algebraMap Q.R 𝕂 z‖ ≤ 1 := fun z => Q.norm_le_one z
  have hev : aeval β r = algebraMap Q.R 𝕂 (r.coeff 0) +
      β * ∑ i ∈ Finset.range r.natDegree, algebraMap Q.R 𝕂 (r.coeff (i + 1)) * β ^ i := by
    rw [aeval_eq_sum_range, Finset.sum_range_succ', Finset.mul_sum]
    simp only [pow_zero, Algebra.smul_def, mul_one, pow_succ]
    rw [add_comm]; congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  have hsum : ‖∑ i ∈ Finset.range r.natDegree, algebraMap Q.R 𝕂 (r.coeff (i + 1)) * β ^ i‖ ≤ 1 :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by
      rw [norm_mul, norm_pow]
      exact mul_le_one₀ (hzp _) (by positivity) (pow_le_one₀ (norm_nonneg _) hβ1.le)
  have hβs : ‖β * ∑ i ∈ Finset.range r.natDegree, algebraMap Q.R 𝕂 (r.coeff (i + 1)) * β ^ i‖ < 1 := by
    rw [norm_mul]
    calc ‖β‖ * _ ≤ ‖β‖ * 1 := mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hβ1
  rw [hev]
  refine ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hzp _) hβs.le), ?_⟩
  rw [rd_add (hzp _) hβs.le, (rd_eq_zero_iff hβs.le).2 hβs, add_zero]
  -- `r₀ ≡ G₀ (mod p)`: `G₀ − r₀ = m₀·q₀` with `m₀ ∈ (p)`
  have h0 := congrArg PowerSeries.constantCoeff hqr
  have hc : PowerSeries.constantCoeff (m : PowerSeries Q.R) = m.coeff 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
  have hcr : PowerSeries.constantCoeff (r : PowerSeries Q.R) = r.coeff 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
  rw [map_add, map_mul, hc, hcr] at h0
  have hm0 : ‖algebraMap Q.R 𝕂 (m.coeff 0 * PowerSeries.constantCoeff q)‖ < 1 := by
    rw [map_mul, norm_mul]
    have h1 : ‖algebraMap Q.R 𝕂 (m.coeff 0)‖ < 1 :=
      (Q.mem_nonunits_iff' _).1 ((IsLocalRing.mem_maximalIdeal _).1 (hm.mem (by omega : 0 < m.natDegree)))
    calc _ ≤ ‖algebraMap Q.R 𝕂 (m.coeff 0)‖ * 1 := mul_le_mul_of_nonneg_left (hzp _) (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact h1
  rw [h0, map_add, rd_add hm0.le (hzp _), (rd_eq_zero_iff hm0.le).2 hm0, zero_add]

end Props

end Risch.JacK.O2
