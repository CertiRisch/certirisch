import Risch.JacK.Residue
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

end Risch.JacK
