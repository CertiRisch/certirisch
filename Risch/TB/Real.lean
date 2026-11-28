import Risch.TB.SF
import Risch.Analytic.Antideriv

/-!
# ADR 0055 stage 2b: the realization of builder states in the germ field (TB-S8)

Complex exponentials and logarithms on analytic germs (`AnG`, `expAn`), the bridge from ADR 0040's
`cS r` (`E = expAn` on its domain), and the logarithms of germs analytic and nonzero at the point
(the witness generators of alternative (4): `exp θ_u = u` exactly, any branch).
-/

open Filter Topology

noncomputable section

namespace Risch.TB.Real

open Risch Risch.Analytic
open scoped Differential

variable {r : ℝ}

theorem Cset_an {a : M (r : ℂ)} (h : a ∈ Cset r) : a ∈ AnG (r : ℂ) := by
  obtain ⟨f, hf, -, -, -, rfl⟩ := h
  exact ⟨f, hf, rfl⟩

/-- `cS r`'s exponential is `expAn` on its domain. -/
theorem Ec_eq_expAn {a : M (r : ℂ)} (h : a ∈ Cset r) : Ec r a = expAn (r : ℂ) a := by
  obtain ⟨f, hf, u, hu, hfu, rfl⟩ := h
  rw [Ec_mk hf ⟨f, hf, u, hu, hfu, rfl⟩, expAn_mk hf]

theorem cS_E {a : M (r : ℂ)} (h : a ∈ (cS r).A) : (cS r).E a = expAn (r : ℂ) a := Ec_eq_expAn h

theorem cS_A_an {a : M (r : ℂ)} (h : a ∈ (cS r).A) : a ∈ AnG (r : ℂ) := Cset_an h

/-- `cS r`'s logarithm of `p ∈ P` is an analytic logarithm. -/
theorem cS_Lg {p : M (r : ℂ)} (h : p ∈ (cS r).P) :
    (cS r).Lg p ∈ AnG (r : ℂ) ∧ expAn (r : ℂ) ((cS r).Lg p) = p := by
  have hA := (cS r).Lg_mem p h
  refine ⟨cS_A_an hA, ?_⟩
  rw [← cS_E hA]; exact (cS r).E_Lg p h

/-- **Logarithms of germs analytic and nonzero at the point** (the witness generators). -/
theorem exists_log_an {z₀ : ℂ} {g : ℂ → ℂ} (hg : AnalyticAt ℂ g z₀) (h0 : g z₀ ≠ 0) :
    ∃ ℓ ∈ AnG z₀, expAn z₀ ℓ = mk z₀ g hg.meromorphicAt :=
  (branch_exists_iff z₀ _).mpr ⟨g, hg, h0, rfl⟩

/-- The derivative law of `expAn`. -/
theorem expAn_deriv {z₀ : ℂ} {a : M z₀} (ha : a ∈ AnG z₀) :
    (expAn z₀ a)′ = a′ * expAn z₀ a := by
  have h := logDeriv_expAn z₀ ha
  rw [Differential.logDeriv] at h
  have hne := expAn_ne_zero ha
  field_simp at h
  rw [h, mul_comm]

/-- A logarithm's derivative is the logarithmic derivative. -/
theorem log_deriv {z₀ : ℂ} {ℓ u : M z₀} (hℓ : ℓ ∈ AnG z₀) (hu : expAn z₀ ℓ = u) : ℓ′ = u′ / u := by
  have := logDeriv_expAn z₀ hℓ
  rw [hu, Differential.logDeriv] at this
  exact this.symm

end Risch.TB.Real
