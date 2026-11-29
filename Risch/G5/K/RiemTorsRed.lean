import Risch.G5.K.RedPrincipal2
import Risch.G5.K.RedCard

/-!
# ADR 0058 part A S2: reductions of points lie on `C̄`, through `σ₀` (G5 `RiemTorsRed` over `K`)

`main`'s `natDegree_redPoly_eq`, `redPt_onCurve`, `exists_ptsRed_ne`, `ptsRed_onCurve` with the readings
through `σ₀ : K →+* ℚ_[p]` (`natDegree_redPoly_eqσ` at a service prime `R` with `R.Realizes σ₀`).
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Polynomial Risch.GC Risch.GC.K CompPoly IsDedekindDomain Valued

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

section Padic

variable {p : ℕ} [hp : Fact p.Prime] (σ₀ : K →+* ℚ_[p])

local notation "𝕂" => PadicAlgCl p

lemma rd_zeroK : Risch.JacK.rd (0 : 𝕂) = 0 := by
  rw [show (0 : 𝕂) = ((0 : 𝒪[𝕂]) : 𝕂) from rfl, Risch.JacK.rd_coe, map_zero]

/-- **Reductions of points of `C` lie on `C̄`.** -/
lemma redPt_onCurveσ (n : ℕ) (hn : 0 < n) (P : K[X]) (hP : QIntσ σ₀ P) (Q : G5.PtK 𝕂)
    (hQ : G5.onCurveK n (toKKσ (embσ σ₀) P) Q) : G5.onCurveK n (redPolyσ σ₀ P) (G5.redPt Q) := by
  rcases Q with _ | ⟨ξ, η⟩
  · trivial
  · by_cases hξ : ‖ξ‖ ≤ 1
    · rw [show G5.redPt (some (ξ, η)) = some (Risch.JacK.rd ξ, Risch.JacK.rd η) by simp [G5.redPt, hξ]]
      have hint := intPoly_toKKσ σ₀ P hP
      have hev : ‖(toKKσ (embσ σ₀) P).eval ξ‖ ≤ 1 := Risch.JacK.norm_eval_le_one hint hξ
      have hη : ‖η‖ ≤ 1 := by
        by_contra h
        push Not at h
        have : 1 < ‖η ^ n‖ := by rw [norm_pow]; exact one_lt_pow₀ h hn.ne'
        rw [show η ^ n = (toKKσ (embσ σ₀) P).eval ξ from hQ] at this
        exact absurd hev (not_le.2 this)
      show (Risch.JacK.rd η) ^ n = (redPolyσ σ₀ P).eval (Risch.JacK.rd ξ)
      rw [← Risch.JacK.rd_pow hη, show η ^ n = (toKKσ (embσ σ₀) P).eval ξ from hQ,
        Risch.JacK.rd_eval hint hξ]
      rfl
    · rw [show G5.redPt (some (ξ, η)) = none by simp [G5.redPt, hξ]]
      trivial

section Support

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)

lemma exists_ptsRed_neσ (D : Risch.GC.K.Divisor C) (Q : G5.PtK 𝓀[𝕂]) (h : redDivσ σ₀ C f D Q ≠ 0) :
    ∃ v, D v ≠ 0 ∧ ptsRedσ σ₀ C f v Q ≠ 0 := by
  classical
  rw [redDiv_applyσ σ₀ C f D Q D.support subset_rfl] at h
  obtain ⟨v, hv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨v, Finsupp.mem_support_iff.1 hv, right_ne_zero_of_mul hne⟩

/-- The support of `ptsRedσ v` lies on `C̄`. -/
lemma ptsRed_onCurveσ (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (hfi : QIntσ σ₀ (CPolynomial.toPoly f))
    (v : Risch.GC.K.Place C) (Q : G5.PtK 𝓀[𝕂]) (h : ptsRedσ σ₀ C f v Q ≠ 0) :
    G5.onCurveK C.n (redPolyσ σ₀ (CPolynomial.toPoly f)) Q := by
  classical
  have hfin := overPl_finiteσ C hf gw hgw (embσ σ₀) v
  rw [ptsRed_applyσ σ₀ C f v hfin Q] at h
  have hne : (hfin.toFinset.filter fun P => G5.redPt P = Q).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0; rw [h0, Finset.card_empty, Nat.cast_zero] at h; exact h rfl
  obtain ⟨P, hP⟩ := hne
  obtain ⟨hP1, rfl⟩ := Finset.mem_filter.1 hP
  have hon := overPl_onCurveσ C (embσ σ₀) v P (hfin.mem_toFinset.1 hP1)
  exact redPt_onCurveσ σ₀ C.n (by have := two_le_n_of_superFK hf; omega) _ hfi P hon

end Support

end Padic

section Service

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)
include hR

/-- `deg f̄ = deg f` for a `σ₀`-integral `f` with a `p`-unit leading coefficient. -/
lemma natDegree_redPoly_eqσ (P : K[X]) (hlc : pUnitK R (P.coeff P.natDegree) = true) :
    (redPolyσ σ₀ P).natDegree = P.natDegree := by
  refine le_antisymm ?_ (natDegree_redPoly_geσ R hR P hlc)
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [redPolyσ, Risch.JacK.coeff_redP, toKKσ, coeff_map, coeff_eq_zero_of_natDegree_lt hk, map_zero,
    rd_zeroK]

end Service

end Risch.G5.K
