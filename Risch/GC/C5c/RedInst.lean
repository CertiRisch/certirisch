import Risch.GC.C5c.Defs
import Risch.GC.C5.Sound
import Risch.GC.R2RefuseSound
import Risch.GC.CheckMap

/-!
# ADR 0065 C5c-1: the reduced curve's instances from `goodRedC` (§19.5)

`goodRedC p` gives the reduced curve's absolute irreducibility (C5a-S1) and its reduced `checkMax` over `ZMod p`.
Mapped to `𝔽̄_p` (`toPoly_mapC`, `checkMax_map`), these give `Irreducible (redCurve p C).toPolyK` (Gauss, `F` monic)
and, through L0 (`isSeparable_of_checkMax`), separability of `FF (redCurve p C)` over `𝔽̄_p(x)`. They discharge
`torsion_iff_red_C`'s instance hypotheses.
-/

namespace Risch.GC.C5c

open CompPoly Risch.GC Risch.GC.C5

variable (p : ℕ) [Fact p.Prime] (C : Curve ℚ) {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ}

/-- The reductions behind `goodRedC`, with the reduced `checkMax`. -/
lemma goodRedC_data (h : goodRedC p C B mc Bi mci δ = true) :
    ∃ C' B' mc', redC p C = some C' ∧ redB p B = some B' ∧ redMC p mc = some mc' ∧ checkMax C' B' mc' = true := by
  have h0 := h
  unfold goodRedC at h
  rcases hC : redC p C with _ | C' <;> rcases hB : redB p B with _ | B' <;> rcases hmc : redMC p mc with _ | mc' <;>
    rcases hBi : redB p Bi with _ | Bi' <;> rcases hmci : redMC p mci with _ | mci' <;>
    simp only [hC, hB, hmc, hBi, hmci, reduceCtorEq] at h
  refine ⟨C', B', mc', rfl, rfl, rfl, ?_⟩
  unfold Risch.GC.AC.checkAccept at h
  simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1

/-- **The reduced curve is irreducible over `𝔽̄_p(x)`.** -/
theorem fact_redCurve (h : goodRedC p C B mc Bi mci δ = true) : Irreducible (redCurve p C).toPolyK := by
  obtain ⟨C', B', mc', hC, -, -, hirr, -⟩ := goodRedC_sound p C B mc Bi mci δ h
  have hR : redCurve p C = CM.mapC (algebraMap (ZMod p) (Kbar p)) C' := by
    unfold redCurve; rw [hC]
  have h1 : Irreducible (redCurve p C).toPoly := by rw [hR, Risch.GC.R2.toPoly_mapC]; exact hirr
  exact (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map (Risch.GC.K.toPoly_monic _)).1 h1

/-- **The reduced function field is separable over `𝔽̄_p(x)`** (§19.3, L0 on the mapped certificate). -/
theorem sep_redCurve (h : goodRedC p C B mc Bi mci δ = true) [Fact (Irreducible (redCurve p C).toPolyK)] :
    Algebra.IsSeparable (RatFunc (Kbar p)) (FF (redCurve p C)) := by
  obtain ⟨C', B', mc', hC, -, -, hmax⟩ := goodRedC_data p C h
  have hR : redCurve p C = CM.mapC (algebraMap (ZMod p) (Kbar p)) C' := by
    unfold redCurve; rw [hC]
  have hm : checkMax (CM.mapC (algebraMap (ZMod p) (Kbar p)) C') (CM.mapB (algebraMap (ZMod p) (Kbar p)) B')
      (CM.mapMC (algebraMap (ZMod p) (Kbar p)) mc') = true := by
    rw [CM.checkMax_map]; exact hmax
  revert hm
  rw [← hR]
  intro hm
  exact Risch.GC.K.isSeparable_of_checkMax _ _ _ hm

end Risch.GC.C5c
