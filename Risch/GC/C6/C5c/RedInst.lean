import Risch.GC.C5c.RedInst
import Risch.GC.C6.C5c.Defs

/-!
# ADR 0065 C6-7c: the reduced curve's instances from `goodRedCK` (C5c's `RedInst` over `K`)

`goodRedCK_sound` is C5a-S1 (`goodRedC_sound`) for C6-7a's `goodRedCK`; `fact_redCurveK` and `sep_redCurveK`
discharge `torsion_iff_red_C_K`'s instance hypotheses.
-/

namespace Risch.GC.C5c.OverK

open CompPoly Risch.GC Risch.GC.C6 Risch.GC.C5c

variable {K : Type} [Field K] [DecidableEq K]

variable (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (C : Curve K) {B Bi : OrderBasis K} {mc mci : MaxCert K}
  {δ : List ℤ}

/-- **C5a-S1 over `K`.** -/
theorem goodRedCK_sound (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (δ : List ℤ)
    (h : goodRedCK R C B mc Bi mci δ = true) :
    ∃ C' B' mc', redCK R C = some C' ∧ redBK R B = some B' ∧ redMCK R mc = some mc' ∧
      Irreducible (C'.toPoly.map (Polynomial.mapRingHom (algebraMap (ZMod R.p) (AlgebraicClosure (ZMod R.p))))) ∧
      B'.spanR C' = (integralClosure (Polynomial (ZMod R.p)) (FF C')).toSubmodule := by
  unfold goodRedCK at h
  rcases hC : redCK R C with _ | C' <;> rcases hB : redBK R B with _ | B' <;> rcases hmc : redMCK R mc with _ | mc' <;>
    rcases hBi : redBK R Bi with _ | Bi' <;> rcases hmci : redMCK R mci with _ | mci' <;>
    simp only [hC, hB, hmc, hBi, hmci, reduceCtorEq] at h
  refine ⟨C', B', mc', rfl, rfl, rfl, Risch.GC.AC.accept_sound_any C' B' mc' Bi' mci' δ h, ?_⟩
  have hmax : checkMax C' B' mc' = true := by
    unfold Risch.GC.AC.checkAccept at h
    simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1
  exact Risch.GC.KR.span_eq_integralClosure_red C' B' mc' hmax

/-- The reductions behind `goodRedCK`, with the reduced `checkMax`. -/
lemma goodRedCK_data (h : goodRedCK R C B mc Bi mci δ = true) :
    ∃ C' B' mc', redCK R C = some C' ∧ redBK R B = some B' ∧ redMCK R mc = some mc' ∧
      checkMax C' B' mc' = true := by
  unfold goodRedCK at h
  rcases hC : redCK R C with _ | C' <;> rcases hB : redBK R B with _ | B' <;> rcases hmc : redMCK R mc with _ | mc' <;>
    rcases hBi : redBK R Bi with _ | Bi' <;> rcases hmci : redMCK R mci with _ | mci' <;>
    simp only [hC, hB, hmc, hBi, hmci, reduceCtorEq] at h
  refine ⟨C', B', mc', rfl, rfl, rfl, ?_⟩
  unfold Risch.GC.AC.checkAccept at h
  simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1

/-- **The reduced curve is irreducible over `𝔽̄_p(x)`.** -/
theorem fact_redCurveK (h : goodRedCK R C B mc Bi mci δ = true) : Irreducible (redCurveK R C).toPolyK := by
  obtain ⟨C', B', mc', hC, -, -, hirr, -⟩ := goodRedCK_sound R C B mc Bi mci δ h
  have hR : redCurveK R C = CM.mapC (algebraMap (ZMod R.p) (Kbar R.p)) C' := by
    unfold redCurveK; rw [hC]
  have h1 : Irreducible (redCurveK R C).toPoly := by rw [hR, Risch.GC.R2.toPoly_mapC]; exact hirr
  exact (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map (Risch.GC.K.toPoly_monic _)).1 h1

/-- **The reduced function field is separable over `𝔽̄_p(x)`.** -/
theorem sep_redCurveK (h : goodRedCK R C B mc Bi mci δ = true) [Fact (Irreducible (redCurveK R C).toPolyK)] :
    Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C)) := by
  obtain ⟨C', B', mc', hC, -, -, hmax⟩ := goodRedCK_data R C h
  have hR : redCurveK R C = CM.mapC (algebraMap (ZMod R.p) (Kbar R.p)) C' := by
    unfold redCurveK; rw [hC]
  have hm : checkMax (CM.mapC (algebraMap (ZMod R.p) (Kbar R.p)) C') (CM.mapB (algebraMap (ZMod R.p) (Kbar R.p)) B')
      (CM.mapMC (algebraMap (ZMod R.p) (Kbar R.p)) mc') = true := by
    rw [CM.checkMax_map]; exact hmax
  revert hm
  rw [← hR]
  intro hm
  exact Risch.GC.K.isSeparable_of_checkMax _ _ _ hm

end Risch.GC.C5c.OverK
