import Risch.GC.C5.Defs

/-!
# ADR 0065 C5a-S1: good reduction is the normalization's (HC4, §10.7 (c))

`goodRedC p = true` gives the reduced curve absolutely irreducible (C1's acceptance soundness over any field,
`accept_sound_any`, D-C5-2) and the reduced basis spanning the integral closure of `𝔽_p[x]`
(`span_eq_integralClosure_red`, O4).
-/

open CompPoly Risch Risch.GC

namespace Risch.GC.C5

/-- **C5a-S1 (soundness of HC4).** -/
theorem goodRedC_sound (q : ℕ) [Fact q.Prime] (C : Curve ℚ) (B : OrderBasis ℚ) (mc : MaxCert ℚ) (Bi : OrderBasis ℚ)
    (mci : MaxCert ℚ) (δ : List ℤ) (h : goodRedC q C B mc Bi mci δ = true) :
    ∃ C' B' mc', redC q C = some C' ∧ redB q B = some B' ∧ redMC q mc = some mc' ∧
      Irreducible (C'.toPoly.map (Polynomial.mapRingHom (algebraMap (ZMod q) (AlgebraicClosure (ZMod q))))) ∧
      B'.spanR C' = (integralClosure (Polynomial (ZMod q)) (FF C')).toSubmodule := by
  unfold goodRedC at h
  rcases hC : redC q C with _ | C' <;> rcases hB : redB q B with _ | B' <;> rcases hmc : redMC q mc with _ | mc' <;>
    rcases hBi : redB q Bi with _ | Bi' <;> rcases hmci : redMC q mci with _ | mci' <;>
    simp only [hC, hB, hmc, hBi, hmci, reduceCtorEq] at h
  refine ⟨C', B', mc', rfl, rfl, rfl, Risch.GC.AC.accept_sound_any C' B' mc' Bi' mci' δ h, ?_⟩
  have hmax : checkMax C' B' mc' = true := by
    unfold Risch.GC.AC.checkAccept at h
    simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1
  exact Risch.GC.KR.span_eq_integralClosure_red C' B' mc' hmax

end Risch.GC.C5
