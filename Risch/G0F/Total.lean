import Risch.G0F.Sound
import Risch.NLM.Sound

/-!
# ADR 0031 (G0-F), stage F4: S7 `runG0F_total`

v1's `risch` on `Tower.base` answers `integral` on every `g ∈ ℚ(s)`: never `unknown`
(`risch_ne_unknown_of_logTower`, the base tower is a log tower), never `invalidTower` (in a
realization its meaning denies regularity, but the base tower is regular), never `notElementary` (in a
realization over `AlgebraicClosure ℚ`, `ρ g = psiX(iota g)` has a Liouville form, `hasLF_psiX`, so
an elementary integral, which `notElementary`'s meaning denies). So `ratIntegrals` never fails.
-/

set_option linter.unusedSectionVars false

namespace Risch.G0F

open Risch Risch.Run Risch.G0
open scoped Differential

/-- **v1 on the base tower always answers `integral`.** -/
lemma risch_base_integral (g : Lvl 0) :
    ∃ ic h, risch Tower.base g = .integral ic h := by
  cases hr : risch Tower.base g with
  | integral ic h => exact ⟨ic, h, rfl⟩
  | unknown r =>
    exact absurd hr (risch_ne_unknown_of_logTower Tower.base trivial g r)
  | invalidTower w =>
    obtain ⟨L, _, _, _, ⟨ρ⟩⟩ := exists_realization Tower.base IsRegularTower.base (AlgebraicClosure ℚ)
    have hs := risch_sound Tower.base g ρ
    rw [hr] at hs
    exact absurd IsRegularTower.base hs
  | notElementary =>
    obtain ⟨L, _, _, _, ⟨ρ⟩⟩ := exists_realization Tower.base IsRegularTower.base (AlgebraicClosure ℚ)
    have hs := risch_sound Tower.base g ρ
    rw [hr] at hs
    have : CharZero L :=
      charZero_of_injective_algebraMap (algebraMap (AlgebraicClosure ℚ) L).injective
    have hX : (ρ.ρ (Lvl.x 0))′ = 1 := by
      rw [← ρ.deriv]; simp
    exfalso
    apply (show ¬ HasElementaryIntegralAnyConstants L (ρ.ρ g) from hs)
    rw [Risch.NLM.Core.eq_psiX_iota ρ.const hX ρ.ρ rfl g]
    exact (Risch.Hyp.hasElementaryIntegral_of_hasLF
      (Risch.NLM.Core.hasLF_psiX ρ.const hX _)).anyConstants

lemma ratIntegrals_isSome : ∀ fas : List Factor, ∃ ics, ratIntegrals fas = some ics
  | [] => ⟨[], rfl⟩
  | fa :: fas => by
    obtain ⟨ic, h, hr⟩ := risch_base_integral (gF fa)
    obtain ⟨rest, hrest⟩ := ratIntegrals_isSome fas
    refine ⟨⟨fa, ⟨ic, h⟩⟩ :: rest, ?_⟩
    have h1 : icOf? (risch Tower.base (gF fa)) = some ⟨ic, h⟩ := by rw [hr]; rfl
    simp only [ratIntegrals] at hrest ⊢
    rw [List.mapM_cons, h1, Option.map_some, hrest]
    rfl

/-- **S7 (totality).** A passing certificate is never refused: v1's `risch` answers `integral` on
every `W·X′` (rational integration on `Tower.base`). -/
theorem runG0F_total (prod : G0FInput → Option G0FCert) (inp : G0FInput) (c : G0FCert)
    (hp : prod inp = some c) (hc : checkG0F inp c = true) :
    ∃ ics, runG0F prod inp = .integral c hc ics := by
  obtain ⟨ics, hics⟩ := ratIntegrals_isSome c.factors
  refine ⟨ics, ?_⟩
  unfold runG0F
  rw [hp]
  simp only [hc, dite_true, hics]

end Risch.G0F
