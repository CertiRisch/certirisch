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
