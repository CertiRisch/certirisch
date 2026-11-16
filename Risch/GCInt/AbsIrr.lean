import Risch.GCInt.GI1
import Mathlib.RingTheory.Polynomial.IsIntegral

/-!
# ADR 0032 stage GI2: toward GI-S1 (absolute irreducibility)

Step 1 of GI-S1's route (the exact constant field, ADR 0029 D-S10): an irreducible polynomial over
`ℚ` stays irreducible over `FF C` when `FF C` has a rational place. A monic factor of `m` over
`FF C` has coefficients integral over `ℚ` (`Polynomial.isIntegral_coeff_of_dvd`), hence rational
(D-S10), so it descends to a factor of `m` over `ℚ`.
-/

set_option linter.unusedSectionVars false

open Polynomial

namespace Risch.GCInt

open Risch.GC

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

/-- A monic factor of `m.map` over `FF C` (a rational place given) comes from `ℚ[Z]`. -/
lemma lifts_of_dvd_map (A : Place C) (hA : Place.IsRational C A) {m : ℚ[X]} (hmon : m.Monic)
    {q : (FF C)[X]} (hq : q.Monic) (hd : q ∣ m.map (algebraMap ℚ (FF C))) :
    ∃ q₀ : ℚ[X], q₀.map (algebraMap ℚ (FF C)) = q ∧ q₀.Monic := by
  have hl : q ∈ Polynomial.lifts (algebraMap ℚ (FF C)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    have hi := Polynomial.isIntegral_coeff_of_dvd m q hmon hq hd i
    obtain ⟨r, hr⟩ := constField_eq_rat C A hA (q.coeff i) hi.isAlgebraic
    exact ⟨r, hr.symm⟩
  obtain ⟨q₀, h1, -, h3⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hq
  exact ⟨q₀, h1, h3⟩

/-- **GI-S1, step 1.** With a rational place, an irreducible monic `m ∈ ℚ[Z]` stays irreducible
over `FF C`. -/
theorem irreducible_map_FF (A : Place C) (hA : Place.IsRational C A) {m : ℚ[X]} (hm : Irreducible m)
    (hmon : m.Monic) : Irreducible (m.map (algebraMap ℚ (FF C))) := by
  have hinj : Function.Injective (algebraMap ℚ (FF C)) := (algebraMap ℚ (FF C)).injective
  rw [(hmon.map _).irreducible_iff_natDegree]
  refine ⟨fun h1 => ?_, fun f g hf hg hfg => ?_⟩
  · have : m = 1 := by
      apply Polynomial.map_injective _ hinj
      rw [h1, Polynomial.map_one]
    exact hm.not_isUnit (this ▸ isUnit_one)
  · obtain ⟨f₀, rfl, hf₀⟩ := lifts_of_dvd_map C A hA hmon hf ⟨g, hfg.symm⟩
    obtain ⟨g₀, rfl, hg₀⟩ := lifts_of_dvd_map C A hA hmon hg ⟨_, (mul_comm _ _).trans hfg |>.symm⟩
    have hfg₀ : f₀ * g₀ = m := Polynomial.map_injective _ hinj (by rw [Polynomial.map_mul, hfg])
    rw [Polynomial.natDegree_map, Polynomial.natDegree_map]
    rcases hm.isUnit_or_isUnit hfg₀.symm with hu | hu
    · left; rw [hf₀.eq_one_of_isUnit hu, natDegree_one]
    · right; rw [hg₀.eq_one_of_isUnit hu, natDegree_one]

end Risch.GCInt
