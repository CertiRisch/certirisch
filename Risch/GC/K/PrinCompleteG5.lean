import Risch.GC.K.PrinComplete
import Risch.GC.K.Sep

/-!
# ADR 0058 part A S2: G5 `PrinComplete`'s remaining lemmas over `K`

`main`'s `Risch.G5.PrinComplete` was ported to `Risch.GC.K.PrinComplete` by K0-2b/K0-3 except two
lemmas, which route (a)'s `K`-side closure reaches (ADR 0058 §4, D6): `checkMults_scaleM` (the checker
is the generic `checkMults`, the scaling `scaleM` is `Risch.GC.K.Pad`'s) and
`checkRepOld_of_checkSupp_of` (`checkRepOldK S` on `SuppFacts`). Statements as `main`'s, over `K`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [PerfectField K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open CompPoly

lemma checkMults_scaleM {s : WSuppK K W} {m : Mults} (k : ℤ) (h : checkMults s m = true) :
    checkMults s (scaleM k m) = true := by
  simp only [checkMults, scaleM, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.length_map] at h ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨h1, fun fm hfm => ?_⟩, h3⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hfm
  simp only [List.length_zip, List.length_map] at hj
  have := h2 (s.fins[j]'(by omega), m.fin[j]'(by omega)) (List.mem_iff_getElem.2 ⟨j, by simp; omega, by simp⟩)
  simpa [List.getElem_zip] using this

/-- On a checked support every fibre passes `checkFibreK`, so any replacement's old fibres do. -/
lemma checkRepOld_of_checkSupp_of {C : Curve K} [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] {B : OrderBasis K}
    {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K}
    {s : WSuppK K W} (hs : SuppFacts S C B mc Bi mci s) (r : SRepK K W) :
    checkRepOldK S C B Bi s r = true := by
  have hf := hs.fibs
  have hfi := hs.fibInf
  simp only [checkRepOldK, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true]
  refine ⟨fun i hi => Or.inr ?_, Or.inr hfi⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact hf _ (List.getElem_mem hi)

end Risch.GC.K
