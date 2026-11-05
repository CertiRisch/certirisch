import Risch.Run.RemPolySpec
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# The stages before IPP never fail on regular log towers (ADR 0005 P10c, Appendix I v2 §8,
rows 5–8)

`logStage_ne_err` (signed off; status 9: the `hreg'` it already had now feeds
`logPartB_rem_poly`). Row 5: the log part succeeds (`logPartB_isSome`); row 6: its root sums pass
`rootOkG` (`logPartB_roots_ok`); rows 7–8: the remainder is a polynomial in the model over
`AlgebraicClosure ℚ` (`logPartB_rem_poly`), so `ippEntryX` enters it (`ippEntryX_isSome`).
-/

namespace Risch.Run

open Polynomial
open scoped Differential

/-- **The stages before IPP never fail**, on any regular tower (no `IsLogTower`; P11b statements v3
review I-2), for every factor source (rows 5–8). -/
theorem logStage_ne_err_any {n : ℕ} (T : Tower n) (hreg : IsRegularTower T)
    (u : Lvl n) (hu : u ≠ 0) (hreg' : IsRegularTower (T.snoc (.log u hu))) (f : Lvl (n + 1))
    (Rs : Poly ℚ → List (Poly ℚ)) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    logStageB (T.D u / u) Rs f ≠ .err := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  erw [logStageB_eq]
  split_ifs with hc
  · exact fun h => by cases h
  · have hmon : 0 < (logInputs (T.D u / u) f).2.2.1.natDegree →
        monicConstB (logInputs (T.D u / u) f).2.2.2 = true := fun hd => by
      by_contra hm
      exact hc ⟨hd, by simpa using hm⟩
    split
    · rename_i r hF
      obtain ⟨_, _, _, rfl, -⟩ := logStageFast_spec _ _ _ _ hF
      exact fun h => by cases h
    unfold logStageTail logStageTailH
    obtain ⟨⟨logs, roots⟩, hp⟩ :=
      Option.isSome_iff_exists.mp (logPartB_isSome T hreg (T.D u / u) f Rs hmon)
    rw [hp]
    simp only
    have hok := logPartB_roots_ok (fun x q hx => lvlToRat_sound n x q hx) (T.D u / u) f Rs logs
      roots hp
    let _ : Differential (Frac (Lvl n)) := ⟨Frac.derivation (CompPoly.CPolynomial.C (T.D u / u))⟩
    rw [show roots.all rootOkG = true by simpa [List.all_eq_true] using hok]
    simp only [Bool.true_eq_false, ↓reduceIte]
    have hrem := logPartB_rem_poly T hreg u hu hreg' f Rs logs roots (AlgebraicClosure ℚ) hmon hp
    obtain ⟨p, hp'⟩ := Option.isSome_iff_exists.mp
      (ippEntryX_isSome (emb (AlgebraicClosure ℚ) n) (logRem (T.D u / u) f logs roots).1 hrem)
    erw [hp']
    exact fun h => by cases h

set_option linter.unusedVariables false in
/-- **The stages before IPP never fail**, for every factor source (rows 5–8). `hT` is unused (it
is `logStage_ne_err_any`) but kept with its signed-off name (v0.5 review L-2). -/
theorem logStage_ne_err {n : ℕ} (T : Tower n) (hT : T.IsLogTower) (hreg : IsRegularTower T)
    (u : Lvl n) (hu : u ≠ 0) (hreg' : IsRegularTower (T.snoc (.log u hu))) (f : Lvl (n + 1))
    (Rs : Poly ℚ → List (Poly ℚ)) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    logStageB (T.D u / u) Rs f ≠ .err :=
  logStage_ne_err_any T hreg u hu hreg' f Rs

end Risch.Run
