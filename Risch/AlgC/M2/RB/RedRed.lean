import Risch.AlgC.M1.Red

/-!
# ADR 0058 part B, B5: `red` is idempotent

`(red inp).num` has length `n`, and `yreduce` returns a length-`n` list unchanged. Used at M2-S1: the R-B
path reads `J = red inp` (the fix of 2026-12-01), and `resFactors J` is `resFactors inp`.
-/

namespace Risch.AlgC.M1

open Risch.GC

lemma yreduce_of_length {K : Type} [Field K] [DecidableEq K] (n : ℕ) (low u : List (Poly K)) (hu : u.length = n) :
    yreduce n low u = u := by
  unfold yreduce
  simp only [hu, Nat.sub_self, List.range_zero, List.foldl_nil]
  refine List.ext_getElem (by simp [hu]) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range, lget]
  exact List.getD_eq_getElem _ _ h2

theorem red_red (inp : AlgInput) : red (red inp) = red inp := by
  unfold red
  congr 1
  exact yreduce_of_length _ _ _ (by unfold yreduce; simp)

end Risch.AlgC.M1
