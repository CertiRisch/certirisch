import Risch.GC.Defs

/-!
# G5-D1: `superF`, and the two facts about it the generic chain uses (moved, debt 21 S1)

Moved verbatim (known debt 21, stage S1, 2026-11-26: import surgery) from `Risch/G5/Defs.lean`
(`superF`), `Risch/G5/GoodPrime.lean` (`two_le_n_of_superF`) and `Risch/G5/IntBasis.lean`
(`toPoly_of_superF`, there under `variable (C : Curve) [Fact …]` with `omit [Fact …] in`: the same
binders as here), so that `Risch.GC.K.BaseChange` no longer imports the ℚ G5 chain. Those files import
this one (`Risch/G5/Defs.lean` directly, the others through it).
-/

namespace Risch.G5

open Risch.GC CompPoly

/-- **G5-D1.** `C` is `yⁿ − f(x)`: `low = [−f, 0, …, 0]`. Returns `f`. -/
def superF (C : Curve) : Option PQ :=
  if C.Valid && (C.low.drop 1).all (· == 0) then some (-(C.low.getD 0 0)) else none

lemma two_le_n_of_superF {C : Curve} {f : PQ} (hf : superF C = some f) : 2 ≤ C.n := by
  unfold superF at hf
  split_ifs at hf with h
  simp only [Bool.and_eq_true, Curve.Valid, decide_eq_true_eq, beq_iff_eq] at h
  exact h.1.1

section Curve

open Polynomial

variable (C : Curve)

/-- On `yⁿ = f`, `C.toPoly = Yⁿ − f`. -/
lemma toPoly_of_superF {f : PQ} (hf : superF C = some f) :
    C.toPoly = X ^ C.n - Polynomial.C (CPolynomial.toPoly f) := by
  unfold superF at hf
  split_ifs at hf with h
  simp only [Option.some.injEq] at hf
  subst hf
  simp only [Bool.and_eq_true, Curve.Valid, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨hn, hlen⟩, hz⟩ := h
  unfold Curve.toPoly
  rw [sub_eq_add_neg, ← Polynomial.C_neg]
  congr 1
  rw [Finset.sum_eq_single 0]
  · simp [List.getD_eq_getElem?_getD]
  · intro i hi hi0
    rw [Finset.mem_range] at hi
    have hil : i < C.low.length := by omega
    have hmem : C.low[i] ∈ C.low.drop 1 := by
      rw [List.mem_iff_getElem]
      refine ⟨i - 1, by simp; omega, ?_⟩
      rw [List.getElem_drop]
      congr 1
      omega
    rw [List.getD_eq_getElem _ _ hil, hz _ hmem]
    simp
  · intro h0; simp at h0; omega

end Curve

end Risch.G5
