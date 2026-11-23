import Risch.AlgC.M1.PrinKer
import Risch.AlgC.M1.PrinLin

/-!
# ADR 0054 stage M1e: `prinOf`'s matrix is `condAll` of the combination (M1-S11 completeness)

`(A *ᵥ v) r = (condAll (combU v)).getD r 0` for `prinOf`'s matrix `A` (by `linL_condAll`), and a
nonzero kernel vector exists in `kernelF`'s output whenever the kernel is nonzero (`kernel_spec`).
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.G5 Risch.Linear Matrix

/-- `prinOf`'s matrix. -/
def prinMat (C : Curve) (s : WSupp) (mD : Mults) (us : List (ℕ × ℕ)) :
    Matrix (Fin (condAll C s mD ((List.range C.n).map fun _ => 0)).length) (Fin us.length) ℚ :=
  fun r c => ((us.map fun c => condAll C s mD (monoU C.n c.1 c.2)).getD c []).getD r 0

/-- Extending a `Fin`-indexed vector by zero. -/
def extV {k : ℕ} (v : Fin k → ℚ) : ℕ → ℚ := fun c => if h : c < k then v ⟨c, h⟩ else 0

lemma mulVec_prinMat {C : Curve} [Fact (Irreducible C.toPolyK)] (hS : superM1 C = true) (s : WSupp) (hs : checkSuppP C s = true)
    (mD : Mults) (hp : precPFin s mD = true) (us : List (ℕ × ℕ)) (v : Fin us.length → ℚ) (r) :
    (prinMat C s mD us *ᵥ v) r = (condAll C s mD (combU C.n us (extV v))).getD r 0 := by
  obtain ⟨hL1, hL⟩ := linL_condAll hS s hs mD hp us
  rw [hL]
  simp only [Matrix.mulVec, dotProduct, prinMat]
  rw [← Fin.sum_univ_eq_sum_range (fun c => extV v c * _)]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [extV, c.2, dite_true, Fin.eta]
  rw [mul_comm]
  congr 2
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getD_eq_getElem _ _ c.2]

/-- A nonzero kernel vector is found when the kernel is nonzero. -/
lemma find_kernelF_isSome {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℚ) (x : Fin k → ℚ) (hx : A *ᵥ x = 0)
    (hx0 : x ≠ 0) : ((kernelF m k A).find? fun v => decide (v ≠ 0)).isSome := by
  rw [List.find?_isSome]
  by_contra hno
  push Not at hno
  have hall : ∀ v ∈ kernel m k A, v = 0 := by
    intro v hv; rw [← kernelF_eq] at hv; simpa using hno v hv
  have := (kernel_spec m k A).2 x hx
  have hsub : {v | v ∈ kernel m k A} ⊆ (⊥ : Submodule ℚ (Fin k → ℚ)) := fun v hv => by
    simp [hall v hv]
  exact hx0 (by simpa using (Submodule.span_le.2 hsub) this)

end Risch.AlgC.M1
