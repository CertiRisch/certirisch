import Risch.AlgC.M3.InfPrec3
import Risch.AlgC.M3.InfMatch3

/-!
# ADR 0060 stage S5a: the run's supports meet `lenInf3` (§11t, the lead's condition)

`fibreInfOf3`'s witnesses have `#ys = infN3` (`infW3_ys_length`) and `r' < infN3` (`infN3 = n·Σaᵢ + r + 2 + n²E`,
`r' = r/g ≤ r`), so every support with `fibreInfOf3` at infinity passes `lenInf3`, the precision part of `checkNF3`
(and `HintInfK`). Supplies `exists_primeOKRBS3`/`exists_primeOKRBAS3`'s `hlen` at the run's call sites.
-/

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.G5 Risch.AlgC Risch.AlgC.M1

/-- **`fibreInfOf3`'s places carry `ys[r']`.** -/
theorem lenInf3_fibreInfOf3 {C : Curve} (h : kumSqf C = true) {f : PQ} (hf : superF C = some f)
    (fins : List FibreW) : lenInf3 C.n (Risch.GC.K.WSupp.toK ⟨fins, fibreInfOf3 C⟩) f = true := by
  obtain ⟨T, hT, hn2, -, hdk, hD⟩ := infData3_facts h
  have hTf : T = f := Option.some.inj (hT.symm.trans hf)
  subst hTf
  have hE := infExp_eq_of_superF (K := ℚ) (C := C) (f := T) hf
  unfold lenInf3
  rw [List.all_eq_true]
  intro w hw
  simp only [Risch.GC.K.WSupp.toK, Risch.GC.K.FibreW.toK, List.mem_map] at hw
  obtain ⟨w0, hw0, rfl⟩ := hw
  rw [fibreInfOf3_places] at hw0
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 hw0
  have hys : (infWq3 (infData3 C) (infN3 (infData3 C)) q).ys.length = infN3 (infData3 C) := by
    unfold infWq3; split_ifs <;> exact infW3_ys_length _ _ _ _ _
  apply decide_eq_true
  show _ < (infWq3 (infData3 C) (infN3 (infData3 C)) q).ys.length
  rw [hys, infN3, hD]
  simp only [infArith, ← hE]
  have : (C.n * C.infExp - T.natDegree) / Nat.gcd C.n T.natDegree ≤ C.n * C.infExp - T.natDegree :=
    Nat.div_le_self _ _
  omega

end Risch.AlgC.M3
