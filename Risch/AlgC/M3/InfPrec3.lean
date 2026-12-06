import Risch.AlgC.M3.ResDivInfPl3
import Risch.AlgC.M2.RB.SupportNKDefs

/-!
# ADR 0060 stage S3: the places at infinity meet `precPK`'s condition (for M3-D16)

Every witness of `fibreInfOf3` has `e·E·(n−1) < #ys`: its precision is `infN3 = n·Σaᵢ + r + 2 + n²E`
and `e ≤ n`. So `supportNK3 = supportNK` (the fibre at infinity kept) passes `precPK` at infinity for
every multiplicity vector (signed off conditionally on this lemma, lead 2026-12-03).
-/

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1

lemma infW3_ys_length (D : InfData3) (N : ℕ) (μ B : PQ) (rg : List PQ) :
    (infW3 D N μ B rg).ys.length = N := by
  simp only [infW3, infS3, List.length_take, List.length_append, List.length_replicate, length_rootSer]
  omega

/-- **The precision at infinity.** -/
theorem infPrec3 {C : Curve} (h : kumSqf C = true) :
    ∀ w ∈ (fibreInfOf3 C).places, w.e * C.infExp * (C.n - 1) < w.ys.length := by
  obtain ⟨hn2, hDn, he1, heg, -, -, -, -, -, -, -, -, -, -, -, -, hE⟩ := inf3_ctx h
  intro w hw
  rw [fibreInfOf3_places] at hw
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 hw
  have hys : (infWq3 (infData3 C) (infN3 (infData3 C)) q).ys.length = infN3 (infData3 C) := by
    unfold infWq3; split_ifs <;> exact infW3_ys_length _ _ _ _ _
  have he : (infWq3 (infData3 C) (infN3 (infData3 C)) q).e = (infData3 C).e := by unfold infWq3; split_ifs <;> rfl
  rw [hys, he, infN3, hE, hDn]
  have hen : (infData3 C).e ≤ C.n := by rw [← hDn, ← heg]; exact Nat.le_mul_of_pos_right _ (by
    rcases Nat.eq_zero_or_pos (infData3 C).g with h0 | h0
    · rw [h0, mul_zero] at heg; omega
    · exact h0)
  have h1 : (infData3 C).e * C.infExp * (C.n - 1) ≤ C.n * C.n * C.infExp := by
    calc (infData3 C).e * C.infExp * (C.n - 1) ≤ C.n * C.infExp * C.n :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hen) (Nat.sub_le _ _)
      _ = C.n * C.n * C.infExp := by ring
  omega

/-- **M3-D16.** K1's `supportNK` (the support at precision `N·m`, with every place at infinity): milestone
2's body, the fibre at infinity kept (its precision `infN3` passes `precPK` at infinity for every
multiplicity vector, `infPrec3`; signed off with that condition, lead 2026-12-03). -/
noncomputable def supportNK3 := @Risch.AlgC.M2.supportNK

end Risch.AlgC.M3
