import Risch.AlgC.M3.ResDivInfPl3
import Risch.AlgC.M2.RB.SupportNKDefs
import Risch.AlgC.M2.RB.ResDivK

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

/-- **The fibre at infinity rebuilt at precision `N′`** (§11ac item 2): `fibreInfAt3` of the ℚ curve under `C`
(`descendC`), base-changed over `π = t` as `resDivNFU3'` does (`b2_H`'s places, `sepFK`'s separators in `biInf`'s
coordinates), the witness fields `default` (`supportNK`'s convention). -/
noncomputable def rebuildInfK3 (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    (F : Risch.AlgC.FactorDeliverable) {W : Type} [Inhabited W] (C : Curve (NumField.NF P))
    (fw : Risch.GC.K.FibreWK (NumField.NF P) W) (N' : ℕ) : Risch.GC.K.FibreWK (NumField.NF P) W :=
  let C₀ := M2.descendC P C
  let z := (Risch.GC.K.FibreW.toK (fibreInfAt3 C₀ N'), (fibreInfAt3 C₀ N').places.map fun _ => (0 : ℤ))
  M2.FibreWK.mapWit (fun _ => default) (⟨fw.π, (M2.b2_H (F P).toIrrCert (F P) z fw.π).map Prod.fst,
    M2.sepFK (F P) C.n (M2.MaxCert.bc (mcInf C₀)) z fw.π⟩ : Risch.GC.K.FibreWK (NumField.NF P) Unit)

/-- **M3-D16 v2 (§11ac, signed off 2026-12-05).** K1's `supportNK`: milestone 2's body with every finite fibre rebuilt
at precision `N′` (`rebuildK`) and the fibre at infinity rebuilt too (`rebuildInfK3`). v1 kept the fibre at infinity. -/
noncomputable def supportNK3 (F : Risch.AlgC.FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ)
    [Fact (Irreducible P.poly)] {W : Type} [Inhabited W] (C : Curve (NumField.NF P))
    (s : Risch.GC.K.WSuppK (NumField.NF P) W) (N' : ℕ) : Risch.GC.K.WSuppK (NumField.NF P) W :=
  ⟨s.fins.map fun fw => M2.rebuildK P F C fw N', rebuildInfK3 P F C s.inf N'⟩

/-- The largest `|m_w|` at infinity. -/
def maxAbsInf (m : Mults) : ℕ := (m.inf.map Int.natAbs).foldl max 0

/-- **M3-D16p (§11ac, signed off 2026-12-05). The precision for `precPK3`:** milestone 2's `precNK` for the finite
fibres, and `n·(A + E·n) + A + 1` at infinity (`A = maxAbsInf m`). -/
def precNK3 (n E : ℕ) (m : Mults) : ℕ := max (M2.precNK n m) (n * (maxAbsInf m + E * n) + maxAbsInf m + 1)

end Risch.AlgC.M3
