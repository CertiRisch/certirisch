import Risch.AlgC.M1.OrdRedVal
import Risch.G5.RiemReduced

/-!
# ADR 0054 `ordRed`: orders at least the divisor give a principal divisor

`prinK_of_ge`: on `yⁿ = F` over an algebraically closed field, if `ordK b ≥ ordK q + D` at every
point of the curve, `D` of degree `0` and supported on the curve, then `D = div(b/q)` (the sum of the
nonnegative differences is `0 − 0 − deg D = 0`; `sum_ordZ_zero`).
-/

namespace Risch.AlgC.M1

open Polynomial Risch.G5

variable {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

/-- **Orders at least `D`, with `deg D = 0`, give `D = div(b/q)`.** -/
theorem prinK_of_ge (n : ℕ) (hn0 : 0 < n) (hnK : (n : K) ≠ 0) (F : K[X]) (D : PtK K →₀ ℤ)
    (b : Fin n → K[X]) (q : K[X]) (hq : q ≠ 0) (hb : nrmK n F b ≠ 0)
    (hDc : ∀ P, D P ≠ 0 → onCurveK n F P) (hdeg : degK D = 0)
    (hge : ∀ P, onCurveK n F P → ordK n F (cstK n q) P + ((D P : ℤ) : WithTop ℤ) ≤ ordK n F b P) :
    PrinK n F D b q := by
  classical
  have hq' : nrmK n F (cstK n q) ≠ 0 := by rw [nrmK_cstK]; exact pow_ne_zero _ hq
  set T : Finset (PtK K) :=
    fibOver n F (nrmK n F b) ∪ fibOver n F (nrmK n F (cstK n q)) ∪ D.support ∪ {none} with hT
  have hsb := sum_ordZ_zero n hn0 hnK F b hb T (by
    intro P hP
    rcases Finset.mem_union.1 hP with h | h
    · simp [hT, h]
    · simp [hT, Finset.mem_singleton.1 h])
  have hsq := sum_ordZ_zero n hn0 hnK F (cstK n q) hq' T (by
    intro P hP
    rcases Finset.mem_union.1 hP with h | h
    · simp [hT, h]
    · simp [hT, Finset.mem_singleton.1 h])
  have hsD : ∑ P ∈ T, (if onCurveK n F P then D P else 0) = 0 := by
    have h1 : ∀ P, (if onCurveK n F P then D P else 0) = D P := by
      intro P
      split_ifs with h
      · rfl
      · by_contra h0; exact h (hDc P (Ne.symm h0))
    rw [Finset.sum_congr rfl fun P _ => h1 P]
    have h2 : ∑ P ∈ T, D P = ∑ P ∈ D.support, D P :=
      (Finset.sum_subset (fun P hP => by simp [hT, hP])
        (fun P _ hP => Finsupp.notMem_support_iff.1 hP)).symm
    rw [h2]
    exact hdeg
  -- the differences on the curve, as integers
  set δ : PtK K → ℤ := fun P =>
    if onCurveK n F P then ordZ n F b P - ordZ n F (cstK n q) P - D P else 0 with hδ
  have hδ0 : ∀ P, 0 ≤ δ P := by
    intro P
    simp only [hδ]
    split_ifs with hP
    · have h := hge P hP
      rw [ordK_eq_ordZ n hnK F _ hq' P hP, ordK_eq_ordZ n hnK F _ hb P hP, ← WithTop.coe_add] at h
      have := WithTop.coe_le_coe.1 h
      omega
    · exact le_refl 0
  have hδsum : ∑ P ∈ T, δ P = 0 := by
    have : ∀ P, δ P = (if onCurveK n F P then ordZ n F b P else 0) -
        (if onCurveK n F P then ordZ n F (cstK n q) P else 0) - (if onCurveK n F P then D P else 0) := by
      intro P; simp only [hδ]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun P _ => this P, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsb, hsq,
      hsD]
    ring
  have hδT : ∀ P ∈ T, δ P = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun P _ => hδ0 P).1 hδsum
  refine ⟨hq, hDc, fun P hP => ?_⟩
  by_cases hPT : P ∈ T
  · have h := hδT P hPT
    simp only [hδ, if_pos hP] at h
    rw [ordK_eq_ordZ n hnK F _ hb P hP, ordK_eq_ordZ n hnK F _ hq' P hP, ← WithTop.coe_add]
    congr 1
    omega
  · -- off `T`: both orders vanish and so does `D`
    rcases P with _ | ⟨ξ, η⟩
    · exact absurd (by simp [hT]) hPT
    · have hnot : ∀ Nm : K[X], Nm ≠ 0 → some (ξ, η) ∉ fibOver n F Nm → Nm.eval ξ ≠ 0 := by
        intro Nm hNm hnf h0
        exact hnf ((mem_fibOver n hn0 F Nm hNm _).2 ⟨ξ, η, rfl, hP, h0⟩)
      have hb0 := ordK_eq_zero_of_not_root n hnK F b hb ξ η hP
        (hnot _ hb fun h => hPT (by simp [hT, h]))
      have hq0 := ordK_eq_zero_of_not_root n hnK F _ hq' ξ η hP
        (hnot _ hq' fun h => hPT (by simp [hT, h]))
      have hD0 : D (some (ξ, η)) = 0 := by
        by_contra h0; exact hPT (by simp [hT, Finsupp.mem_support_iff.2 h0])
      rw [hb0, hq0, hD0]
      rfl

end Risch.AlgC.M1
