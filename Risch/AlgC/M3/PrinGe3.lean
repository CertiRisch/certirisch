import Risch.AlgC.M3.SumInf3
import Risch.AlgC.M3.NonTors3a
import Risch.AlgC.M1.OrdRedPrin

/-!
# ADR 0060 stage S5a: orders at least the divisor give a principal divisor on `PtK3` (`prinK3_of_ge`)

Milestone 1's `prinK_of_ge` on K1's model `PtK3` (affine points and the `g` points at infinity `.inr u`):
if `ordK3 b ≥ ordK3 q + D` at every point of the curve, `D` of degree `0` and supported on the curve, then
`D = div(b/q)`. The sum of the nonnegative differences is `0 − 0 − deg D = 0` (`sum_ordK3_zero`, S4).
General in its statement (any `yⁿ = F` with `F ≠ 0`, `n ≥ 2` invertible).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open Polynomial Risch.G5

variable {L : Type*} [Field L] [IsAlgClosed L] [DecidableEq L]

/-- **Orders at least `D`, with `deg D = 0`, give `D = div(b/q)` on `PtK3`.** -/
theorem prinK3_of_ge (n : ℕ) (hn : 2 ≤ n) (hnL : (n : L) ≠ 0) (F : L[X]) (hF0 : F ≠ 0) (D : PtK3 L →₀ ℤ)
    (b : Fin n → L[X]) (q : L[X]) (hq : q ≠ 0) (hb : nrmK n F b ≠ 0)
    (hDc : ∀ P, D P ≠ 0 → onCurveK3 n F P) (hdeg : degK3 D = 0)
    (hge : ∀ P, onCurveK3 n F P → ordK3 n F (cstK n q) P + ((D P : ℤ) : WithTop ℤ) ≤ ordK3 n F b P) :
    PrinK3 n F D b q := by
  classical
  have hn0 : 0 < n := by omega
  have hq' : nrmK n F (cstK n q) ≠ 0 := by rw [nrmK_cstK]; exact pow_ne_zero _ hq
  set fP : PtK L → PtK3 L := fun P => Option.elim P (.inr 0) Sum.inl with hfP
  set I : Finset (PtK3 L) := (infDatumK1 n F).R.roots.toFinset.image (Sum.inr : L → PtK3 L) with hI
  set T : Finset (PtK3 L) := (fibOver n F (nrmK n F b)).image fP ∪ (fibOver n F (nrmK n F (cstK n q))).image fP ∪
    D.support ∪ I with hT
  have hR0 := infR_ne_zero n hn0 F
  have hinT : ∀ Nm : L[X], Nm ≠ 0 → (Nm = nrmK n F b ∨ Nm = nrmK n F (cstK n q)) →
      ∀ ξ η : L, η ^ n = F.eval ξ → Nm.eval ξ = 0 → (.inl (ξ, η) : PtK3 L) ∈ T := by
    intro Nm hNm hcase ξ η hon h0
    have hmem := (mem_fibOver n hn0 F Nm hNm (some (ξ, η))).2 ⟨ξ, η, rfl, hon, h0⟩
    have : (.inl (ξ, η) : PtK3 L) = fP (some (ξ, η)) := rfl
    rcases hcase with rfl | rfl
    · simp only [hT, Finset.mem_union]; left; left; left; rw [this]; exact Finset.mem_image_of_mem _ hmem
    · simp only [hT, Finset.mem_union]; left; left; right; rw [this]; exact Finset.mem_image_of_mem _ hmem
  have hinfT : ∀ u : L, (infDatumK1 n F).R.IsRoot u → (.inr u : PtK3 L) ∈ T := by
    intro u hu
    simp only [hT, Finset.mem_union]; right
    exact Finset.mem_image_of_mem _ (Multiset.mem_toFinset.2 ((mem_roots hR0).2 hu))
  have hsb := sum_ordK3_zero n hn hnL F hF0 b hb T (fun ξ η hon h0 => hinT _ hb (Or.inl rfl) ξ η hon h0) hinfT
  have hsq := sum_ordK3_zero n hn hnL F hF0 (cstK n q) hq' T
    (fun ξ η hon h0 => hinT _ hq' (Or.inr rfl) ξ η hon h0) hinfT
  have hsD : ∑ P ∈ T, (if onCurveK3 n F P then D P else 0) = 0 := by
    have h1 : ∀ P, (if onCurveK3 n F P then D P else 0) = D P := by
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
  -- the orders on the curve are finite
  have hfin : ∀ c : Fin n → L[X], nrmK n F c ≠ 0 → ∀ P, onCurveK3 n F P →
      ordK3 n F c P = (((ordK3 n F c P).untopD 0 : ℤ) : WithTop ℤ) := by
    intro c hc P hP
    obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.1 (ordK3_ne_top n hn hnL F hF0 c hc P hP)
    rw [← hz]; rfl
  set δ : PtK3 L → ℤ := fun P =>
    if onCurveK3 n F P then (ordK3 n F b P).untopD 0 - (ordK3 n F (cstK n q) P).untopD 0 - D P else 0 with hδ
  have hδ0 : ∀ P, 0 ≤ δ P := by
    intro P
    simp only [hδ]
    split_ifs with hP
    · have h := hge P hP
      rw [hfin _ hq' P hP, hfin _ hb P hP, ← WithTop.coe_add] at h
      have := WithTop.coe_le_coe.1 h
      omega
    · exact le_refl 0
  have hδsum : ∑ P ∈ T, δ P = 0 := by
    have : ∀ P, δ P = (if onCurveK3 n F P then (ordK3 n F b P).untopD 0 else 0) -
        (if onCurveK3 n F P then (ordK3 n F (cstK n q) P).untopD 0 else 0) -
        (if onCurveK3 n F P then D P else 0) := by
      intro P; simp only [hδ]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun P _ => this P, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsb, hsq, hsD]
    ring
  have hδT : ∀ P ∈ T, δ P = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun P _ => hδ0 P).1 hδsum
  refine ⟨hq, hDc, fun P hP => ?_⟩
  by_cases hPT : P ∈ T
  · have h := hδT P hPT
    simp only [hδ, if_pos hP] at h
    rw [hfin _ hb P hP, hfin _ hq' P hP, ← WithTop.coe_add]
    congr 1
    omega
  · -- off `T`: an affine point off both norms' roots, outside `D`'s support
    rcases P with ⟨ξ, η⟩ | u
    · have hP' : η ^ n = F.eval ξ := hP
      have hb0 := ordK_eq_zero_of_not_root n hnL F b hb ξ η hP'
        (fun h0 => hPT (hinT _ hb (Or.inl rfl) ξ η hP' h0))
      have hq0 := ordK_eq_zero_of_not_root n hnL F _ hq' ξ η hP'
        (fun h0 => hPT (hinT _ hq' (Or.inr rfl) ξ η hP' h0))
      have hD0 : D (.inl (ξ, η)) = 0 := by
        by_contra h0; exact hPT (by simp [hT, Finsupp.mem_support_iff.2 h0])
      show ordK n F b (some (ξ, η)) = ordK n F (cstK n q) (some (ξ, η)) + _
      rw [hb0, hq0, hD0]
      rfl
    · exact absurd (hinfT u hP) hPT

end Risch.AlgC.M3
