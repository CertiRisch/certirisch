import Risch.AlgC.M4.P7.RedPrinP
import Risch.AlgC.M4.SmoothCpProof
import Risch.AlgC.M4.P6.AtInf
import Risch.AlgC.M4.P6.RedRowsP

/-!
# ADR 0062 P7 (A4, step 1): smoothness consequences of good reduction

From good reduction (`SmoothProjP` of `redBivσ σ C.toPoly`) and `σ`-integral coefficients:
* `smoothProjP_𝕂`: `C` is smooth over `𝕂` (milestone 4's `smooth_K` and `chart_contra`, as `smooth_of_goodRed'`);
* `classPShape_atInf`: the curve at infinity of a class P curve is of class P's shape;
* `smoothCp_atInf`: `SmoothCp` for the curve at infinity (`smoothCp_of_goodRed` on `C.atInf`, whose reduction is
  `Fst n` of `C̄`'s, smooth by `smoothProjP_Fst` when `F̄_n(1, ·)` is separable).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P7

open Polynomial Risch.GC Risch.GC.K Risch.G5.K Risch.AlgC.M4 Risch.AlgC.M4.P6

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {p : ℕ} [hp : Fact p.Prime] (σ : K →+* ℚ_[p])

local notation "𝕂" => PadicAlgCl p

/-- **Smooth over `𝕂`.** -/
theorem smoothProjP_𝕂 (C : Curve K) (hC : ClassPShape C) (hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1)
    (hgood : SmoothProjP C.n (redBivσ σ C.toPoly)) :
    SmoothProjP C.n (C.toPoly.map (mapRingHom (embσ σ))) := by
  set F := C.toPoly
  set n := C.n
  set Fσ := F.map (mapRingHom (embσ σ))
  have hshσ : ∀ i j, (Fσ.coeff i).coeff j ≠ 0 → i + j ≤ n := fun i j h => hC.2.2 i j (by
    intro h0'; apply h; rw [coeff_map, coe_mapRingHom, coeff_map, h0', map_zero])
  refine ⟨fun ξ η h0 => smooth_K σ C hC hint hgood ξ η h0, fun β hβ => ?_⟩
  by_contra hsing
  simp only [not_or, not_not] at hsing
  obtain ⟨hd, hs⟩ := hsing
  refine chart_contra σ C hC hint hgood 0 β (by rw [norm_zero]; exact zero_lt_one) ?_ ?_ ?_
  · rw [evalAt, Fst_zero]; exact hβ.eq_zero
  · rw [evalAt, ← derivative_map, Fst_zero]; exact hd
  · rw [evalAt, Fst_s_zero n Fσ hshσ]; exact hs

lemma coeff_Fst {R : Type*} [Semiring R] (n : ℕ) (F : R[X][X]) (i : ℕ) :
    (Fst n F).coeff i = if i ≤ n then reflect (n - i) (F.coeff i) else 0 := by
  classical
  rw [Fst, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_range, Nat.lt_succ_iff]

/-- `Fst n` keeps the shape `i + j ≤ n`. -/
lemma Fst_sh {R : Type*} [Semiring R] (n : ℕ) (F : R[X][X]) (hsh : ∀ i j, (F.coeff i).coeff j ≠ 0 → i + j ≤ n) :
    ∀ i j, ((Fst n F).coeff i).coeff j ≠ 0 → i + j ≤ n := fun i j h => by
  rw [coeff_Fst] at h
  split_ifs at h with hi
  · rw [coeff_reflect] at h
    by_contra hlt
    rw [revAt_eq_self_of_lt (by omega)] at h
    exact hlt (hsh i j h)
  · simp at h

/-- **The curve at infinity has class P's shape.** -/
theorem classPShape_atInf (C : Curve K) (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable) :
    ClassPShape C.atInf := by
  refine ⟨hC.1, atInf_low_length C, fun i j h => ?_⟩
  rw [atInf_toPoly C hC (infExp_eq_one C hC hsq)] at h
  exact Fst_sh C.n C.toPoly hC.2.2 i j h

lemma redBivσ_Fst' (n : ℕ) (G : K[X][X]) : redBivσ σ (Fst n G) = Fst n (redBivσ σ G) := by
  ext i j
  rw [coeff_coeff_redBivσ, coeff_Fst, coeff_Fst]
  split_ifs
  · rw [coeff_reflect, coeff_reflect, coeff_coeff_redBivσ]
  · simp only [Polynomial.coeff_zero, map_zero]
    exact (Risch.JacK.rd_eq_zero_iff (by simp)).2 (by simp)

/-- **`SmoothCp` for the curve at infinity.** -/
theorem smoothCp_atInf (C : Curve K) [Fact (Irreducible C.toPolyK)] (hC : ClassPShape C)
    (hsq : (topF C.n C.toPoly).Separable) (hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1)
    (hgood : SmoothProjP C.n (redBivσ σ C.toPoly)) (hsepb : (topF C.n (redBivσ σ C.toPoly)).Separable) :
    SmoothCp (bivσ σ C.atInf.toPoly) := by
  have : Fact (Irreducible C.atInf.toPolyK) := ⟨Risch.GC.K.irreducible_atInf C⟩
  have hCI := classPShape_atInf C hC hsq
  have hT := atInf_toPoly C hC (infExp_eq_one C hC hsq)
  refine smoothCp_of_goodRed σ C.atInf hCI (fun i j => ?_) ?_
  · rw [hT, coeff_Fst]
    split_ifs
    · rw [coeff_reflect]; exact hint _ _
    · simp
  · show SmoothProjP C.n (redBivσ σ C.atInf.toPoly)
    rw [hT, redBivσ_Fst' σ]
    refine smoothProjP_Fst C.n _ (fun i j h => hC.2.2 i j fun h0 => h ?_) hgood hsepb
    rw [coeff_coeff_redBivσ, h0, map_zero]
    exact (Risch.JacK.rd_eq_zero_iff (by simp)).2 (by simp)

end Risch.AlgC.M4.P7
