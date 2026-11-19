import Risch.G5.RiemDefs
import Risch.G5.RedNorm

/-!
# G5c milestone 3 (C3a): `ordK` is invariant under field embeddings (E-S3)

ADR 0038 amendment E, E-S3 (signed off 2026-11-19). For a ring hom `σ : K →+* L` of fields with
`n ≠ 0` in `K`, the order of `Σ bₖ yᵏ` at a point of `yⁿ = F` equals the order of its image at the
image point.

* At `∞`: `nrmK` commutes with `σ` (a determinant, `nrmK_map`), and `natDegree` is preserved.
* At a branch point: the shifted norm maps to the shifted norm (`shiftK_map`), and `PowerSeries.map`
  by a field hom preserves order (`order_map_field`).
* At `η ≠ 0`: on the curve, the image of the branch is the branch (`brK_map`, by `brK_eq`: branches
  are unique when `n` is invertible); off the curve, neither side has a branch (`brK_off`).
-/

namespace Risch.G5

open Polynomial

section MapK

variable {K L : Type*} [Field K] [Field L] (σ : K →+* L)

/-- `PowerSeries.map` by a field hom preserves order. -/
lemma order_map_field (φ : PowerSeries K) : (PowerSeries.map σ φ).order = φ.order := by
  obtain ⟨h1, h2⟩ := PowerSeries.order_eq.1 (rfl : φ.order = φ.order)
  refine PowerSeries.order_eq.2 ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rw [PowerSeries.coeff_map]; exact (map_ne_zero σ).2 (h1 i hi)
  · rw [PowerSeries.coeff_map, h2 i hi, map_zero]

lemma constantCoeff_map_field (φ : PowerSeries K) :
    PowerSeries.constantCoeff (PowerSeries.map σ φ) = σ (PowerSeries.constantCoeff φ) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- `shiftK` commutes with `σ`. -/
lemma shiftK_map (Q : K[X]) (ξ : K) : shiftK (Q.map σ) (σ ξ) = PowerSeries.map σ (shiftK Q ξ) := by
  simp only [shiftK]
  rw [← Polynomial.polynomial_map_coe, Polynomial.map_comp]
  simp

/-- `nrmK` commutes with `σ` (a determinant). -/
lemma nrmK_map (n : ℕ) (F : K[X]) (b : Fin n → K[X]) :
    nrmK n (F.map σ) (fun i => (b i).map σ) = (nrmK n F b).map σ := by
  have h := RingHom.map_det (Polynomial.mapRingHom σ) (mulMatG n F b)
  rw [map_mulMatG] at h
  simpa [nrmK, mulMatK_eq] using h.symm

/-- A branch forces the point onto the curve. -/
lemma onCurve_of_branch (n : ℕ) (F : K[X]) (ξ η : K) (Y : PowerSeries K) (hY : Y ^ n = shiftK F ξ)
    (hY0 : PowerSeries.constantCoeff Y = η) : η ^ n = F.eval ξ := by
  have := congrArg PowerSeries.constantCoeff hY
  rw [map_pow, hY0, shiftK, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    Polynomial.coeff_coe, coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C,
    zero_add] at this
  exact this

/-- Off the curve there is no branch: `brK` is its default `0`. -/
lemma brK_off (n : ℕ) (F : K[X]) (ξ η : K) (h : ¬ η ^ n = F.eval ξ) : brK n F ξ η = 0 := by
  simp only [brK]
  split_ifs with h0
  · exfalso
    obtain ⟨Y, hY, hY0⟩ := h0
    exact h (onCurve_of_branch n F ξ η Y hY hY0)
  · rfl

lemma eval_map_field (F : K[X]) (ξ : K) : (F.map σ).eval (σ ξ) = σ (F.eval ξ) := by
  rw [eval_map, eval₂_at_apply]

/-- **The image of the branch is the branch** (`η ≠ 0`, `n ≠ 0` in `K`; on or off the curve). -/
lemma brK_map (n : ℕ) (hn : (n : K) ≠ 0) (F : K[X]) (ξ η : K) (hη : η ≠ 0) :
    brK n (F.map σ) (σ ξ) (σ η) = PowerSeries.map σ (brK n F ξ η) := by
  by_cases hP : η ^ n = F.eval ξ
  · obtain ⟨h1, h2⟩ := brK_spec' n hn F ξ η hη hP
    have hnL : (n : L) ≠ 0 := by rw [← map_natCast σ]; exact (map_ne_zero σ).2 hn
    refine brK_eq n hnL _ _ _ ((map_ne_zero σ).2 hη) _ ?_ ?_
    · rw [← map_pow, h1, shiftK_map]
    · rw [constantCoeff_map_field, h2]
  · have hP' : ¬ (σ η) ^ n = (F.map σ).eval (σ ξ) := by
      rw [eval_map_field, ← map_pow]; exact fun h => hP (σ.injective h)
    rw [brK_off n _ _ _ hP', brK_off n _ _ _ hP, map_zero]

/-- **E-S3 (C3a), `ordK` is invariant under field embeddings.** (Signed off, ADR 0038 amendment E.) -/
theorem ordK_map (n : ℕ) (hnK : (n : K) ≠ 0) (F : K[X]) (b : Fin n → K[X]) (P : PtK K) :
    ordK n (F.map σ) (fun i => (b i).map σ) (P.map (Prod.map σ σ)) = ordK n F b P := by
  rcases P with _ | ⟨ξ, η⟩
  · have e := nrmK_map σ n F b
    simp only [Option.map_none, ordK]
    by_cases h : nrmK n F b = 0
    · rw [if_pos h, if_pos (by rw [e, h, Polynomial.map_zero])]
    · rw [if_neg h, if_neg (by rw [e]; exact (Polynomial.map_ne_zero_iff σ.injective).2 h), e,
        natDegree_map]
  · have hP : (some (ξ, η) : PtK K).map (Prod.map σ σ) = some (σ ξ, σ η) := rfl
    rw [hP]
    by_cases hη : η = 0
    · subst hη
      simp only [ordK, map_zero, ne_eq, not_true_eq_false, ite_false]
      rw [nrmK_map, shiftK_map, order_map_field]
    · have hη' : σ η ≠ 0 := (map_ne_zero σ).2 hη
      simp only [ordK, ne_eq, hη, hη', not_false_eq_true, ite_true]
      have hsum : (∑ k : Fin n, shiftK ((b k).map σ) (σ ξ) * brK n (F.map σ) (σ ξ) (σ η) ^ (k : ℕ)) =
          PowerSeries.map σ (∑ k : Fin n, shiftK (b k) ξ * brK n F ξ η ^ (k : ℕ)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, map_pow, shiftK_map, brK_map σ n hnK F ξ η hη]
      rw [hsum, order_map_field]

end MapK

end Risch.G5
