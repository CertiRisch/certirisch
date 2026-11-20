import Risch.G5.RiemDvd
import Risch.G5.RedInfDeg

/-!
# G5c milestone 4 (C4a, ADR 0038 amendment F): generic lemmas for `ℓ(dĀ) = 1`

Over a field `K` with `n ≠ 0` and a primitive `n`-th root of unity `ζ`, on `yⁿ = F`:
* `brK_sheet`: the branch at `(ξ, ζʳη)` is `ζʳ·Y`, `Y` the branch at `(ξ, η)`;
* `charsum_sheets`: `Σ_r ζ^{r(n−j)}·S_r = n·bⱼ(ξ + t)·Yʲ` for the sheet expansions `S_r` of `Σ bₖ yᵏ`
  (the character sum `res_step` uses, as a power-series identity);
* `weight_le_of_ordK_inf` (`gcd(n, deg F) = 1`): `ordK b ∞ ≥ −N` bounds every weight
  `n·deg bₖ + k·deg F` by `N` (the converse of `ordK_inf_ge_of_weight`).
-/

namespace Risch.G5

open Polynomial

section Field

variable {K : Type*} [Field K]

/-- The branch on the sheet `ζʳ`. -/
lemma brK_sheet (n : ℕ) (hn : (n : K) ≠ 0) (F : K[X]) (ξ η : K) (hη : η ≠ 0) (hP : η ^ n = F.eval ξ)
    (ζ : K) (hζ : IsPrimitiveRoot ζ n) (r : ℕ) :
    brK n F ξ (ζ ^ r * η) = PowerSeries.C (ζ ^ r) * brK n F ξ η := by
  have hn0 : n ≠ 0 := fun h0 => hn (by simp [h0])
  obtain ⟨hY, hY0⟩ := brK_spec' n hn F ξ η hη hP
  refine brK_eq n hn F ξ _ (mul_ne_zero (pow_ne_zero _ (hζ.ne_zero hn0)) hη) _ ?_ ?_
  · rw [mul_pow, ← map_pow, ← pow_mul, mul_comm r n, pow_mul, hζ.pow_eq_one, one_pow, map_one,
      one_mul, hY]
  · rw [map_mul, PowerSeries.constantCoeff_C, hY0]

/-- **The character sum over the sheets.** -/
lemma charsum_sheets {n : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ n) (b : Fin n → K[X])
    (ξ : K) (Y : PowerSeries K) (j : Fin n) :
    ∑ r ∈ Finset.range n, PowerSeries.C (ζ ^ (r * (n - (j : ℕ)))) * sheetK b ξ (PowerSeries.C (ζ ^ r) * Y) =
      PowerSeries.C (n : K) * (shiftK (b j) ξ * Y ^ (j : ℕ)) := by
  classical
  simp only [sheetK, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hk : ∀ k : Fin n, ∑ r ∈ Finset.range n, PowerSeries.C (ζ ^ (r * (n - (j : ℕ)))) *
      (shiftK (b k) ξ * (PowerSeries.C (ζ ^ r) * Y) ^ (k : ℕ)) =
      PowerSeries.C (if k = j then (n : K) else 0) * (shiftK (b k) ξ * Y ^ (k : ℕ)) := by
    intro k
    have : ∀ r ∈ Finset.range n, PowerSeries.C (ζ ^ (r * (n - (j : ℕ)))) *
        (shiftK (b k) ξ * (PowerSeries.C (ζ ^ r) * Y) ^ (k : ℕ)) =
        PowerSeries.C ((ζ ^ (n - (j : ℕ) + (k : ℕ))) ^ r) * (shiftK (b k) ξ * Y ^ (k : ℕ)) := by
      intro r _
      rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← mul_assoc, mul_comm _ (shiftK _ _),
        ← mul_assoc, mul_assoc (shiftK _ _), mul_comm (shiftK _ _), ← map_mul, ← pow_add,
        mul_comm (n - (j : ℕ) + (k : ℕ)) r, mul_add, mul_comm r, mul_comm r]
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul, ← map_sum, geom_prim hζ]
    have hiff : n ∣ n - (j : ℕ) + (k : ℕ) ↔ k = j := by
      constructor
      · intro hd
        have hk' := k.2
        have hj' := j.2
        obtain ⟨c, hc⟩ := hd
        have : c = 1 := by
          rcases Nat.lt_or_ge c 1 with h0 | h0
          · have : c = 0 := by omega
            subst this; omega
          · rcases Nat.lt_or_ge c 2 with h1 | h1
            · omega
            · have := Nat.mul_le_mul_left n h1; omega
        subst this
        exact Fin.ext (by omega)
      · intro hkj
        rw [hkj]
        exact ⟨1, by have := j.2; omega⟩
    by_cases hkj : k = j
    · rw [if_pos (hiff.2 hkj), if_pos hkj]
    · rw [if_neg (fun h => hkj (hiff.1 h)), if_neg hkj]
  rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_eq_single j
    (fun k _ hkj => by rw [if_neg hkj, map_zero, zero_mul]) (by simp), if_pos rfl]

end Field

section AlgClosed

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- **Weights from the order at `∞`** (`gcd(n, deg F) = 1`). -/
theorem weight_le_of_ordK_inf (n : ℕ) (hn : (n : K) ≠ 0) (F : K[X]) (hF0 : F ≠ 0)
    (hgcd : Nat.gcd n F.natDegree = 1) (b : Fin n → K[X]) (N : ℕ)
    (h : ((-(N : ℤ) : ℤ) : WithTop ℤ) ≤ ordK n F b none) :
    ∀ k, b k ≠ 0 → n * (b k).natDegree + (k : ℕ) * F.natDegree ≤ N := by
  classical
  intro k hk
  set wt : Fin n → ℕ := fun k => n * (b k).natDegree + (k : ℕ) * F.natDegree
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun k => b k ≠ 0) wt
    ⟨k, by simp [hk]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₀ hmax
  obtain ⟨hN0, hdeg⟩ := natDegree_nrmK_eq n hn F hF0 hgcd b k₀ hk₀ hmax
  simp only [ordK, hN0, ite_false, hdeg] at h
  have h' : -(N : ℤ) ≤ -((n * (b k₀).natDegree + (k₀ : ℕ) * F.natDegree : ℕ) : ℤ) := by
    exact_mod_cast h
  have := hmax k hk
  simp only [wt] at this
  omega

end AlgClosed

end Risch.G5
