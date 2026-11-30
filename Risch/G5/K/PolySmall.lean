import Risch.G5.K.ShiftSmall
import Risch.G5.Base.PolySmall

/-!
# K0-3: ADR 0038 P4, part 17 over `K`: `b(x_A + t) ≡ 0 mod tᴷ` ⇒ `b ≡ b_K·(x − x_A)ᴷ mod p`

`poly_smallσ`: `main`'s `poly_small` with `algebraMap ℚ ℚ_[p]` replaced by `σ₀ : K →+* ℚ_[p]`
(class σ (kind 1), for every `σ₀`). `main`'s `comp_mem_map_C` and `coeff_comp_X_add_C_top` (any ring)
are reused.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open Polynomial

variable {p : ℕ} [Fact p.Prime]

local notation "ι" => (algebraMap ℤ_[p] ℚ_[p])

/-- **The polynomial step.** -/
theorem poly_smallσ (σ₀ : K →+* ℚ_[p]) (b : K[X]) (hb : ∀ i, ‖σ₀ (b.coeff i)‖ ≤ 1) (a : K)
    (ha : ‖σ₀ a‖ ≤ 1) (K' : ℕ) (hdeg : b.natDegree ≤ K')
    (hs : ∀ i < K', ‖((b.map σ₀).comp (X + C (σ₀ a))).coeff i‖ < 1) :
    ∀ i, ‖σ₀ ((b - C (b.coeff K') * (X - C a) ^ K').coeff i)‖ < 1 := by
  classical
  set m := IsLocalRing.maximalIdeal ℤ_[p]
  have hinj : Function.Injective ι := FaithfulSMul.algebraMap_injective _ _
  have hbI : ∀ i, ‖(b.map σ₀).coeff i‖ ≤ 1 := fun i => by rw [coeff_map]; exact hb i
  set P : ℤ_[p][X] := G5.liftZP _ hbI with hPdef
  set a' : ℤ_[p] := G5.toZp _ ha with ha'
  have hPmap : P.map ι = b.map σ₀ := G5.map_liftZP _ _
  have hPdeg : P.natDegree ≤ K' := by
    rw [← natDegree_map_eq_of_injective hinj, hPmap, natDegree_map_eq_of_injective σ₀.injective]
    exact hdeg
  set G : ℤ_[p][X] := P.comp (X + C a') with hG
  have hGmap : G.map ι = (b.map σ₀).comp (X + C (σ₀ a)) := by
    rw [hG, map_comp, hPmap, Polynomial.map_add, map_X, map_C, G5.algebraMap_toZp]
  have hH : G - C (G.coeff K') * X ^ K' ∈ Ideal.map C m := by
    rw [Ideal.mem_map_C_iff]
    intro i
    rw [coeff_sub, coeff_C_mul, coeff_X_pow]
    split_ifs with hiK
    · subst hiK; rw [mul_one, sub_self]; exact zero_mem _
    rw [mul_zero, sub_zero]
    rcases Nat.lt_or_gt_of_ne hiK with hi | hi
    · rw [G5.mem_max_iff, ← G5.norm_ι, ← coeff_map, hGmap]
      exact hs i hi
    · have hGdeg : G.natDegree ≤ K' := by
        rw [hG, natDegree_comp, natDegree_X_add_C, mul_one]; exact hPdeg
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact zero_mem _
  have hcomp := G5.comp_mem_map_C m hH (X - C a')
  have hback : G.comp (X - C a') = P := by
    rw [hG, comp_assoc]; simp
  rw [sub_comp, hback, mul_comp, C_comp, X_pow_comp, hG,
    G5.coeff_comp_X_add_C_top P a' K' hPdeg] at hcomp
  intro i
  have hi := Ideal.mem_map_C_iff.1 hcomp i
  rw [G5.mem_max_iff, ← G5.norm_ι, ← coeff_map] at hi
  convert hi using 2
  rw [← coeff_map]
  congr 1
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C]
  rw [show ι (P.coeff K') = σ₀ (b.coeff K') by rw [← coeff_map, hPmap, coeff_map], ha',
    G5.algebraMap_toZp, hPmap]

end Risch.G5.K
