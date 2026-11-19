import Risch.G5.RedSpec

/-!
# G5c milestone 2 (C2-br): the recipe's order is additive on `K[x, y]/(yⁿ − F)`

Over an algebraically closed field `K` with `n ≠ 0` in `K` and `F ≠ 0`. Write `b₃ ≡ b₁·b₂` when
`Σ b₃ₖ Yᵏ ≡ (Σ b₁ₖ Yᵏ)(Σ b₂ₖ Yᵏ) mod (Yⁿ − F)` in `K[X][Y]`.
* `sheet_hom`: on any branch `Y'` (`Y'ⁿ = F(ξ + t)`) the sheet expansion is multiplicative.
* `nrmK_mul`: the norm is multiplicative (compare the sheet products at a non-branch point).
* `ordK_mul`: so is the recipe's order, at every point of the curve.
* `ordK_pos_iff`: at an affine point, `ordK > 0` iff `Σ bₖ(ξ)ηᵏ = 0` (a lower triangular norm
  matrix at a branch point).
-/

namespace Risch.G5

open Polynomial

section Field

variable {K : Type*} [Field K]

/-- `b₃` represents the product of `b₁` and `b₂` in `K[X][Y]/(Yⁿ − F)`. -/
def IsProdRep (n : ℕ) (F : K[X]) (b₁ b₂ b₃ : Fin n → K[X]) : Prop :=
  ((X : (K[X])[X]) ^ n - C F) ∣ sumCX b₁ * sumCX b₂ - sumCX b₃

/-- The sheet expansion `Σ bₖ(ξ + t) Y'ᵏ`. -/
noncomputable def sheetK {n : ℕ} (b : Fin n → K[X]) (ξ : K) (Y' : PowerSeries K) : PowerSeries K :=
  ∑ k : Fin n, shiftK (b k) ξ * Y' ^ (k : ℕ)

lemma eval₂_sumCX {n : ℕ} (b : Fin n → K[X]) (ξ : K) (Y' : PowerSeries K) :
    (sumCX b).eval₂ (shiftRH ξ) Y' = sheetK b ξ Y' := by
  simp only [sumCX, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow, sheetK, shiftRH_apply]

/-- **The sheet expansion is multiplicative** on any branch. -/
lemma sheet_hom (n : ℕ) (F : K[X]) (b₁ b₂ b₃ : Fin n → K[X]) (h : IsProdRep n F b₁ b₂ b₃) (ξ : K)
    (Y' : PowerSeries K) (hY : Y' ^ n = shiftK F ξ) :
    sheetK b₃ ξ Y' = sheetK b₁ ξ Y' * sheetK b₂ ξ Y' := by
  obtain ⟨q, hq⟩ := h
  have := congrArg (fun P => P.eval₂ (shiftRH ξ) Y') hq
  simp only [eval₂_sub, eval₂_mul, eval₂_X_pow, eval₂_C, eval₂_sumCX, shiftRH_apply, hY, sub_self,
    zero_mul] at this
  exact (sub_eq_zero.1 this).symm

variable [IsAlgClosed K]

/-- **The norm is multiplicative.** -/
theorem nrmK_mul (n : ℕ) (hn : (n : K) ≠ 0) (F : K[X]) (hF : F ≠ 0) (b₁ b₂ b₃ : Fin n → K[X])
    (h : IsProdRep n F b₁ b₂ b₃) : nrmK n F b₃ = nrmK n F b₁ * nrmK n F b₂ := by
  have hn1 : 0 < n := Nat.pos_of_ne_zero fun h => hn (by rw [h, Nat.cast_zero])
  obtain ⟨ξ, hξ⟩ : ∃ ξ : K, F.eval ξ ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hF (eq_zero_of_infinite_isRoot F (by
      convert Set.infinite_univ (α := K); ext x; simp [IsRoot, h0 x]))
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq (F.eval ξ) hn1
  have hη0 : η ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hη; exact hξ hη.symm
  have : NeZero (n : K) := ⟨hn⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  obtain ⟨hY, hY0⟩ := brK_spec' n hn F ξ η hη0 hη
  have hYj : ∀ j : Fin n, (PowerSeries.C ζ ^ (j : ℕ) * brK n F ξ η) ^ n = shiftK F ξ := fun j => by
    rw [mul_pow, ← pow_mul, mul_comm (j : ℕ) n, pow_mul, ← map_pow, hζ.pow_eq_one, map_one,
      one_pow, one_mul, hY]
  have key : shiftK (nrmK n F b₃) ξ = shiftK (nrmK n F b₁ * nrmK n F b₂) ξ := by
    rw [← shiftRH_apply ξ (nrmK n F b₁ * nrmK n F b₂), map_mul, shiftRH_apply, shiftRH_apply,
      shiftK_nrmK n F b₃ ξ ζ hζ _ hY
      (by rw [hY0]; exact hη0), shiftK_nrmK n F b₁ ξ ζ hζ _ hY (by rw [hY0]; exact hη0),
      shiftK_nrmK n F b₂ ξ ζ hζ _ hY (by rw [hY0]; exact hη0), ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => sheet_hom n F b₁ b₂ b₃ h ξ _ (hYj j)
  by_contra hne
  exact shiftK_ne_zero _ (sub_ne_zero.2 hne) ξ (by
    rw [← shiftRH_apply, map_sub, shiftRH_apply, shiftRH_apply, key, sub_self])

/-- **The recipe's order is additive** on `K[x, y]/(yⁿ − F)`, at every point of the curve. -/
theorem ordK_mul (n : ℕ) (hn : (n : K) ≠ 0) (F : K[X]) (hF : F ≠ 0) (b₁ b₂ b₃ : Fin n → K[X])
    (h : IsProdRep n F b₁ b₂ b₃) (P : PtK K) (hP : onCurveK n F P) :
    ordK n F b₃ P = ordK n F b₁ P + ordK n F b₂ P := by
  have hN := nrmK_mul n hn F hF b₁ b₂ b₃ h
  rcases P with _ | ⟨ξ, η⟩
  · simp only [ordK]
    by_cases h1 : nrmK n F b₁ = 0
    · rw [if_pos (by rw [hN, h1, zero_mul]), if_pos h1, top_add]
    by_cases h2 : nrmK n F b₂ = 0
    · rw [if_pos (by rw [hN, h2, mul_zero]), if_pos h2, add_top]
    rw [if_neg (by rw [hN]; exact mul_ne_zero h1 h2), if_neg h1, if_neg h2, hN,
      natDegree_mul h1 h2, ← WithTop.coe_add]
    congr 1; push_cast; ring
  · simp only [onCurveK] at hP
    by_cases hη : η = 0
    · simp only [ordK, hη, ne_eq, not_true_eq_false, ite_false]
      rw [hN, ← shiftRH_apply, map_mul, PowerSeries.order_mul, ofENat_add]; rfl
    · simp only [ordK, if_pos hη]
      obtain ⟨hY, -⟩ := brK_spec' n hn F ξ η hη hP
      have := sheet_hom n F b₁ b₂ b₃ h ξ _ hY
      simp only [sheetK] at this
      rw [this, PowerSeries.order_mul, ofENat_add]

omit [IsAlgClosed K] in
/-- **At an affine point, `ordK > 0` iff the element vanishes there** (`N ≠ 0`, `n ≥ 1`). -/
theorem ordK_pos_iff (n : ℕ) (hn : (n : K) ≠ 0) (F : K[X]) (b : Fin n → K[X])
    (hN : nrmK n F b ≠ 0) (ξ η : K) (hP : η ^ n = F.eval ξ) :
    0 < ordK n F b (some (ξ, η)) ↔ ∑ k : Fin n, (b k).eval ξ * η ^ (k : ℕ) = 0 := by
  have hn1 : 0 < n := Nat.pos_of_ne_zero fun h => hn (by rw [h, Nat.cast_zero])
  by_cases hη : η = 0
  · subst hη
    rw [ordK_branch_eq n F b ξ hN, WithTop.coe_pos, Nat.cast_pos, rootMultiplicity_pos hN]
    have hF0 : F.eval ξ = 0 := by rw [← hP, zero_pow (by omega)]
    -- the norm at a branch point: a lower triangular matrix
    have hdet : (nrmK n F b).eval ξ = (b ⟨0, hn1⟩).eval ξ ^ n := by
      rw [nrmK, mulMatK_eq, ← coe_evalRingHom, RingHom.map_det, map_mulMatG, coe_evalRingHom, hF0,
        Matrix.det_of_isLowerTriangular]
      · have hd : ∀ i : Fin n, mulMatG n (0 : K) (fun k => (b k).eval ξ) i i = (b ⟨0, hn1⟩).eval ξ :=
          fun i => by simp only [mulMatG, le_refl, dite_true, Nat.sub_self]
        rw [Finset.prod_congr rfl fun i _ => hd i, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      · intro i j hij
        simp only [mulMatG]
        rw [dif_neg (by exact not_le.2 hij), zero_mul]
    have hsum : ∑ k : Fin n, (b k).eval ξ * (0 : K) ^ (k : ℕ) = (b ⟨0, hn1⟩).eval ξ := by
      rw [Finset.sum_eq_single ⟨0, hn1⟩]
      · rw [pow_zero, mul_one]
      · intro k _ hk
        rw [zero_pow (fun h => hk (Fin.ext h)), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [IsRoot, hdet, hsum, pow_eq_zero_iff (by omega)]
  · simp only [ordK, if_pos hη]
    obtain ⟨hY, hY0⟩ := brK_spec' n hn F ξ η hη hP
    have hcc : PowerSeries.constantCoeff (∑ k : Fin n, shiftK (b k) ξ * brK n F ξ η ^ (k : ℕ)) =
        ∑ k : Fin n, (b k).eval ξ * η ^ (k : ℕ) := by
      simp only [map_sum, map_mul, map_pow, hY0, shiftK]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
        coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add]
    rw [← hcc]
    generalize (∑ k : Fin n, shiftK (b k) ξ * brK n F ξ η ^ (k : ℕ)) = φ
    constructor
    · intro hpos
      by_contra hc
      have : φ.order = 0 := by
        by_contra h0; exact hc (PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.1 h0)
      rw [this] at hpos; exact lt_irrefl _ hpos
    · intro hc
      have h1 : 1 ≤ φ.order := PowerSeries.nat_le_order φ 1 fun i hi => by
        rw [show i = 0 by omega, PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hc
      revert h1
      cases φ.order with
      | top => intro _; exact WithTop.coe_lt_top _
      | coe m =>
        intro h1
        have : 1 ≤ m := by exact_mod_cast h1
        show ((0 : ℤ) : WithTop ℤ) < ((m : ℤ) : WithTop ℤ)
        exact WithTop.coe_lt_coe.2 (by omega)

end Field

end Risch.G5
