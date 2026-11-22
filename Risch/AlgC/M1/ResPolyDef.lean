import Risch.AlgC.M1.ResProd

/-!
# ADR 0054 stage P5 (M1⁰): the residue polynomial `R(Z)` of the `y^{≥1}` part (M1-D14)

`R(Z) = res_x(D, res_y(yⁿ − T, Z·D′ − G))` for the Hermite remainder `G/D` (up to the order of the
resultants' arguments, a sign; Trager pp. 56–58). `rMath` is the Mathlib object; over `Ck` it is
`lc(D)^B·∏_{D(α)=0} ∏_{βⁿ=T(α)} (D′(α)·Z − G(α, β))` (`rMath_map`).
-/

namespace Risch.AlgC.M1

open Polynomial

section DetBound

variable {R : Type*} [CommRing R]

/-- A determinant's degree is at most the sum of the columns' degree bounds. -/
lemma natDegree_det_le_sum_col {k : ℕ} (M : Matrix (Fin k) (Fin k) R[X]) (b : Fin k → ℕ)
    (hb : ∀ i j, (M i j).natDegree ≤ b j) : M.det.natDegree ≤ ∑ j, b j := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine (natDegree_smul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  exact Finset.sum_le_sum fun j _ => hb _ _

/-- **The degree of a resultant over `R[X]`**, from the coefficients' degrees. -/
lemma natDegree_resultant_le (f g : (R[X])[X]) (m n df dg : ℕ) (hf : ∀ i, (f.coeff i).natDegree ≤ df)
    (hg : ∀ i, (g.coeff i).natDegree ≤ dg) : (resultant f g m n).natDegree ≤ m * dg + n * df := by
  rw [resultant]
  have h := natDegree_det_le_sum_col (sylvester f g m n)
    (fun j => Fin.addCases (fun _ => dg) (fun _ => df) j) (fun i j => by
      refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j
      · simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
        split_ifs
        · exact hg _
        · simp
      · simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
        split_ifs
        · exact hf _
        · simp)
  refine h.trans (le_of_eq ?_)
  rw [Fin.sum_univ_add]
  simp [Fin.addCases_left, Fin.addCases_right, Finset.sum_const, mul_comm]

end DetBound

section RMath

variable {K : Type*} [Field K]

/-- `yⁿ − T(x)` over `K[Z][x]`. -/
noncomputable def fY (n : ℕ) (T : K[X]) : (K[X][X])[X] := X ^ n - Polynomial.C (T.map Polynomial.C)

/-- `Z·D′(x) − Σ_{k<n} cₖ(x)·yᵏ` over `K[Z][x]`. -/
noncomputable def gY (n : ℕ) (D : K[X]) (c : ℕ → K[X]) : (K[X][X])[X] :=
  Polynomial.C (Polynomial.C X * (derivative D).map Polynomial.C) -
    ∑ k ∈ Finset.range n, Polynomial.C ((c k).map Polynomial.C) * X ^ k

/-- The `x`-degree bound of `res_y`. -/
def degB (n : ℕ) (T D : K[X]) (c : ℕ → K[X]) : ℕ :=
  n * ((Finset.range n).sup (fun k => (c k).natDegree) ⊔ D.natDegree) + (n - 1) * T.natDegree

/-- `res_y(yⁿ − T, Z·D′ − G) ∈ K[Z][x]`. -/
noncomputable def hMath (n : ℕ) (T D : K[X]) (c : ℕ → K[X]) : K[X][X] :=
  resultant (fY n T) (gY n D c) n (n - 1)

/-- **`R(Z) = res_x(D, res_y(yⁿ − T, Z·D′ − G)) ∈ K[Z]`.** -/
noncomputable def rMath (n : ℕ) (T D : K[X]) (c : ℕ → K[X]) : K[X] :=
  resultant (D.map Polynomial.C) (hMath n T D c) D.natDegree (degB n T D c)

lemma coeff_fY (n : ℕ) (T : K[X]) (i : ℕ) :
    (fY n T).coeff i = (if i = n then 1 else 0) - (if i = 0 then T.map Polynomial.C else 0) := by
  simp [fY, coeff_X_pow, coeff_C]

lemma coeff_gY (n : ℕ) (D : K[X]) (c : ℕ → K[X]) (i : ℕ) :
    (gY n D c).coeff i = (if i = 0 then Polynomial.C X * (derivative D).map Polynomial.C else 0) -
      (if i < n then (c i).map Polynomial.C else 0) := by
  simp only [gY, coeff_sub, coeff_C, finset_sum_coeff, coeff_C_mul_X_pow]
  congr 1
  by_cases hi : i < n
  · rw [Finset.sum_eq_single i (fun k _ hk => if_neg (Ne.symm hk)) (fun h => absurd (Finset.mem_range.2 hi) h),
      if_pos rfl, if_pos hi]
  · rw [Finset.sum_eq_zero (fun k hk => if_neg (fun (h : i = k) => hi (h ▸ Finset.mem_range.1 hk))), if_neg hi]

lemma natDegree_hMath_le (n : ℕ) (T D : K[X]) (c : ℕ → K[X]) :
    (hMath n T D c).natDegree ≤ degB n T D c := by
  refine (natDegree_resultant_le _ _ n (n - 1) T.natDegree
    ((Finset.range n).sup (fun k => (c k).natDegree) ⊔ D.natDegree) ?_ ?_).trans (le_of_eq (by rw [degB]))
  · intro i
    rw [coeff_fY]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · split_ifs <;> simp
    · split_ifs <;> simp [natDegree_map_eq_of_injective Polynomial.C_injective]
  · intro i
    rw [coeff_gY]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · split_ifs
      · refine (natDegree_C_mul_le _ _).trans ?_
        rw [natDegree_map_eq_of_injective Polynomial.C_injective]
        exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans le_sup_right)
      · simp
    · split_ifs with hi
      · rw [natDegree_map_eq_of_injective Polynomial.C_injective]
        exact le_sup_of_le_left (Finset.le_sup (f := fun k => (c k).natDegree) (Finset.mem_range.2 hi))
      · simp

end RMath

end Risch.AlgC.M1
