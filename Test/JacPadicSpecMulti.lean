import Risch

-- ADR 0023 stage J1–J4: controls ported from the spike (`spike/jacobian` `1791087`, `lean/TinyAbel/SpecMultiTests.lean`).

/-!
# Control for `spec_lift_multi`: distinct `x̄ᵢ` is needed

`cconj`: two base points `Q = (0, y₀)` and `ιQ = (0, -y₀)` (the same `x̄`, conjugate), `p = 3`,
`f = t + 1`, branches `Y₁ = 1`, `Y₂ = -1`, `e₁ = e₂ = 1`, `A = t(t + 1)`, `B = t`. Every field of
`SpecHypMulti` holds except `x_inj`, and `B ≢ 0 mod 3`: the conclusion fails. This is the
non-reduced base divisor `B = Q + ιQ` of §5.2.
-/

open Polynomial Risch.Jac.Padic

/-- The `x_inj`-free fields of `SpecHypMulti` for `cconj`, disc by disc. -/
lemma cconj_fields (i : Fin 2) :
    (∃ Z : ℤ_[3][X], ∃ u : PowerSeries ℤ_[3], Dist Z ∧ Z.natDegree = 1 ∧
      ((((X * (X + 1) : ℤ_[3][X])).comp (X + C 0) : ℤ_[3][X]) : PowerSeries ℤ_[3]) +
        (((X : ℤ_[3][X]).comp (X + C 0) : ℤ_[3][X]) : PowerSeries ℤ_[3]) * ![1, -1] i =
          (Z : PowerSeries ℤ_[3]) * u) ∧
    (∃ Z : ℤ_[3][X], ∃ u : PowerSeries ℤ_[3], Dist Z ∧ Z.natDegree = 1 ∧
      ((((X * (X + 1) : ℤ_[3][X])).comp (X + C 0) : ℤ_[3][X]) : PowerSeries ℤ_[3]) -
        (((X : ℤ_[3][X]).comp (X + C 0) : ℤ_[3][X]) : PowerSeries ℤ_[3]) * ![1, -1] i =
          (Z : PowerSeries ℤ_[3]) * u) ∧
    (PadicInt.toZMod : ℤ_[3] →+* ZMod 3) (PowerSeries.constantCoeff
      (![1, -1] i : PowerSeries ℤ_[3])) ≠ 0 := by
  have hX : Dist (X : ℤ_[3][X]) := by simpa using dist_X_sub_C (p := 3) (a := 0) (zero_mem _)
  simp only [map_zero, add_zero, comp_X]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]
  · refine ⟨⟨X, (PowerSeries.X : PowerSeries ℤ_[3]) + 2, hX, natDegree_X, ?_⟩,
      ⟨X, (PowerSeries.X : PowerSeries ℤ_[3]), hX, natDegree_X, ?_⟩, by simp⟩
    · simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_one]; ring
    · simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_one]; ring
  · refine ⟨⟨X, (PowerSeries.X : PowerSeries ℤ_[3]), hX, natDegree_X, ?_⟩,
      ⟨X, (PowerSeries.X : PowerSeries ℤ_[3]) + 2, hX, natDegree_X, ?_⟩, by simp⟩
    · simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_one]; ring
    · simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_one]; ring

lemma cconj_global :
    Odd (((X + 1 : ℤ_[3][X])).map (PadicInt.toZMod : ℤ_[3] →+* ZMod 3)).natDegree ∧
    ((X * (X + 1) : ℤ_[3][X]) ^ 2 - X ^ 2 * (X + 1)).natDegree ≤
      2 * ∑ i ∈ (Finset.univ : Finset (Fin 2)), (fun _ => 1) i ∧
    ¬ Set.InjOn (fun i : Fin 2 => (PadicInt.toZMod : ℤ_[3] →+* ZMod 3) ((fun _ => (0 : ℤ_[3])) i))
      (Finset.univ : Finset (Fin 2)) := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · rw [Polynomial.map_add, map_X, Polynomial.map_one, ← C_1, natDegree_X_add_C]
    exact odd_one
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    compute_degree!
  · have := h (by simp : (0 : Fin 2) ∈ (Finset.univ : Finset (Fin 2)))
      (by simp : (1 : Fin 2) ∈ (Finset.univ : Finset (Fin 2))) rfl
    exact absurd this (by decide)

lemma cconj_concl_fails : ¬ ∃ B₁ : ℤ_[3][X], (X : ℤ_[3][X]) = C ((3 : ℕ) : ℤ_[3]) * B₁ := by
  rintro ⟨B₁, h⟩
  have := congrArg (fun P => ‖P.coeff 1‖) h
  simp only [coeff_X_one, norm_one, coeff_C_mul, norm_mul] at this
  have h3 : ‖((3 : ℕ) : ℤ_[3])‖ = (3 : ℝ)⁻¹ := by exact_mod_cast PadicInt.norm_p (p := 3)
  rw [h3] at this
  have h1 := PadicInt.norm_le_one (B₁.coeff 1)
  linarith

#print axioms spec_lift_multi
#print axioms cconj_fields
#print axioms cconj_global
