import Risch.G5.K.BaseDisc
import Risch.G5.K.SheetHom
import Risch.G5.Base.S1Prep

/-!
# K0-3 step 5: ADR 0038 S1, part 1 over `K`: small facts for Theorem K′'s assembly

`coords_ofFnK`, `notDA_contraK`: `main`'s `coords_ofFn`, `notDA_contra` over `K` (no map).
`mem_holoIdx`, `dist_of_isDist`, `ps_eq_map` (field-free or over `ℤ_p`) are reused; so is `main`'s
`DiscData` (`unit_split`, `disc5`, `disc5_hyp`: over `ℤ_p`, `ℚ_p` only).
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K Polynomial CompPoly IsDedekindDomain

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

variable (C : Curve K) [Fact (Irreducible C.toPolyK)]

omit [Fact (Irreducible C.toPolyK)] in
/-- **The coordinates of `Σ_j b_j Yʲ` are `b`.** -/
lemma coords_ofFnK (f : Poly K) (hf : Risch.GC.K.superF C = some f) (b : Fin C.n → K[X]) :
    coordsK C (∑ j : Fin C.n, Polynomial.C (b j) * X ^ (j : ℕ)) = b := by
  have hdeg : (∑ j : Fin C.n, Polynomial.C (b j) * X ^ (j : ℕ)).natDegree < C.n := by
    have hn : 2 ≤ C.n := two_le_n_of_superFK hf
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := C.n - 1) fun j _ => ?_) (by omega)
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    have := j.2; omega
  funext j
  rw [coordsK, (modByMonic_eq_self_iff (Risch.GC.K.toPoly_monic C)).2 (by
    rw [degree_eq_natDegree (Risch.GC.K.toPoly_monic C).ne_zero, natDegree_toPolyK]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hdeg)), finsetSum_coeff]
  rw [Finset.sum_eq_single j]
  · rw [coeff_C_mul_X_pow]; simp
  · intro k _ hk
    rw [coeff_C_mul_X_pow]
    simp only [show ¬ ((j : ℕ) = k) from fun h => hk (Fin.ext h.symm), ite_false]
  · simp

/-- **`notDA` fails if every place of `E` is `A`'s.** -/
lemma notDA_contraK (s : WSuppK K W) (E : Mults) (hE : Risch.GC.K.checkMults s E = true) (A : ℕ × ℕ)
    (hall : ∀ x : LPlaceK s, multAtK s E x ≠ 0 → ((x.1 : ℕ), (x.2 : ℕ)) = A)
    (hDA : G5.notDA E A = true) : False := by
  simp only [G5.notDA, List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq,
    decide_eq_true_eq] at hDA
  obtain ⟨i, hi, j, hj, hne, hpos⟩ := hDA
  obtain ⟨hl1, hl2, -⟩ := Risch.GC.K.checkMults_spec hE
  have hi' : i < s.fins.length := by omega
  have hj' : j < s.fins[i].places.length := by
    have := hl2 i hi'; omega
  have := hall ⟨⟨i, hi'⟩, ⟨j, hj'⟩⟩ (by simp only [multAtK]; omega)
  exact hne this

end Risch.G5.K
