import Risch.Const.Span

/-! S2b integrality spike (scratch): ConstSpan's frame splits "g(q) = 0" for rational q. -/

open Polynomial

namespace S2bInt

open Risch.S2

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [CharZero K] [ConstSpan K]

/-- The family of `g`'s coefficients. -/
noncomputable def fam (g : K[X]) : List K := (List.range (g.natDegree + 1)).map g.coeff

/-- The `j`-th coordinate polynomial of `g` in the frame of its coefficients. -/
noncomputable def coordPoly (g : K[X]) (j : Fin (ConstSpan.width (fam g))) : ℚ[X] :=
  ∑ i ∈ Finset.range (g.natDegree + 1), C (ConstSpan.frame (fam g) (g.coeff i) j) * X ^ i

lemma get_map_range {α : Type*} (f : ℕ → α) (n : ℕ) (i : Fin ((List.range n).map f).length) :
    ((List.range n).map f).get i = f i := by
  simp

lemma fam_length (g : K[X]) : (fam g).length = g.natDegree + 1 := by simp [fam]

lemma fam_get (g : K[X]) (i : Fin (fam g).length) : (fam g).get i = g.coeff i := by
  exact get_map_range g.coeff _ i

/-- Summing over the family's indices is summing over `range (natDegree + 1)`. -/
lemma sum_fam {M : Type*} [AddCommMonoid M] (g : K[X]) (f : ℕ → M) :
    ∑ i : Fin (fam g).length, f i = ∑ i ∈ Finset.range (g.natDegree + 1), f i := by
  rw [Fin.sum_univ_eq_sum_range f, fam_length]

lemma frame_zero (F : List K) : ConstSpan.frame F 0 = 0 := by
  have h := ConstSpan.frame_lin F (fun _ => 0)
  simp only [Rat.cast_zero, zero_mul, Finset.sum_const_zero, zero_smul] at h
  exact h

/-- **The frame of a rational evaluation is the coordinate polynomials' evaluation.** -/
lemma frame_eval (g : K[X]) (q : ℚ) (j : Fin (ConstSpan.width (fam g))) :
    ConstSpan.frame (fam g) (g.eval (q : K)) j = (coordPoly g j).eval q := by
  have hcomb : g.eval (q : K) = ∑ i : Fin (fam g).length, (((q ^ (i : ℕ) : ℚ)) : K) * (fam g).get i := by
    simp only [fam_get]
    rw [sum_fam g (fun i => ((q ^ i : ℚ) : K) * g.coeff i), eval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring
  rw [hcomb, ConstSpan.frame_lin, Finset.sum_apply]
  simp only [fam_get, Pi.smul_apply, smul_eq_mul]
  rw [sum_fam g (fun i => q ^ i * ConstSpan.frame (fam g) (g.coeff i) j), coordPoly, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X]; ring

/-- **Lemma II (the integrality lemma's new part).** A rational `q` is a root of `g ∈ K[X]` iff it
is a common root of `g`'s coordinate polynomials over `ℚ`. -/
theorem eval_eq_zero_iff (g : K[X]) (q : ℚ) :
    g.eval (q : K) = 0 ↔ ∀ j, (coordPoly g j).eval q = 0 := by
  constructor
  · intro h j
    rw [← frame_eval, h, frame_zero]; rfl
  · intro h
    have hcomb : g.eval (q : K) = ∑ i : Fin (fam g).length, (((q ^ (i : ℕ) : ℚ)) : K) * (fam g).get i := by
      simp only [fam_get]
      rw [sum_fam g (fun i => ((q ^ i : ℚ) : K) * g.coeff i), eval_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast; ring
    rw [hcomb]
    apply ConstSpan.frame_inj
    rw [← hcomb]
    funext j
    rw [frame_eval, h j]; rfl

/-- **Non-vanishing transfers:** `g ≠ 0` iff some coordinate polynomial is nonzero. -/
theorem ne_zero_iff (g : K[X]) : g ≠ 0 ↔ ∃ j, coordPoly g j ≠ 0 := by
  constructor
  · intro hg
    by_contra hall
    push Not at hall
    apply hg
    ext i
    rw [coeff_zero]
    by_cases hi : i ≤ g.natDegree
    · -- the indicator combination of the family is `g.coeff i`
      have hlt : i < (fam g).length := by rw [fam_length]; omega
      have hsum : ∑ l : Fin (fam g).length, ((if (l : ℕ) = i then 1 else 0 : ℚ) : K) * (fam g).get l
          = g.coeff i := by
        rw [Finset.sum_eq_single ⟨i, hlt⟩]
        · simp [fam, List.getElem_map, List.getElem_range]
        · intro b _ hb
          have : (b : ℕ) ≠ i := fun h => hb (Fin.ext h)
          simp [this]
        · simp
      rw [← hsum]
      apply ConstSpan.frame_inj
      rw [hsum]
      funext j
      have hc := congrArg (fun p => p.coeff i) (hall j)
      simp only [coordPoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at hc
      rw [Finset.sum_eq_single i] at hc
      · simpa using hc
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rintro ⟨j, hj⟩ rfl
    apply hj
    simp [coordPoly, frame_zero]

/-- **Corollary (no positive integer root over `K`):** decided by the coordinate polynomials. -/
theorem noPosIntRoot_iff (g : K[X]) :
    (g ≠ 0 ∧ ∀ n : ℕ, 0 < n → g.eval (n : K) ≠ 0) ↔
      ((∃ j, coordPoly g j ≠ 0) ∧ ∀ n : ℕ, 0 < n → ∃ j, (coordPoly g j).eval (n : ℚ) ≠ 0) := by
  rw [ne_zero_iff]
  refine and_congr Iff.rfl (forall_congr' fun n => imp_congr_right fun _ => ?_)
  have := eval_eq_zero_iff g (n : ℚ)
  push_cast at this
  rw [Ne, this]; push Not; rfl

end S2bInt

#print axioms S2bInt.noPosIntRoot_iff
#print axioms S2bInt.eval_eq_zero_iff
