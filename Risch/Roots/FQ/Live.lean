import Risch.Roots.FQ.Lucky
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# ADR 0059 stage 59-F3b: the fast path's liveness (R-S19; the lead's M-3)

For checked representatives of a nonzero squarefree `g`, the fast path finds a lucky point, so Yun
runs only on non-squarefree `g`. The resultant `r = Res(P, P′)` of the cleared polynomial has total
degree at most `(2n − 1)·e` (`totalDegree_resultant_le`: a Sylvester determinant whose entries are
coefficients), so `lc(P)·r`, nonzero, has total degree at most `fastBound`; by Schwartz–Zippel it
does not vanish on the whole grid of side `fastBound + 1`, and a point where it does not vanish is
lucky (`luckyB_of_eval`); `gridPt` enumerates the grid (`finFunctionFinEquiv`), and the bounded
search finds the first lucky one.
-/

set_option autoImplicit false

namespace Risch.Roots

open CompPoly Risch.FF Risch.FF.FQ

/-! ### The resultant's total degree -/

section Resultant
variable {σ : Type*} {R : Type*} [CommRing R]

theorem totalDegree_sylvester_le (f g : Polynomial (MvPolynomial σ R)) (m n e : ℕ)
    (hf : ∀ i, (f.coeff i).totalDegree ≤ e) (hg : ∀ i, (g.coeff i).totalDegree ≤ e)
    (i j : Fin (m + n)) : (Polynomial.sylvester f g m n i j).totalDegree ≤ e := by
  unfold Polynomial.sylvester
  rw [Matrix.of_apply]
  refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j
  · rw [Fin.addCases_left]; split_ifs
    · exact hg _
    · simp
  · rw [Fin.addCases_right]; split_ifs
    · exact hf _
    · simp

/-- **The resultant's total degree** is at most `(m + n)·e` when every coefficient has total degree
at most `e`. -/
theorem totalDegree_resultant_le (f g : Polynomial (MvPolynomial σ R)) (m n e : ℕ)
    (hf : ∀ i, (f.coeff i).totalDegree ≤ e) (hg : ∀ i, (g.coeff i).totalDegree ≤ e) :
    (f.resultant g m n).totalDegree ≤ (m + n) * e := by
  unfold Polynomial.resultant
  rw [Matrix.det_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s _ => ?_)
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i, (Polynomial.sylvester f g m n (s i) i).totalDegree ≤ ∑ _i : Fin (m + n), e :=
        Finset.sum_le_sum fun i _ => totalDegree_sylvester_le f g m n e hf hg _ _
    _ = (m + n) * e := by simp

end Resultant

/-! ### The bounded search -/

theorem searchFrom_isSome (p : ℕ → Bool) : ∀ (fuel j₀ j : ℕ), p j = true → j₀ ≤ j →
    j < j₀ + fuel → (searchFrom p fuel j₀).isSome
  | 0, _, _, _, h1, h2 => by omega
  | fuel + 1, j₀, j, hp, h1, h2 => by
    unfold searchFrom
    split
    · rfl
    · rename_i hj
      have : j₀ ≠ j := fun h => hj (h ▸ hp)
      exact searchFrom_isSome p fuel (j₀ + 1) j hp (by omega) (by omega)

section FQ
variable {k : ℕ}

theorem totalDegree_ZQ (z : MvPolynomial (Fin (k + 1)) ℤ) : (ZQ k z).totalDegree = z.totalDegree := by
  unfold MvPolynomial.totalDegree
  rw [MvPolynomial.support_map_of_injective _ (RingHom.injective_int _)]

theorem Φ_clearQ_getD (ps : List (FQpair k)) (i : ℕ) :
    Φ k ((clearQ ps).getD i 0) = ZQ k ((clearZ ps).getD i 0) := by
  have h1 := List.getD_map (Φ k) (l := clearQ ps) (n := i) (d := 0)
  have h2 := List.getD_map (ZQ k) (l := clearZ ps) (n := i) (d := 0)
  rw [map_zero] at h1 h2
  rw [← h1, ← h2, clearQ_spec]

/-- `CMvPolynomial`'s total degree of the cleared coefficients is that over `ℤ[c]`. -/
theorem totalDegree_clearQ (ps : List (FQpair k)) (i : ℕ) :
    CPoly.CMvPolynomial.totalDegree ((clearQ ps).getD i 0) = ((clearZ ps).getD i 0).totalDegree := by
  rw [CPoly.totalDegree_equiv (S := ℚ), ← CPoly.coe_polyRingEquiv]
  change (Φ k ((clearQ ps).getD i 0)).totalDegree = _
  rw [Φ_clearQ_getD, totalDegree_ZQ]

/-! ### The grid -/

theorem zig_injective : Function.Injective zig := by
  intro a b h
  unfold zig at h
  split_ifs at h <;> omega

theorem le_foldr_max {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons y l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- **The grid enumeration reaches every grid point.** -/
theorem exists_gridPt (B : ℕ) (x : Fin (k + 1) → ℤ) (hx : ∀ i, ∃ d < B, zig d = x i) :
    ∃ j < B ^ (k + 1), gridPt k B j = x := by
  choose d hd hdx using hx
  let f : Fin (k + 1) → Fin B := fun i => ⟨d i, hd i⟩
  refine ⟨finFunctionFinEquiv f, (finFunctionFinEquiv f).2, funext fun i => ?_⟩
  have h := congrArg (fun g => (g i : ℕ)) (finFunctionFinEquiv.symm_apply_apply f)
  rw [gridPt, ← hdx i]
  exact congrArg zig h

/-- **Schwartz–Zippel on the grid:** a nonzero polynomial of total degree `< B` does not vanish on
the whole grid `{zig 0, …, zig (B − 1)}^{k+1}`. -/
theorem exists_grid_ne (p : MvPolynomial (Fin (k + 1)) ℤ) (hp : p ≠ 0) (B : ℕ)
    (hB : p.totalDegree < B) : ∃ x : Fin (k + 1) → ℤ, (∀ i, ∃ d < B, zig d = x i) ∧
      MvPolynomial.eval x p ≠ 0 := by
  classical
  set G : Finset ℤ := (Finset.range B).image zig
  have hG : G.card = B := by
    rw [Finset.card_image_of_injective _ zig_injective, Finset.card_range]
  by_contra hall
  simp only [not_exists, not_and, not_not] at hall
  have hsz := MvPolynomial.schwartz_zippel_totalDegree hp G
  have hfilt : Finset.filter (fun f => MvPolynomial.eval f p = 0) (Fintype.piFinset fun _ => G) =
      Fintype.piFinset fun _ => G := by
    refine Finset.filter_true_of_mem fun f hf => hall f fun i => ?_
    obtain ⟨d, hd, hdf⟩ := Finset.mem_image.1 (Fintype.mem_piFinset.1 hf i)
    exact ⟨d, Finset.mem_range.1 hd, hdf⟩
  rw [hfilt, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hG] at hsz
  have hB0 : (0 : ℚ≥0) < B := by exact_mod_cast (Nat.zero_le _).trans_lt hB
  rw [Nat.cast_pow, div_self (by positivity), le_div_iff₀ hB0, one_mul] at hsz
  exact absurd hsz (not_le.2 (by exact_mod_cast hB))

/-! ### R-S19 -/

theorem coeff_polyZ_totalDegree_le (ps : List (FQpair k)) (i : ℕ) :
    ((polyZ ps).coeff i).totalDegree ≤ ((clearQ ps).map CPoly.CMvPolynomial.totalDegree).foldr max 0 := by
  rw [polyZ, coeff_polyOf]
  by_cases hi : i < (clearZ ps).length
  · rw [← totalDegree_clearQ]
    apply le_foldr_max
    rw [List.mem_map]
    refine ⟨(clearQ ps).getD i 0, ?_, rfl⟩
    rw [List.getD_eq_getElem _ _ (by rw [length_clearQ]; rwa [length_clearZ] at hi)]
    exact List.getElem_mem _
  · rw [List.getD_eq_default _ _ (by omega)]
    simp

theorem coeff_derivative_polyZ_totalDegree_le (ps : List (FQpair k)) (i : ℕ) :
    ((Polynomial.derivative (polyZ ps)).coeff i).totalDegree ≤
      ((clearQ ps).map CPoly.CMvPolynomial.totalDegree).foldr max 0 := by
  rw [Polynomial.coeff_derivative]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have : ((i : MvPolynomial (Fin (k + 1)) ℤ) + 1).totalDegree = 0 := by
    rw [show ((i : MvPolynomial (Fin (k + 1)) ℤ) + 1) = MvPolynomial.C ((i : ℤ) + 1) by simp]
    exact MvPolynomial.totalDegree_C _
  rw [this, add_zero]
  exact coeff_polyZ_totalDegree_le ps (i + 1)

/-- **R-S19 (the fast path's liveness; M-3).** For checked representatives of a nonzero
squarefree `g`, the fast path finds a lucky point, so the slow path (Yun) runs only on
non-squarefree `g`. Liveness only: no soundness or completeness statement depends on it. -/
theorem fastPoint_isSome (g : Poly (FQ k)) (ps : List (FQpair k)) (hps : repsOfSpec g ps)
    (hg : g ≠ 0) (hsq : Squarefree (CPolynomial.toPoly g)) : (fastPoint (clearQ ps)).isSome := by
  have hc : IsCoprime (CPolynomial.toPoly g) (Polynomial.derivative (CPolynomial.toPoly g)) :=
    PerfectField.separable_iff_squarefree.2 hsq
  set P := polyZ ps with hP
  set r := P.resultant (Polynomial.derivative P) with hr
  have hne : P.leadingCoeff * r ≠ 0 :=
    mul_ne_zero (Polynomial.leadingCoeff_ne_zero.2 (polyZ_ne_zero g ps hps hg))
      (resultant_polyZ_ne_zero g ps hps hc)
  have hn : P.natDegree = g.natDegree := natDegree_polyZ g ps hps
  have hlenQ : (clearQ ps).length = g.natDegree + 1 := by rw [length_clearQ, hps.1]
  have hlc : P.leadingCoeff = (clearZ ps).getD g.natDegree 0 := by
    rw [Polynomial.leadingCoeff, hn, hP, polyZ, coeff_polyOf]
  have hlast : (clearQ ps).getLastD 0 = (clearQ ps).getD g.natDegree 0 := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, hlenQ, List.getD_eq_getElem?_getD]
    simp
  have hdeg : (P.leadingCoeff * r).totalDegree ≤ fastBound (clearQ ps) := by
    unfold fastBound
    rw [hlast, totalDegree_clearQ, ← hlc, hlenQ]
    refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ?_ _)
    refine (totalDegree_resultant_le P (Polynomial.derivative P) P.natDegree
      (Polynomial.derivative P).natDegree _ (coeff_polyZ_totalDegree_le ps)
      (coeff_derivative_polyZ_totalDegree_le ps)).trans (Nat.mul_le_mul_right _ ?_)
    rw [Polynomial.natDegree_derivative, hn]
    omega
  obtain ⟨x, hx, hxne⟩ := exists_grid_ne _ hne (fastBound (clearQ ps) + 1) (by omega)
  obtain ⟨j, hj, hjx⟩ := exists_gridPt _ x hx
  rw [map_mul] at hxne
  have hl : luckyB (clearQ ps) (gridPt k (fastBound (clearQ ps) + 1) j) = true := by
    rw [hjx]
    exact luckyB_of_eval g ps hps x (left_ne_zero_of_mul hxne) (right_ne_zero_of_mul hxne)
  unfold fastPoint
  rw [Option.isSome_map]
  exact searchFrom_isSome _ _ 0 j hl (Nat.zero_le _) (by omega)

end FQ

end Risch.Roots
