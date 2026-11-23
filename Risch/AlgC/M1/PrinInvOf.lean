import Risch.AlgC.M1.PrinInv

/-!
# ADR 0054 stage M1e: `invOf` succeeds (M1-S11 completeness, part 3, the statement)
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.G5 Risch.Linear Polynomial Matrix

local notation "tp" => CPolynomial.toPoly

/-- `solve_spec` through `solveF`, case by case. -/
lemma solveF_cases {K : Type*} [Field K] [DecidableEq K] (m n : ℕ) (A : Matrix (Fin m) (Fin n) K)
    (u : Fin m → K) :
    (∀ x, solveF m n A u = .inl x → A *ᵥ x = u) ∧
      (∀ y, solveF m n A u = .inr y → y ᵥ* A = 0 ∧ y ⬝ᵥ u ≠ 0) := by
  rw [solveF_eq]
  have := solve_spec m n A u
  constructor
  · intro x hx; rw [hx] at this; exact this
  · intro y hy; rw [hy] at this; exact this

section
variable {C : Curve} [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

/-- **`invOf` succeeds** when the inverse has coordinates within the bounds. -/
theorem invOf_some (hS : superM1 C = true) (u : List PQ) (δ δ' : PQ) (dinf : ℤ) (u0 : List PQ)
    (hdeg : ∀ k < C.n, tp (lget u0 k) ≠ 0 → ((tp (lget u0 k)).natDegree : ℤ) ≤
      degBnd C.n ((superF C).getD 0).natDegree δ'.natDegree (-dinf) k)
    (hprod : vecL (powB C.n) C u * vecL (powB C.n) C u0 = ιA (tp (δ * δ'))) :
    ∃ u', invOf C u δ δ' dinf = some u' ∧ u'.length = C.n ∧
      ∀ i < C.n, lget (prodCoords C.n (mcPow C) u u') i = lget (lscale (δ * δ') (mcPow C).one) i := by
  have hmax := checkC01_basis (checkC01_mcPow C hS)
  unfold invOf
  dsimp only
  set us' := unknowns C.n ((superF C).getD 0).natDegree δ'.natDegree (-dinf) with hus'
  set Ps : List (List PQ) := us'.map fun c => prodCoords C.n (mcPow C) u (monoU C.n c.1 c.2) with hPs
  set rhs := lscale (δ * δ') (mcPow C).one with hrhs
  set D2 := max (Ps.foldl (fun a P => max a (maxDeg P)) 0) (maxDeg rhs) with hD2
  have hPsc : ∀ c < us'.length, Ps.getD c [] =
      prodCoords C.n (mcPow C) u (monoU C.n (us'.getD c (0, 0)).1 (us'.getD c (0, 0)).2) := fun c hc => by
    rw [hPs, List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map, List.getD_eq_getElem _ _ hc]
  -- the product of any combination, coordinate by coordinate
  have hlin : ∀ (x : ℕ → ℚ) (i : ℕ), i < C.n → tp (lget (prodCoords C.n (mcPow C) u (combU C.n us' x)) i) =
      ∑ c ∈ Finset.range us'.length, Polynomial.C (x c) * tp (lget (Ps.getD c []) i) := fun x i hi => by
    rw [tp_prodCoords_combU hS u us' x i hi]
    exact Finset.sum_congr rfl fun c hc => by rw [hPsc c (Finset.mem_range.1 hc)]
  -- degrees at most `D2`
  have hdegP : ∀ (x : ℕ → ℚ) (i : ℕ), i < C.n →
      (tp (lget (prodCoords C.n (mcPow C) u (combU C.n us' x)) i)).natDegree ≤ D2 := fun x i hi => by
    rw [hlin x i hi]
    refine natDegree_sum_le_of_forall_le _ _ fun c hc => (natDegree_C_mul_le _ _).trans ?_
    rw [← CPolynomial.natDegree_toPoly]
    refine (natDegree_lget_le_maxDeg _ i).trans (le_trans ?_ (le_max_left _ _))
    by_cases hcl : c < Ps.length
    · rw [List.getD_eq_getElem _ _ hcl]
      have := (le_foldl_max' Ps maxDeg 0).2 _ (List.getElem_mem hcl)
      exact this
    · rw [List.getD_eq_default _ _ (by omega)]
      simp [maxDeg]
  have hdegR : ∀ i, (tp (lget rhs i)).natDegree ≤ D2 := fun i => by
    rw [← CPolynomial.natDegree_toPoly]
    exact (natDegree_lget_le_maxDeg _ i).trans (le_max_right _ _)
  -- a solution exists
  set x0 : ℕ → ℚ := fun c => (tp (lget u0 (us'.getD c (0, 0)).1)).coeff (us'.getD c (0, 0)).2 with hx0
  have hrep := combU_coeffs (n := C.n) (m := ((superF C).getD 0).natDegree) (dδ := δ'.natDegree)
    (dinf := -dinf) u0 hdeg
  have hsol : ∀ i < C.n, tp (lget (prodCoords C.n (mcPow C) u (combU C.n us' x0)) i) = tp (lget rhs i) := by
    intro i hi
    have hv : vecL (powB C.n) C (prodCoords C.n (mcPow C) u (combU C.n us' x0)) = vecL (powB C.n) C rhs := by
      rw [show prodCoords C.n (mcPow C) u _ = cmul (mcPow C) C.n u _ from rfl, vecL_cmul hmax, hrhs,
        vecL_lscale, vecL_one hmax, mul_one, ← hprod]
      congr 1
      rw [vecL_powB, vecL_powB]
      exact Finset.sum_congr rfl fun k hk => by rw [hrep k (Finset.mem_range.1 hk)]
    rw [lget_eq_of_vecL_eq hmax hv i hi]
  set rows := C.n * (D2 + 1) with hrows
  -- the matrix applied to a vector
  have hrow : ∀ r : ℕ, r < rows → r / (D2 + 1) < C.n := fun r hr => by
    rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos _)]; exact hr
  have hA : ∀ (x : Fin us'.length → ℚ) (r : Fin rows),
      ((fun (r : Fin rows) (c : Fin us'.length) => (lget (Ps.getD c []) (r / (D2 + 1))).coeff (r % (D2 + 1)) :
        Matrix (Fin rows) (Fin us'.length) ℚ) *ᵥ x) r =
      (tp (lget (prodCoords C.n (mcPow C) u (combU C.n us' (extV x))) (r / (D2 + 1)))).coeff (r % (D2 + 1)) := by
    intro x r
    rw [hlin _ _ (hrow r r.2), finsetSum_coeff, ← Fin.sum_univ_eq_sum_range]
    simp only [Matrix.mulVec, dotProduct, coeff_C_mul, extV, Fin.is_lt, dite_true, Fin.eta,
      CPolynomial.coeff_toPoly]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  have hb : ∀ r : Fin rows, (fun r : Fin rows => (lget rhs (r / (D2 + 1))).coeff (r % (D2 + 1))) r =
      (tp (lget rhs (r / (D2 + 1)))).coeff (r % (D2 + 1)) := fun r => CPolynomial.coeff_toPoly _ _
  have hX0 : ((fun (r : Fin rows) (c : Fin us'.length) => (lget (Ps.getD c []) (r / (D2 + 1))).coeff (r % (D2 + 1)) :
        Matrix (Fin rows) (Fin us'.length) ℚ) *ᵥ fun c => x0 c) =
      fun r : Fin rows => (lget rhs (r / (D2 + 1))).coeff (r % (D2 + 1)) := by
    funext r
    rw [hA, CPolynomial.coeff_toPoly, combU_congr C.n us' _ x0 fun c hc => by simp [extV, hc], hsol _ (hrow r r.2)]
  split
  · rename_i y hy
    exfalso
    have hspec := (solveF_cases _ _ _ _).2 y hy
    obtain ⟨hyA, hyb⟩ := hspec
    apply hyb
    rw [← hX0]
    refine (Matrix.dotProduct_mulVec _ _ _).trans ?_
    refine (congrArg (· ⬝ᵥ (fun c : Fin us'.length => x0 c)) hyA).trans ?_
    exact zero_dotProduct _
  · rename_i x hx
    have hspec := (solveF_cases _ _ _ _).1 x hx
    refine ⟨_, rfl, length_combU _ _ _, fun i hi => tp_injective ?_⟩
    ext t
    by_cases ht : t ≤ D2
    · have hr : i * (D2 + 1) + t < rows := by rw [hrows]; nlinarith
      have h1 := congrFun hspec ⟨i * (D2 + 1) + t, hr⟩
      rw [hA] at h1
      rw [CPolynomial.coeff_toPoly] at h1
      have hdiv : (i * (D2 + 1) + t) / (D2 + 1) = i := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos _), Nat.div_eq_of_lt (by omega), zero_add]
      have hmod : (i * (D2 + 1) + t) % (D2 + 1) = t := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      simp only [hdiv, hmod] at h1
      exact h1
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdegP _ i hi) (by omega)),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdegR i) (by omega))]
end

end Risch.AlgC.M1
