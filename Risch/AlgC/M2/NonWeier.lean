import Risch.AlgC.M2.Wronskian
import Risch.AlgC.M2.Kummer
import Risch.AlgC.M2.Realiz
import Risch.AlgC.M2.Eval
import Risch.AlgC.M2.Normal

/-!
# ADR 0058 part A, S3: `Ŵ ≢ 0` and the route (a) abscissa (A.2, A.3; review M-2)

* **M2-S3c `taylorDetR_ne_zero`**: in the realization at the point at infinity
  (`exists_realization`: `x′ = 1`, `x` transcendental, `yⁿ = T(x)`, constants `k` with `1, y, …,
  y^{n−1}` independent over `k[x]`), M2-S3b gives `taylorDetR(x) = y^e · det(Taylor coefficients)`,
  M2-S5a turns the determinant into `Π 1/k! · W`, and M2-S5′ with M2-S5b makes `W ≠ 0`.
* **M2-S3 `exists_nonWeierA`**: `T·num(taylorDetR)` is a nonzero polynomial, so some integer `z` is
  not a root; M2-S3a reads `Ŵ(z) ≠ 0` there, and `zOrder` reaches every integer.
-/

namespace Risch.AlgC.M2

open CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1
open scoped Differential

/-- `zOrder` reaches every integer. -/
lemma exists_zOrder_eq (z : ℤ) : ∃ k, zOrder k = z := by
  rcases le_or_gt z 0 with hz | hz
  · refine ⟨2 * z.natAbs, ?_⟩
    unfold zOrder
    rw [if_neg (by omega)]
    omega
  · refine ⟨2 * z.natAbs - 1, ?_⟩
    unfold zOrder
    rw [if_pos (by omega)]
    omega

/-- The shape facts of a `superM1` curve. -/
lemma superM1_shape {C : Curve} (h : superM1 C = true) {f : PQ} (hf : superF C = some f) :
    2 ≤ C.n ∧ Nat.gcd C.n f.natDegree = 1 ∧ 1 ≤ supGenus C.n f.natDegree ∧ 1 ≤ f.natDegree := by
  have hsc : inScope5 C = true := by
    have h' := h
    simp only [superM1, Bool.and_eq_true] at h'
    exact h'.1
  simp only [inScope5, hf, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsc
  refine ⟨two_le_n_of_superF hf, hsc.1, hsc.2, ?_⟩
  by_contra h0
  have : supGenus C.n f.natDegree = 0 := by
    rw [show f.natDegree = 0 by omega]; simp [supGenus]
  omega

/-- **M2-S3c (new; `Ŵ ≢ 0`, M-2).** On G5's curves the generic determinant is nonzero: M2-S3b in a
realization of the function field (constants `k` algebraically closed, `x′ = 1`), M2-S5a, M2-S5′,
M2-S5b. Then M2-S3 (`exists_nonWeierA`) follows: `T·num(taylorDetR)` has finitely many roots, and
M2-S3a. -/
theorem taylorDetR_ne_zero (C : Curve) (h : superM1 C = true) (f : PQ) (hf : superF C = some f) :
    taylorDetR C.n f ≠ 0 := by
  obtain ⟨hn2, hgcd, -, hd⟩ := superM1_shape h hf
  have hdeg : (CPolynomial.toPoly f).natDegree = f.natDegree := (CPolynomial.natDegree_toPoly f).symm
  obtain ⟨k, L, _, _, _, _, _, _, x, y, hx, hxt, hy, hy0, hk, hkc, hirr⟩ :=
    Risch.Realiz.exists_realization C.n hn2 (CPolynomial.toPoly f) (by rw [hdeg]; exact hd)
      (by rw [hdeg]; exact hgcd)
  intro h0
  have hN := taylorDetR_normal C.n f hgcd x y hx hxt hy hy0
  rw [h0, RatFunc.eval_zero, det_taylorPS] at hN
  have hW := wronskianD_ne_zero hk hkc (holoFn C.n f x y) (holoFn_linIndep C.n f x y hy0 hirr)
  have hfac : (∏ k : Fin (holoIdx C.n f.natDegree).length, (((k : ℕ).factorial : L))⁻¹) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  exact (mul_ne_zero (pow_ne_zero _ hy0) (mul_ne_zero hfac hW)) hN.symm

/-- **M2-S3 (new; step a1, D4 (i)).** On G5's curves a route (a) abscissa exists in the fixed
order (`Ŵ` is a nonzero rational function of `x₀`, by the Wronskian criterion M2-S5). -/
theorem exists_nonWeierA (C : Curve) (h : superM1 C = true) (f : PQ) (hf : superF C = some f) :
    ∃ k, nonWeierA C.n f (zOrder k) = true := by
  classical
  obtain ⟨-, -, -, hd⟩ := superM1_shape h hf
  have hR := taylorDetR_ne_zero C h f hf
  set r := taylorDetR C.n f
  have hf0 : CPolynomial.toPoly f ≠ 0 := by
    intro h0
    have : f.natDegree = 0 := by rw [CPolynomial.natDegree_toPoly, h0, Polynomial.natDegree_zero]
    omega
  have hP : CPolynomial.toPoly f * r.num ≠ 0 := mul_ne_zero hf0 (RatFunc.num_ne_zero hR)
  -- an integer that is not a root
  obtain ⟨z, hz⟩ : ∃ z : ℤ, ¬ (CPolynomial.toPoly f * r.num).IsRoot (z : ℚ) := by
    by_contra hall
    push_neg at hall
    have hfin := (CPolynomial.toPoly f * r.num).roots.toFinset.finite_toSet
    have hinj : Function.Injective (fun z : ℤ => (z : ℚ)) := Int.cast_injective
    refine Set.infinite_univ (α := ℤ) (Set.Finite.subset (hfin.preimage hinj.injOn) fun z _ => ?_)
    simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset]
    exact (Polynomial.mem_roots hP).2 (hall z)
  obtain ⟨k, hk⟩ := exists_zOrder_eq z
  refine ⟨k, ?_⟩
  rw [hk]
  simp only [Polynomial.IsRoot, Polynomial.eval_mul, mul_eq_zero, not_or] at hz
  have hfz : f.eval (z : ℚ) ≠ 0 := by rw [CPolynomial.eval_toPoly]; exact hz.1
  obtain ⟨hden, hval⟩ := taylorDetR_eval C.n f z hfz
  unfold nonWeierA
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  refine ⟨hfz, ?_⟩
  rw [← hval, RatFunc.eval]
  refine div_ne_zero ?_ ?_
  · simpa [Polynomial.eval₂_id] using hz.2
  · simpa [Polynomial.eval₂_id] using hden

end Risch.AlgC.M2
