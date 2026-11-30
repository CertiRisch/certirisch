import Risch.AlgC.M2.Defs
import Risch.G5.Base.S1Prep

/-!
# ADR 0058 part A, S3: Kummer independence of the holomorphic coefficient functions (A.3)

**M2-S5b `holoFn_linIndep`**: if `1, y, …, y^{n−1}` are independent over `k[x]` (`hirr`), the
functions `xⁱ·y⁻ʲ`, `(i, j) ∈ holoIdx n (deg f)`, are independent over `k`. Multiplying a relation
`Σ g_r xⁱʳ y^{−jʳ} = 0` by `yⁿ` gives `Σ_m c_m(x) yᵐ = 0` with `c_m = Σ_{n − j_r = m} g_r Xⁱʳ`
(`1 ≤ j_r < n`, `mem_holoIdx`); `hirr` makes every `c_m` zero, and since `holoIdx` has no repeated
pair (`nodup_holoIdx`), the coefficient of `Xⁱʳ` in `c_{n − j_r}` is `g_r`.
-/

namespace Risch.AlgC.M2

open CompPoly Risch.GC Risch.G5 Polynomial

lemma nodup_holoIdx (n d : ℕ) : (holoIdx n d).Nodup := by
  unfold holoIdx
  refine List.nodup_flatMap.2 ⟨fun j' _ => ?_, ?_⟩
  · refine List.Nodup.filterMap (fun i i' ij hi hi' => ?_) List.nodup_range
    split_ifs at hi hi'
    · rw [Option.mem_def, Option.some.injEq] at hi hi'
      rw [← hi'] at hi
      exact (Prod.mk.inj hi).1
    all_goals simp at hi hi'
  · refine List.nodup_range.pairwise_of_forall_ne fun j₁ _ j₂ _ hne => ?_
    simp only [Function.onFun]
    refine List.disjoint_left.2 fun ij h1 h2 => hne ?_
    simp only [List.mem_filterMap, List.mem_range, Option.ite_none_right_eq_some,
      Option.some.injEq] at h1 h2
    obtain ⟨_, _, _, rfl⟩ := h1
    obtain ⟨_, _, _, h⟩ := h2
    simp only [Prod.mk.injEq] at h
    omega

section Wronskian

variable {L : Type} [Field L] [CharZero L] [Differential L]

/-- **M2-S5b (new; Kummer independence, M-2).** If `1, y, …, y^{n−1}` are independent over
`k[x]` (`Yⁿ − T` irreducible over `k(x)`: so over the constants, by `gcd(n, deg T) = 1`), the
`xⁱ·y⁻ʲ` are independent over `k`. -/
theorem holoFn_linIndep {k : Type} [Field k] [Algebra k L] (n : ℕ) (f : PQ) (x y : L) (hy0 : y ≠ 0)
    (hirr : ∀ c : Fin n → Polynomial k, (∑ j, Polynomial.aeval x (c j) * y ^ (j : ℕ)) = 0 → c = 0) :
    LinearIndependent k (holoFn n f x y) := by
  classical
  have hmem : ∀ r : Fin (holoIdx n f.natDegree).length, 1 ≤ (holoIdx n f.natDegree)[r].2 ∧ (holoIdx n f.natDegree)[r].2 < n := fun r => by
    have := mem_holoIdx (n := n) (d := f.natDegree) (i := (holoIdx n f.natDegree)[r].1) (j := (holoIdx n f.natDegree)[r].2)
      (by rw [Prod.mk.eta]; exact List.getElem_mem _)
    exact ⟨this.1, this.2.1⟩
  -- the index `n − j_r` of each term
  let m : Fin (holoIdx n f.natDegree).length → Fin n := fun r => ⟨n - (holoIdx n f.natDegree)[r].2, by have := hmem r; omega⟩
  refine Fintype.linearIndependent_iff.2 fun g hg r0 => ?_
  let c : Fin n → Polynomial k := fun j =>
    ∑ r : Fin (holoIdx n f.natDegree).length, if m r = j then Polynomial.monomial (holoIdx n f.natDegree)[r].1 (g r) else 0
  have hc : (∑ j, Polynomial.aeval x (c j) * y ^ (j : ℕ)) = 0 := by
    have hterm : ∀ r : Fin (holoIdx n f.natDegree).length,
        algebraMap k L (g r) * x ^ (holoIdx n f.natDegree)[r].1 * y ^ (m r : ℕ) = y ^ n * (g r • holoFn n f x y r) := by
      intro r
      have hj := hmem r
      have hy : y ^ n = y ^ (m r : ℕ) * y ^ (holoIdx n f.natDegree)[r].2 := by
        rw [← pow_add]; congr 1; simp only [m]; omega
      simp only [holoFn, Algebra.smul_def, hy]
      field_simp
    calc (∑ j, Polynomial.aeval x (c j) * y ^ (j : ℕ))
        = ∑ j : Fin n, ∑ r : Fin (holoIdx n f.natDegree).length,
            if m r = j then algebraMap k L (g r) * x ^ (holoIdx n f.natDegree)[r].1 * y ^ (j : ℕ) else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [c, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          split_ifs
          · rw [Polynomial.aeval_monomial]
          · rw [map_zero, zero_mul]
      _ = ∑ r : Fin (holoIdx n f.natDegree).length, algebraMap k L (g r) * x ^ (holoIdx n f.natDegree)[r].1 * y ^ (m r : ℕ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_ite_eq]
          simp
      _ = y ^ n * ∑ r, g r • holoFn n f x y r := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ => hterm r
      _ = 0 := by rw [hg, mul_zero]
  have h0 := congrArg (fun c : Fin n → Polynomial k => (c (m r0)).coeff (holoIdx n f.natDegree)[r0].1) (hirr c hc)
  simp only [c, Pi.zero_apply, Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at h0
  rw [Finset.sum_eq_single r0] at h0
  · simpa using h0
  · intro r _ hr
    split_ifs with hmr
    · rw [Polynomial.coeff_monomial, ite_eq_right_iff.2 (fun h => absurd h ?_)]
      intro hi
      apply hr
      have hj : (holoIdx n f.natDegree)[r].2 = (holoIdx n f.natDegree)[r0].2 := by
        have := congrArg Fin.val hmr
        simp only [m] at this
        have := hmem r; have := hmem r0
        omega
      exact Fin.ext ((nodup_holoIdx n f.natDegree).getElem_inj_iff.1 (Prod.ext hi hj))
    · rfl
  · simp

end Wronskian

end Risch.AlgC.M2
