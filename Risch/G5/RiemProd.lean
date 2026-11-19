import Risch.G5.RedMul
import Risch.G5.RedNorm
import Risch.G5.RiemDefs

/-!
# G5c milestone 3 (C3c, algebra): products and the adjugate in `K[x][y]/(yⁿ − F)`

* `exists_prodRep`: every product `b₁·b₂` has coordinates (`IsProdRep`, milestone 2): the remainder
  of `Σ b₁ₖyᵏ · Σ b₂ₖyᵏ` modulo the monic `yⁿ − F`.
* `exists_invRep`: `b·b̃ = N(b)` for `b̃` the first column of the adjugate of the multiplication
  matrix (`M·adj M = det M`; `row_mulMatG`: multiplication by `b` acts on coordinates through `M`).
-/

namespace Risch.G5

open Polynomial

variable {K : Type*} [Field K]

lemma sumCX_cstK (n : ℕ) (hn : 0 < n) (q : K[X]) : sumCX (cstK n q) = C q := by
  rw [sumCX, Finset.sum_eq_single ⟨0, hn⟩]
  · simp [cstK]
  · intro j _ hj
    have : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
    simp [cstK, this]
  · simp

/-- **Products have coordinates.** -/
lemma exists_prodRep (n : ℕ) (hn : 0 < n) (F : K[X]) (b₁ b₂ : Fin n → K[X]) :
    ∃ b₃, IsProdRep n F b₁ b₂ b₃ := by
  set G : (K[X])[X] := X ^ n - C F
  have hG : G.Monic := monic_X_pow_sub_C F (by omega)
  have hG1 : G ≠ 1 := fun h => by
    have := congrArg natDegree h
    rw [natDegree_X_pow_sub_C, natDegree_one] at this
    omega
  set r := (sumCX b₁ * sumCX b₂) %ₘ G
  refine ⟨fun k => r.coeff k, ?_⟩
  have hdeg : r.natDegree < n := by
    have := natDegree_modByMonic_lt (sumCX b₁ * sumCX b₂) hG hG1
    rwa [natDegree_X_pow_sub_C] at this
  have hr : sumCX (fun k : Fin n => r.coeff k) = r := by
    rw [sumCX, Fin.sum_univ_eq_sum_range (fun k => C (r.coeff k) * X ^ k)]
    conv_rhs => rw [as_sum_range' r n hdeg]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [C_mul_X_pow_eq_monomial]
  unfold IsProdRep
  rw [hr]
  refine ⟨(sumCX b₁ * sumCX b₂) /ₘ G, ?_⟩
  have := modByMonic_add_div (sumCX b₁ * sumCX b₂) G
  linear_combination (-1 : (K[X])[X]) * this

/-- **The adjugate inverts up to the norm:** `b·b̃ = N(b)`. -/
lemma exists_invRep (n : ℕ) (hn : 0 < n) (F : K[X]) (b : Fin n → K[X]) :
    ∃ c : Fin n → K[X], IsProdRep n F b c (cstK n (nrmK n F b)) := by
  classical
  set M := mulMatK n F b
  set e₀ : Fin n → K[X] := Pi.single ⟨0, hn⟩ 1
  set w : Fin n → K[X] := (Matrix.adjugate M).mulVec e₀
  refine ⟨w, ?_⟩
  set G : (K[X])[X] := X ^ n - C F
  set φ := AdjoinRoot.of G
  set y := AdjoinRoot.root G
  have hy : y ^ n = φ F := by
    have h := (AdjoinRoot.mk_self (f := G))
    rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
    exact sub_eq_zero.1 h
  have hmk : ∀ v : Fin n → K[X], AdjoinRoot.mk G (sumCX v) = ∑ k : Fin n, φ (v k) * y ^ (k : ℕ) := by
    intro v
    simp only [sumCX, map_sum, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    rfl
  -- `M·w = det M • e₀`
  have hMw : M.mulVec w = (nrmK n F b) • e₀ := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  -- the row identity, mapped to the quotient
  have hrow := row_mulMatG n (φ F) y hy (fun k => φ (b k))
  have hM' : ∀ i j, φ (M i j) = mulMatG n (φ F) (fun k => φ (b k)) i j := by
    intro i j
    have := congrFun (congrFun (map_mulMatG φ n F b) i) j
    simpa [M, mulMatK_eq] using this
  unfold IsProdRep
  rw [← AdjoinRoot.mk_eq_zero, map_sub, map_mul, hmk, hmk, hmk]
  -- `Σᵢ yⁱ φ((Mw)ᵢ) = b(y)·w(y)`
  have key1 : ∀ j : Fin n, ∑ i : Fin n, φ (M i j) * φ (w j) * y ^ (i : ℕ) =
      (∑ k : Fin n, φ (b k) * y ^ (k : ℕ)) * (φ (w j) * y ^ (j : ℕ)) := by
    intro j
    simp only [hM']
    have := hrow j
    calc ∑ i : Fin n, mulMatG n (φ F) (fun k => φ (b k)) i j * φ (w j) * y ^ (i : ℕ)
        = (∑ i : Fin n, y ^ (i : ℕ) * mulMatG n (φ F) (fun k => φ (b k)) i j) * φ (w j) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ k : Fin n, φ (b k) * y ^ (k : ℕ)) * (φ (w j) * y ^ (j : ℕ)) := by rw [this]; ring
  have key : ∑ i : Fin n, φ ((M.mulVec w) i) * y ^ (i : ℕ) =
      (∑ k : Fin n, φ (b k) * y ^ (k : ℕ)) * ∑ j : Fin n, φ (w j) * y ^ (j : ℕ) := by
    rw [Finset.mul_sum, ← Finset.sum_congr rfl (fun j _ => key1 j), Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul]
  rw [← key, hMw]
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp [e₀, cstK]
    · intro j _ hj
      have : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
      simp [cstK, this]
    · simp
  · intro i _ hi
    simp [e₀, hi]
  · simp

end Risch.G5
