import Risch.GC.C2.MonoLocal
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Combinatorics.Nullstellensatz

/-!
# ADR 0065 C2, amendment A: A-S5 in abstract form

* **G1 `det_pow_notMem`**: if `R[θ] + pS = S`, then for any `R`-basis `b` of `S` the determinant of the
  `b`-coordinates of `1, θ, …, θⁿ⁻¹` is not in `p` (Cayley–Hamilton bounds the powers; a matrix identity mod `p`).
* **G2 `exists_grid`**: some `θ = Σ cⱼ bⱼ` with every `cⱼ ∈ {0, …, D}`, `D = n(n − 1)/2`, has that determinant
  outside `p` (the generic determinant over `R ⧸ p` has degree `≤ D` in each variable and is nonzero by A-S4; the
  Combinatorial Nullstellensatz, `MvPolynomial.eq_zero_of_eval_zero_at_prod_finset`).

§12.7.2, "Why the search always succeeds".
-/

namespace Risch.GC.C2

open Ideal Polynomial Module

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- Coordinates of an element of `pS` lie in `p`. -/
lemma repr_mem_of_mem_map {n : ℕ} (b : Basis (Fin n) R S) (p : Ideal R) {x : S}
    (hx : x ∈ p.map (algebraMap R S)) (l : Fin n) : b.repr x l ∈ p := by
  have hx' : x ∈ (p • (⊤ : Submodule R S)) := by
    rw [Ideal.smul_top_eq_map]; exact hx
  refine Submodule.smul_induction_on hx' (fun a ha s _ => ?_) (fun x y hx hy => ?_)
  · rw [map_smul, Finsupp.smul_apply, smul_eq_mul]; exact p.mul_mem_right _ ha
  · rw [map_add, Finsupp.add_apply]; exact p.add_mem hx hy

/-- Elements of `R[θ]` are `R`-combinations of `1, θ, …, θⁿ⁻¹` (Cayley–Hamilton). -/
lemma exists_coeffs_of_mem_adjoin {n : ℕ} (b : Basis (Fin n) R S) [Nontrivial R] (θ : S) {a : S}
    (ha : a ∈ Algebra.adjoin R {θ}) : ∃ r : Fin n → R, a = ∑ i : Fin n, r i • θ ^ (i : ℕ) := by
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  set χ := (Algebra.lmul R S θ).charpoly
  have hχm : χ.Monic := LinearMap.charpoly_monic _
  have hχd : χ.natDegree = n := by
    rw [LinearMap.charpoly_natDegree, Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hχ0 : aeval θ χ = 0 := by
    have h := LinearMap.aeval_self_charpoly (Algebra.lmul R S θ)
    rw [Polynomial.aeval_algHom_apply] at h
    have := congrArg (fun f : Module.End R S => f 1) h
    simpa [χ] using this
  rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
  obtain ⟨Q, hQa⟩ := ha
  have hQa' : a = aeval θ Q := hQa.symm
  subst hQa'
  have hQ : aeval θ Q = aeval θ (Q %ₘ χ) := by
    conv_lhs => rw [← Polynomial.modByMonic_add_div Q χ]
    rw [map_add, map_mul, hχ0, zero_mul, add_zero]
  by_cases hn : n = 0
  · subst hn
    have : Q %ₘ χ = 0 := by
      rw [Polynomial.modByMonic_eq_zero_iff_dvd hχm]
      rw [Polynomial.eq_one_of_monic_natDegree_zero hχm hχd]; exact one_dvd _
    exact ⟨fun _ => 0, by rw [hQ, this, map_zero]; simp⟩
  have hdeg : (Q %ₘ χ).natDegree < n := by
    rcases eq_or_ne (Q %ₘ χ) 0 with h0 | h0
    · rw [h0, natDegree_zero]; omega
    · have := Polynomial.degree_modByMonic_lt Q hχm
      rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hχm.ne_zero, hχd] at this
      exact_mod_cast this
  refine ⟨fun i => (Q %ₘ χ).coeff i, ?_⟩
  rw [hQ, Polynomial.aeval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range (fun i => (Q %ₘ χ).coeff i • θ ^ i)]

/-- **G1.** If `R[θ] + pS = S`, the determinant of the `b`-coordinates of the powers of `θ` is outside `p`. -/
theorem det_pow_notMem {n : ℕ} (b : Basis (Fin n) R S) (p : Ideal R) [p.IsMaximal] (θ : S)
    (hθ : ∀ t : S, ∃ a ∈ Algebra.adjoin R {θ}, t - a ∈ p.map (algebraMap R S)) :
    b.det (fun i : Fin n => θ ^ (i : ℕ)) ∉ p := by
  classical
  have : Nontrivial R := ⟨⟨0, 1, fun h => ‹p.IsMaximal›.ne_top (p.eq_top_of_isUnit_mem
    (p.zero_mem) (by rw [h]; exact isUnit_one))⟩⟩
  -- `b j = Σ r j i • θⁱ + e j`, `e j ∈ pS`
  have hdec : ∀ j : Fin n, ∃ r : Fin n → R, b j - ∑ i : Fin n, r i • θ ^ (i : ℕ) ∈ p.map (algebraMap R S) := by
    intro j
    obtain ⟨a, ha, hja⟩ := hθ (b j)
    obtain ⟨r, rfl⟩ := exists_coeffs_of_mem_adjoin b θ ha
    exact ⟨r, hja⟩
  choose r hr using hdec
  set V : Matrix (Fin n) (Fin n) R := b.toMatrix (fun i : Fin n => θ ^ (i : ℕ))
  set W : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => r j i
  have hVW : (V * W).map (Ideal.Quotient.mk p) = 1 := by
    ext l j
    have h := repr_mem_of_mem_map b p (hr j) l
    rw [map_sub, Finsupp.sub_apply, map_sum] at h
    simp only [map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
      Basis.repr_self] at h
    rw [Matrix.map_apply, Matrix.mul_apply, Matrix.one_apply]
    have h2 := (Ideal.Quotient.eq_zero_iff_mem).2 h
    rw [map_sub, Finsupp.single_apply] at h2
    simp only [V, W, Basis.toMatrix_apply, Matrix.of_apply]
    rw [map_sum]
    split_ifs with hlj
    · subst hlj; simp only [↓reduceIte, map_one] at h2
      rw [← sub_eq_zero.1 h2 |>.symm]
      simp only [map_sum, map_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    · simp only [Ne.symm hlj, ↓reduceIte, map_zero, zero_sub, neg_eq_zero, map_sum] at h2
      rw [← h2]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_mul, mul_comm]
  have hdet : (Ideal.Quotient.mk p) (V.det) * (Ideal.Quotient.mk p) (W.det) = 1 := by
    rw [RingHom.map_det, RingHom.map_det, ← Matrix.det_mul, ← map_mul, RingHom.mapMatrix_apply, hVW,
      Matrix.det_one]
  rw [Basis.det_apply]
  intro hV
  rw [(Ideal.Quotient.eq_zero_iff_mem).2 hV, zero_mul] at hdet
  exact zero_ne_one hdet

end Risch.GC.C2
