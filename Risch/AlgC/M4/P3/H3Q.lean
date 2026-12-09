import Risch.AlgC.M4.P3.H3
import Risch.AlgC.M4.C2

/-!
# ADR 0062 P3, H3 over `ℚ`: system (11)'s matrix is invertible modulo `V`

* `smoothCp_of_cert`: a Nullstellensatz certificate `a·F + b·F_x + c·F_y = 1` makes `F` smooth over `ℂ_p`.
* `dvd_of_trager_Q`: H3 over `ℚ`, at a prime past every denominator involved (`dvd_of_trager`).
* **H3** `det_coprime`: `det(−kUV′·I + T·Mᵀ)` is coprime to `V` (Trager p. 48: "the determinant of the coefficient
  matrix must be relatively prime to `V`"), so system (11) is solvable by Cramer's rule.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P3

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K

section Cert

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p])

/-- A Nullstellensatz certificate gives smoothness over `ℂ_p`. -/
theorem smoothCp_of_cert (F a b c : K[X][X]) (h : a * F + b * dXL F + c * derivative F = 1)
    (hint : ∀ i j, ‖σ ((F.coeff i).coeff j)‖ ≤ 1) : SmoothCp (bivσ σ F) := by
  intro ξ η h0
  rw [evalPt_eq_evalAt, bivσ_map σ F hint, evalAt_map_eq] at h0
  have h1 := congrArg (fun G => eval₂ (eval₂RingHom (embC σ) ξ) η G) h
  simp only [eval₂_add, eval₂_mul, eval₂_one, h0, mul_zero, zero_add] at h1
  by_contra hno
  push Not at hno
  rw [evalPt_eq_evalAt, derivX_bivσ_map σ F hint, evalAt_map_eq] at hno
  rw [evalPt_eq_evalAt, derivative_bivσ_map σ F hint, evalAt_map_eq] at hno
  rw [hno.1, hno.2, mul_zero, mul_zero, add_zero] at h1
  exact zero_ne_one h1

end Cert

section Q

/-- A prime dividing none of the denominators of a finite set of rationals. -/
theorem exists_prime_avoid (s : Finset ℚ) : ∃ p : ℕ, p.Prime ∧ ∀ q ∈ s, ¬ p ∣ q.den := by
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (s.sup (·.den) + 1)
  refine ⟨p, hpp, fun q hq hdvd => ?_⟩
  have h1 : q.den ≤ s.sup (·.den) := Finset.le_sup (f := (·.den)) hq
  have h2 := Nat.le_of_dvd q.den_pos hdvd
  omega

/-- The coefficients of a bivariate polynomial. -/
noncomputable def coeffs2 (F : ℚ[X][X]) : Finset ℚ :=
  F.support.biUnion fun i => (F.coeff i).support.image fun j => (F.coeff i).coeff j

lemma norm_le_one_of_avoid {p : ℕ} [Fact p.Prime] {q : ℚ} (h : q = 0 ∨ ¬ p ∣ q.den) :
    ‖((algebraMap ℚ ℚ_[p]) q)‖ ≤ 1 := by
  rcases h with rfl | h
  · simp
  · rw [eq_ratCast]; exact Padic.norm_rat_le_one h

lemma coeffs2_mem (F : ℚ[X][X]) (i j : ℕ) : (F.coeff i).coeff j = 0 ∨ (F.coeff i).coeff j ∈ coeffs2 F := by
  by_cases h : (F.coeff i).coeff j = 0
  · exact Or.inl h
  · right
    have hi : i ∈ F.support := by
      rw [mem_support_iff]; intro h0; rw [h0, coeff_zero] at h; exact h rfl
    exact Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_image.2 ⟨j, mem_support_iff.2 h, rfl⟩⟩

/-- **H3 over `ℚ`.** -/
theorem dvd_of_trager_Q (C : Curve) [Fact (Irreducible C.toPolyK)]
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap ℚ (AlgebraicClosure ℚ)))))
    (B : Fin C.n → ℚ[X]) (U V T E : ℚ[X]) (hV0 : V ≠ 0) (hVsq : IsCoprime V (derivative V))
    (hUV : IsCoprime U V) (hTE : T * E = U * V) (M : Fin C.n → Fin C.n → ℚ[X]) (hM : MatId C E M)
    (k : ℕ) (hk : 1 ≤ k) (hZ : ∀ j, V ∣ zCoord C B U V T M k j) : ∀ i, V ∣ B i := by
  classical
  have hFm : C.toPoly.Monic := Risch.GC.K.toPoly_monic C
  have hn1 : 1 ≤ C.n := n_pos C
  obtain ⟨a, z, hz, haz⟩ := Ideal.mem_span_insert.1
    (one_mem_affine C.toPoly hFm C.n (Risch.G5.K.natDegree_toPolyK C) hn1 hsm.1)
  obtain ⟨b, c, hbc⟩ := Ideal.mem_span_pair.1 hz
  have habc : a * C.toPoly + b * dXL C.toPoly + c * derivative C.toPoly = 1 := by rw [haz, ← hbc]; ring
  obtain ⟨p, hp, hpS⟩ := exists_prime_avoid (coeffs2 C.toPoly ∪ (Finset.univ.biUnion fun i => (B i).support.image
    (B i).coeff) ∪ V.support.image V.coeff)
  have : Fact p.Prime := ⟨hp⟩
  set σ : ℚ →+* ℚ_[p] := algebraMap ℚ ℚ_[p]
  have hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1 := fun i j => norm_le_one_of_avoid <| by
    rcases coeffs2_mem C.toPoly i j with h | h
    · exact Or.inl h
    · exact Or.inr (hpS _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
  have hBint : ∀ i j, ‖σ ((B i).coeff j)‖ ≤ 1 := fun i j => norm_le_one_of_avoid <| by
    by_cases h : (B i).coeff j = 0
    · exact Or.inl h
    · exact Or.inr (hpS _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image.2 ⟨j, mem_support_iff.2 h, rfl⟩⟩))))
  have hVint : ∀ j, ‖σ (V.coeff j)‖ ≤ 1 := fun j => norm_le_one_of_avoid <| by
    by_cases h : V.coeff j = 0
    · exact Or.inl h
    · exact Or.inr (hpS _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, mem_support_iff.2 h, rfl⟩)))
  exact dvd_of_trager C σ hsm hint (smoothCp_of_cert σ _ a b c habc hint) B hBint U V T E hVint hV0 hVsq
    hUV hTE M hM k hk hZ

end Q

section Det

open Matrix

/-- System (11)'s coefficient matrix `N = −kUV′·I + T·Mᵀ` (Trager (11), with `Mⱼᵢ`). -/
noncomputable def trMat {n : ℕ} (U V T : ℚ[X]) (M : Fin n → Fin n → ℚ[X]) (k : ℕ) : Matrix (Fin n) (Fin n) ℚ[X] :=
  fun j i => (if i = j then -((k : ℚ[X]) * U * derivative V) else 0) + T * M i j

lemma trMat_mulVec {n : ℕ} (U V T : ℚ[X]) (M : Fin n → Fin n → ℚ[X]) (k : ℕ) (B : Fin n → ℚ[X]) (j : Fin n) :
    (trMat U V T M k *ᵥ B) j = -((k : ℚ[X]) * U * derivative V) * B j + T * ∑ i, B i * M i j := by
  rw [Matrix.mulVec, dotProduct]
  simp only [trMat, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **H3 (Trager p. 48).** `det N` is coprime to `V`: system (11) is uniquely solvable modulo `V` for `k ≥ 1`. -/
theorem det_coprime (C : Curve) [Fact (Irreducible C.toPolyK)]
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap ℚ (AlgebraicClosure ℚ)))))
    (U V T E : ℚ[X]) (hV0 : V ≠ 0) (hVsq : IsCoprime V (derivative V))
    (hUV : IsCoprime U V) (hTE : T * E = U * V) (M : Fin C.n → Fin C.n → ℚ[X]) (hM : MatId C E M)
    (k : ℕ) (hk : 1 ≤ k) : IsCoprime (trMat U V T M k).det V := by
  classical
  refine isCoprime_of_irreducible_dvd (fun h => hV0 h.2) fun π hπ hπd hπV => ?_
  have : Fact (Irreducible π) := ⟨hπ⟩
  set N := trMat U V T M k
  have hdet : (N.map (AdjoinRoot.mk π)).det = 0 := by
    rw [show N.map (AdjoinRoot.mk π) = (AdjoinRoot.mk π).mapMatrix N from rfl, ← RingHom.map_det,
      AdjoinRoot.mk_eq_zero]; exact hπd
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  let B : Fin C.n → ℚ[X] := fun i =>
    Function.surjInv (AdjoinRoot.mk_surjective : Function.Surjective (AdjoinRoot.mk π)) (w i)
  have hB : ∀ i, AdjoinRoot.mk π (B i) = w i := fun i => Function.surjInv_eq _ _
  obtain ⟨q, hq⟩ := hπV
  have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hV0 hq
  -- `B′ = q·B` solves the homogeneous system modulo `V`
  have hNB : ∀ j, π ∣ (N *ᵥ B) j := fun j => by
    rw [← AdjoinRoot.mk_eq_zero, RingHom.map_mulVec]
    have : (AdjoinRoot.mk π ∘ B) = w := funext hB
    rw [this, hw]; rfl
  have hZ : ∀ j, V ∣ zCoord C (fun i => q * B i) U V T M k j := fun j => by
    obtain ⟨r, hr⟩ := hNB j
    rw [trMat_mulVec] at hr
    refine ⟨U * (derivative q * B j + q * derivative (B j)) + r, ?_⟩
    simp only [zCoord, derivative_mul]
    have : T * ∑ i, q * B i * M i j = q * (T * ∑ i, B i * M i j) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    linear_combination q * hr - r * hq
  have hdiv := dvd_of_trager_Q C hsm (fun i => q * B i) U V T E hV0 hVsq hUV hTE M hM k hk hZ
  apply hw0
  funext i
  rw [← hB i, Pi.zero_apply, AdjoinRoot.mk_eq_zero]
  have := hdiv i
  rw [hq, mul_comm π q] at this
  exact (mul_dvd_mul_iff_left hq0).1 this

end Det

end Risch.AlgC.M4.P3
