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

section GridSec

open MvPolynomial

variable {n : ℕ} (b : Basis (Fin n) R S) (p : Ideal R)

/-- The structure constants of `b`. -/
noncomputable def mtab (j k l : Fin n) : R := b.repr (b j * b k) l

/-- The `b`-coordinates of `(Σ Xⱼ bⱼ)ⁱ` over `(R ⧸ p)[X₀, …, Xₙ₋₁]`. -/
noncomputable def gpow : ℕ → Fin n → MvPolynomial (Fin n) (R ⧸ p)
  | 0, l => MvPolynomial.C (Ideal.Quotient.mk p (b.repr 1 l))
  | i + 1, l => ∑ j : Fin n, ∑ k : Fin n, MvPolynomial.X j * gpow i k * MvPolynomial.C (Ideal.Quotient.mk p (mtab b j k l))

/-- The generic determinant. -/
noncomputable def gdet : MvPolynomial (Fin n) (R ⧸ p) :=
  (Matrix.of fun (l i : Fin n) => gpow b p (i : ℕ) l).det

/-- `Σ cⱼ bⱼ`. -/
noncomputable def elt (c : Fin n → R) : S := ∑ j : Fin n, c j • b j

lemma repr_mul_elt (c : Fin n → R) (x : S) (l : Fin n) :
    b.repr (elt b c * x) l = ∑ j : Fin n, ∑ k : Fin n, c j * b.repr x k * mtab b j k l := by
  conv_lhs => rw [show x = ∑ k : Fin n, b.repr x k • b k from (b.sum_repr x).symm]
  simp only [elt, Finset.sum_mul_sum, smul_mul_smul_comm, map_sum, map_smul, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul, mtab]

lemma eval_gpow (c : Fin n → R) (i : ℕ) (l : Fin n) :
    eval (fun j => Ideal.Quotient.mk p (c j)) (gpow b p i l) =
      Ideal.Quotient.mk p (b.repr (elt b c ^ i) l) := by
  induction i generalizing l with
  | zero => simp [gpow]
  | succ i ih =>
    simp only [gpow, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, ih, pow_succ', repr_mul_elt, map_mul]

lemma eval_gdet (c : Fin n → R) :
    eval (fun j => Ideal.Quotient.mk p (c j)) (gdet b p) =
      Ideal.Quotient.mk p (b.det fun i : Fin n => elt b c ^ (i : ℕ)) := by
  rw [gdet, RingHom.map_det, Basis.det_apply, RingHom.map_det]
  congr 1
  ext l i
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, eval_gpow, Basis.toMatrix_apply]

lemma degreeOf_gpow [Nontrivial (R ⧸ p)] (j : Fin n) (i : ℕ) (l : Fin n) : degreeOf j (gpow b p i l) ≤ i := by
  classical
  induction i generalizing l with
  | zero => simp only [gpow, MvPolynomial.degreeOf_C, le_refl]
  | succ i ih =>
    simp only [gpow]
    refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun j' _ => ?_)
    refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun k _ => ?_)
    refine (degreeOf_mul_le _ _ _).trans ?_
    rw [MvPolynomial.degreeOf_C, add_zero]
    refine (degreeOf_mul_le _ _ _).trans ?_
    have h1 : degreeOf j (MvPolynomial.X j' : MvPolynomial (Fin n) (R ⧸ p)) ≤ 1 := by
      rw [degreeOf_X]; split_ifs <;> omega
    have := ih k
    omega

lemma degreeOf_gdet [Nontrivial (R ⧸ p)] (j : Fin n) : degreeOf j (gdet b p) ≤ n * (n - 1) / 2 := by
  classical
  rw [gdet, Matrix.det_apply']
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun σ _ => ?_)
  refine (degreeOf_mul_le _ _ _).trans ?_
  rw [← map_intCast (MvPolynomial.C : R ⧸ p →+* MvPolynomial (Fin n) (R ⧸ p)), MvPolynomial.degreeOf_C, zero_add]
  refine (degreeOf_prod_le _ _ _).trans ?_
  calc ∑ i : Fin n, degreeOf j ((Matrix.of fun (l i : Fin n) => gpow b p (i : ℕ) l) (σ i) i)
      ≤ ∑ i : Fin n, (i : ℕ) := Finset.sum_le_sum fun i _ => by
        simpa using degreeOf_gpow b p j (i : ℕ) (σ i)
    _ = n * (n - 1) / 2 := by rw [Fin.sum_univ_eq_sum_range (fun i => i) n, Finset.sum_range_id]

/-- **G2 (the grid).** If some `θ₀` has `b.det(θ₀ⁱ) ∉ p`, then some `θ = Σ cⱼ bⱼ` with every `cⱼ ∈ {0, …, D}`,
`D = n(n − 1)/2`, does too. -/
theorem exists_grid [p.IsMaximal] [CharZero (R ⧸ p)] (θ₀ : S)
    (h₀ : b.det (fun i : Fin n => θ₀ ^ (i : ℕ)) ∉ p) :
    ∃ m : Fin n → ℕ, (∀ j, m j ≤ n * (n - 1) / 2) ∧
      b.det (fun i : Fin n => elt b (fun j => (m j : R)) ^ (i : ℕ)) ∉ p := by
  classical
  set D := n * (n - 1) / 2
  have hθ₀ : θ₀ = elt b (fun j => b.repr θ₀ j) := (b.sum_repr θ₀).symm
  have hne : gdet b p ≠ 0 := by
    intro h0
    apply h₀
    rw [← Ideal.Quotient.eq_zero_iff_mem, hθ₀, ← eval_gdet, h0, map_zero]
  set G : Fin n → Finset (R ⧸ p) := fun _ => (Finset.range (D + 1)).image (Nat.cast : ℕ → R ⧸ p)
  have hcard : ∀ j, (G j).card = D + 1 := fun j => by
    simp only [G]
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hdeg : ∀ j, degreeOf j (gdet b p) < (G j).card := fun j => by
    rw [hcard j]; exact Nat.lt_succ_of_le (degreeOf_gdet b p j)
  by_contra hall
  push Not at hall
  apply hne
  refine eq_zero_of_eval_zero_at_prod_finset _ G hdeg fun x hx => ?_
  have hm : ∀ j, ∃ m : ℕ, m ≤ D ∧ (m : R ⧸ p) = x j := fun j => by
    obtain ⟨m, hm, hmx⟩ := Finset.mem_image.1 (hx j)
    exact ⟨m, Nat.lt_succ_iff.1 (Finset.mem_range.1 hm), hmx⟩
  choose m hmD hmx using hm
  have hx' : x = fun j => Ideal.Quotient.mk p ((m j : ℕ) : R) := by
    funext j; rw [map_natCast, hmx]
  rw [hx', eval_gdet, Ideal.Quotient.eq_zero_iff_mem]
  by_contra hnot
  exact hnot (hall m hmD)

end GridSec

/-- **A-S4 + G1 + G2.** Over a Dedekind `S` finite over `R` with basis `b`, at a maximal `p` with `R ⧸ p` of
characteristic 0 and `pS ≠ ⊥`: some grid point `θ = Σ mⱼ bⱼ`, `0 ≤ mⱼ ≤ n(n − 1)/2`, has `b.det(θⁱ) ∉ p`. -/
theorem exists_grid_theta [IsDedekindDomain S] [Module.Finite R S] {n : ℕ} (b : Basis (Fin n) R S)
    (p : Ideal R) [p.IsMaximal] [CharZero (R ⧸ p)] (hI : p.map (algebraMap R S) ≠ ⊥) :
    ∃ m : Fin n → ℕ, (∀ j, m j ≤ n * (n - 1) / 2) ∧
      b.det (fun i : Fin n => elt b (fun j => (m j : R)) ^ (i : ℕ)) ∉ p := by
  obtain ⟨θ, hθ⟩ := exists_theta p hI
  exact exists_grid b p θ (det_pow_notMem b p θ hθ)

end Risch.GC.C2
