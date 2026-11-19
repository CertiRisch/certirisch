import Risch.G5.RiemDefs
import Mathlib.NumberTheory.Real.Irrational

/-!
# ADR 0038 amendment E: sanity tests for the definitions E-D1–E-D4 (C1 + C3)

The definitions are not computable, so the evidence is proved lemmas, which the amendment's
proofs-on mutants must break (`notes/decisions/0038E-mutants.json`):
* the draft's sanity lemmas (Appendix A, v2), including `div(x)` on `y² = x + 1` (`prinK_x`);
* the statement-level controls `lkq_q0`, `lkq_offcurve` (Appendix B);
* the review's `RevE.lean` (Appendix B, v2), kept as permanent tests.
-/

namespace Risch.G5

open Polynomial Valued Risch.GC

section SanityE
variable {K : Type*} [Field K]

lemma ordK_zero' (n : ℕ) (hn : 0 < n) (F : K[X]) (P : PtK K) : ordK n F 0 P = ⊤ := by
  have hN : nrmK n F 0 = 0 := by
    have hM : mulMatK n F 0 = 0 := by ext i j; simp [mulMatK]
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [nrmK, hM, Matrix.det_zero]
  rcases P with _ | ⟨ξ, η⟩
  · simp [ordK, hN]
  · simp only [ordK]
    split_ifs
    · simp [shiftK, ofENat]; rfl
    · simp [hN, shiftK, ofENat]; rfl

lemma mulMatK_cstK_one (n : ℕ) (F : K[X]) : mulMatK n F (cstK n 1) = 1 := by
  ext i j
  simp only [mulMatK, cstK, Matrix.one_apply]
  split_ifs <;> simp_all [Fin.ext_iff] <;> omega

lemma nrmK_cstK_one (n : ℕ) (F : K[X]) : nrmK n F (cstK n 1) = 1 := by
  rw [nrmK, mulMatK_cstK_one, Matrix.det_one]

lemma ordK_cstK_one (n : ℕ) (hn : 0 < n) (F : K[X]) (P : PtK K) : ordK n F (cstK n 1) P = 0 := by
  rcases P with _ | ⟨ξ, η⟩
  · simp [ordK, nrmK_cstK_one]
  · simp only [ordK]
    split_ifs
    · rw [Finset.sum_eq_single ⟨0, hn⟩]
      · simp [cstK, shiftK, ofENat]; rfl
      · intro k _ hk
        have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
        simp [cstK, this, shiftK]
      · simp
    · simp [nrmK_cstK_one, shiftK, ofENat]; rfl

/-- Order `0` for a power series with a nonzero constant term. -/
lemma order_zero_of_coeff0 {φ : PowerSeries K} (h : PowerSeries.coeff 0 φ ≠ 0) : φ.order = 0 := by
  exact_mod_cast PowerSeries.order_eq_nat.2 ⟨h, fun i hi => absurd hi (Nat.not_lt_zero _)⟩

/-- The norm of `x` on `y² = F` is `x²`. -/
lemma nrmK_x2 (F : K[X]) : nrmK 2 F (cstK 2 X) = X ^ 2 := by
  simp [nrmK, Matrix.det_fin_two, mulMatK, cstK]; ring

/-- `x` on `y² = F` at an affine non-branch point over `ξ = 0`: order `1`. -/
lemma ordK_x2_zero (F : K[X]) (η : K) (hη : η ≠ 0) : ordK 2 F (cstK 2 X) (some (0, η)) = 1 := by
  simp only [ordK, ne_eq, hη, not_false_eq_true, ite_true]
  have hsum : (∑ k : Fin 2, shiftK (cstK 2 X k) 0 * brK 2 F 0 η ^ (k : ℕ)) = PowerSeries.X := by
    simp [Fin.sum_univ_two, cstK, shiftK]
  rw [hsum, PowerSeries.order_X]; rfl

/-- `x` on `y² = F` at an affine non-branch point over `ξ ≠ 0`: order `0`. -/
lemma ordK_x2_ne (F : K[X]) (ξ η : K) (hξ : ξ ≠ 0) (hη : η ≠ 0) :
    ordK 2 F (cstK 2 X) (some (ξ, η)) = 0 := by
  simp only [ordK, ne_eq, hη, not_false_eq_true, ite_true]
  have hsum : (∑ k : Fin 2, shiftK (cstK 2 X k) ξ * brK 2 F ξ η ^ (k : ℕ)) =
      ((X + C ξ : K[X]) : PowerSeries K) := by
    simp [Fin.sum_univ_two, cstK, shiftK]
  rw [hsum, order_zero_of_coeff0 (by simpa [Polynomial.coeff_coe] using hξ)]; rfl

/-- `x` on `y² = F` at a branch point `(ξ, 0)`, `ξ ≠ 0`: order `0`. -/
lemma ordK_x2_branch (F : K[X]) (ξ : K) (hξ : ξ ≠ 0) :
    ordK 2 F (cstK 2 X) (some (ξ, 0)) = 0 := by
  simp only [ordK, ne_eq, not_true_eq_false, ite_false, nrmK_x2]
  rw [order_zero_of_coeff0]
  · rfl
  · simpa [shiftK, Polynomial.coeff_coe] using pow_ne_zero 2 hξ

/-- **E-D1 on an instance: `div(x) = (0, 1) + (0, −1) − 2∞` on `y² = x + 1`** (`2 ≠ 0`). -/
lemma prinK_x (h2 : (2 : K) ≠ 0) :
    PrinK 2 (X + 1 : K[X])
      (Finsupp.single (some ((0 : K), (1 : K))) 1 + Finsupp.single (some ((0 : K), (-1 : K))) 1 +
        Finsupp.single none (-2)) (cstK 2 X) 1 := by
  have h1 : (1 : K) ≠ -1 := fun h => h2 (by linear_combination h)
  refine ⟨one_ne_zero, ?_, ?_⟩
  · rintro (_ | ⟨ξ, η⟩) hD
    · trivial
    · by_contra hc
      apply hD
      have h01 : (some ((0 : K), (1 : K)) : PtK K) ≠ some (ξ, η) := by
        intro h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; simp [onCurveK] at hc
      have h0m : (some ((0 : K), (-1 : K)) : PtK K) ≠ some (ξ, η) := by
        intro h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; simp [onCurveK] at hc
      simp [h01, h0m]
  rintro (_ | ⟨ξ, η⟩) hP
  · simp only [ordK, nrmK_x2, nrmK_cstK_one, pow_ne_zero 2 X_ne_zero, one_ne_zero, ite_false,
      natDegree_X_pow, natDegree_one]
    simp
  · rw [ordK_cstK_one 2 (by norm_num), zero_add]
    simp only [onCurveK, eval_add, eval_X, eval_one] at hP
    by_cases hη : η = 0
    · subst hη
      have hξ : ξ = -1 := by linear_combination -hP
      subst hξ
      rw [ordK_x2_branch _ _ (neg_ne_zero.2 one_ne_zero)]
      simp
    · by_cases hξ : ξ = 0
      · subst hξ
        rw [ordK_x2_zero _ _ hη]
        have : η = 1 ∨ η = -1 := by
          have : (η - 1) * (η + 1) = 0 := by linear_combination hP
          rcases mul_eq_zero.1 this with h | h
          · exact Or.inl (by linear_combination h)
          · exact Or.inr (by linear_combination h)
        rcases this with rfl | rfl
        · simp [h1]
        · simp [h1.symm]
      · rw [ordK_x2_ne _ _ _ hξ hη]
        simp [hξ]

/-- **E-D1:** the constant `1` has divisor `0`. -/
lemma prinK_one (n : ℕ) (hn : 0 < n) (F : K[X]) : PrinK n F 0 (cstK n 1) 1 :=
  ⟨one_ne_zero, fun P h => by simp at h, fun P _ => by simp [ordK_cstK_one n hn]⟩

/-- **E-D1:** `q = 0` is excluded: otherwise `b = 0`, `q = 0` would make every divisor principal. -/
lemma not_prinK_q0 (n : ℕ) (F : K[X]) (D : PtK K →₀ ℤ) (b : Fin n → K[X]) : ¬ PrinK n F D b 0 :=
  fun h => h.1 rfl

/-- **E-D1:** `b ≠ 0` follows (`ordK q` is finite at `∞`). -/
lemma prinK_b_ne_zero (n : ℕ) (hn : 0 < n) (F : K[X]) (D : PtK K →₀ ℤ) (b : Fin n → K[X]) (q : K[X])
    (h : PrinK n F D b q) : b ≠ 0 := by
  rintro rfl
  have hinf := h.2.2 none trivial
  rw [ordK_zero' n hn] at hinf
  have hN : nrmK n F (cstK n q) ≠ 0 := by
    have : mulMatK n F (cstK n q) = Matrix.diagonal fun _ => q := by
      ext i j
      simp only [mulMatK, cstK, Matrix.diagonal_apply]
      split_ifs <;> simp_all [Fin.ext_iff] <;> omega
    rw [nrmK, this, Matrix.det_diagonal, Finset.prod_const]
    exact pow_ne_zero _ h.1
  simp only [ordK, hN, ite_false] at hinf
  exact WithTop.top_ne_coe (hinf.trans (WithTop.coe_add _ _).symm)

/-- **E-D1:** linear equivalence is reflexive. -/
lemma linEqK_refl (n : ℕ) (hn : 0 < n) (F : K[X]) (D : PtK K →₀ ℤ) : LinEqK n F D D :=
  ⟨cstK n 1, 1, by rw [sub_self]; exact prinK_one n hn F⟩

/-- **E-D1:** `div(x) ∼ 0` on `y² = x + 1`. -/
lemma linEqK_divx (h2 : (2 : K) ≠ 0) :
    LinEqK 2 (X + 1 : K[X])
      (Finsupp.single (some ((0 : K), (1 : K))) 1 + Finsupp.single (some ((0 : K), (-1 : K))) 1 +
        Finsupp.single none (-2)) 0 :=
  ⟨cstK 2 X, 1, by rw [sub_zero]; exact prinK_x h2⟩

lemma map_id_K (P : K[X]) : P.map (algebraMap K K) = P := by
  rw [Algebra.algebraMap_self, Polynomial.map_id]

/-- At an affine point every polynomial `b` has order `≥ 0`. -/
lemma ordK_aff_nonneg (n : ℕ) (F : K[X]) (b : Fin n → K[X]) (ξ η : K) :
    0 ≤ ordK n F b (some (ξ, η)) := by
  have h : ∀ o : ℕ∞, (0 : WithTop ℤ) ≤ ofENat o := fun o => by
    induction o using ENat.recTopCoe with
    | top => exact le_top
    | coe k => exact WithTop.coe_le_coe.2 (Int.natCast_nonneg k)
  simp only [ordK]; split_ifs <;> exact h _

/-- **E-D2:** constants lie in `L(0)`. -/
lemma one_mem_LKq (n : ℕ) (F : K[X]) : cstK n 1 ∈ LKq (K := K) K n F 1 0 := by
  intro P _
  have e : (fun i => (cstK n (1 : K[X]) i).map (algebraMap K K)) = cstK n 1 := by
    funext i; rw [map_id_K]
  rw [e, map_id_K, map_id_K]
  simp

/-- **E-D2:** `x ∉ L(0)` on `y² = x + 1` (its pole at `∞`). -/
lemma x_not_mem_LKq : cstK 2 X ∉ LKq (K := K) K 2 (X + 1) 1 0 := by
  intro h
  have := h none trivial
  have e : (fun i => (cstK 2 (X : K[X]) i).map (algebraMap K K)) = cstK 2 X := by
    funext i; rw [map_id_K]
  rw [e, map_id_K, map_id_K] at this
  simp only [ordK, nrmK_x2, nrmK_cstK_one, pow_ne_zero 2 X_ne_zero, one_ne_zero, ite_false,
    natDegree_X_pow, natDegree_one] at this
  simp at this
  exact absurd (WithTop.coe_le_coe.1 this) (by norm_num)

/-- **E-D2:** `x ∈ L(2∞)` on `y² = x + 1`. -/
lemma x_mem_LKq : cstK 2 X ∈ LKq (K := K) K 2 (X + 1) 1 (Finsupp.single none 2) := by
  intro P _
  have e : (fun i => (cstK 2 (X : K[X]) i).map (algebraMap K K)) = cstK 2 X := by
    funext i; rw [map_id_K]
  rw [e, map_id_K, map_id_K, ordK_cstK_one 2 (by norm_num)]
  rcases P with _ | ⟨ξ, η⟩
  · simp only [ordK, nrmK_x2, pow_ne_zero 2 X_ne_zero, ite_false, natDegree_X_pow]
    simp
  · simpa using ordK_aff_nonneg 2 _ (cstK 2 X) ξ η

/-- **E-D2:** the denominator is read: `1/x ∉ L(0)` on `y² = x + 1` (its pole at `(0, 1)`). -/
lemma inv_x_not_mem_LKq : cstK 2 1 ∉ LKq (K := K) K 2 (X + 1) X 0 := by
  intro h
  have := h (some (0, 1)) (by simp [onCurveK])
  have e : (fun i => (cstK 2 (1 : K[X]) i).map (algebraMap K K)) = cstK 2 1 := by
    funext i; rw [map_id_K]
  rw [e, map_id_K, map_id_K, ordK_x2_zero _ _ one_ne_zero, ordK_cstK_one 2 (by norm_num)] at this
  simp at this
  exact absurd (WithTop.coe_le_coe.1 this) (by norm_num)

end SanityE

section SanityRat

open Complex

/-- The conjugation of `ℂ` restricted to a `ℚ`-subfield. -/
noncomputable def conjOn (L : IntermediateField ℚ ℂ) : L →ₐ[ℚ] ℂ :=
  ((Complex.conjAe.toAlgHom).restrictScalars ℚ).comp L.val

/-- **E-D3:** `{(i, 0)}` is not defined over `ℚ` (conjugation moves it). -/
lemma not_ratK_I : ¬ RatK ℚ (Finsupp.single (some (I, (0 : ℂ))) (1 : ℤ)) := by
  intro h
  have := h I 0 (conjOn _)
  simp [conjOn, Finsupp.single_apply, Complex.ext_iff] at this
  norm_num at this

/-- **E-D3:** `{(0, i)}` is not defined over `ℚ` (the second coordinate is moved too). -/
lemma not_ratK_I2 : ¬ RatK ℚ (Finsupp.single (some ((0 : ℂ), I)) (1 : ℤ)) := by
  intro h
  have := h 0 I (conjOn _)
  simp [conjOn, Finsupp.single_apply, Complex.ext_iff] at this
  norm_num at this

lemma sq_eq_neg_one_C {z : ℂ} (h : z ^ 2 = -1) : z = I ∨ z = -I := by
  have : (z - I) * (z + I) = 0 := by ring_nf; rw [I_sq]; linear_combination h
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

/-- **E-D3:** `{(i, 0), (−i, 0)}` is defined over `ℚ`. -/
lemma ratK_I_pair :
    RatK ℚ (Finsupp.single (some (I, (0 : ℂ))) (1 : ℤ) + Finsupp.single (some (-I, (0 : ℂ))) 1) := by
  intro ξ η σ
  set a : IntermediateField.adjoin ℚ ({ξ, η} : Set ℂ) := ⟨ξ, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  set b : IntermediateField.adjoin ℚ ({ξ, η} : Set ℂ) := ⟨η, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  have hinj : Function.Injective σ := σ.toRingHom.injective
  -- `σ` fixes `0` and `−1`; `σ a` squares to `−1` iff `ξ` does
  have key : ∀ c : ℂ, (σ a = c ∧ σ b = 0) → (c = I ∨ c = -I) → (ξ ^ 2 = -1 ∧ η = 0) := by
    rintro c ⟨hc, hb⟩ hcI
    have hc2 : c ^ 2 = -1 := by rcases hcI with rfl | rfl <;> simp [I_sq]
    refine ⟨?_, ?_⟩
    · have : σ (a ^ 2) = σ (-1) := by rw [map_pow, hc, hc2, map_neg, map_one]
      have := congrArg Subtype.val (hinj this)
      simpa [a] using this
    · have : σ b = σ 0 := by rw [hb, map_zero]
      simpa [b] using congrArg Subtype.val (hinj this)
  have hI : I ≠ -I := by
    intro h; have := congrArg Complex.im h; simp at this; norm_num at this
  by_cases hP : ξ ^ 2 = -1 ∧ η = 0
  · obtain ⟨hξ, hη⟩ := hP
    have hσa : (σ a) ^ 2 = -1 := by
      rw [← map_pow]
      have : a ^ 2 = -1 := Subtype.ext (by simp [a, hξ])
      rw [this, map_neg, map_one]
    have hσb : σ b = 0 := by
      have : b = 0 := Subtype.ext (by simp [b, hη])
      rw [this, map_zero]
    have e1 : σ ⟨ξ, IntermediateField.subset_adjoin ℚ _ (by simp)⟩ = σ a := rfl
    have e2 : σ ⟨η, IntermediateField.subset_adjoin ℚ _ (by simp)⟩ = σ b := rfl
    rw [e1, e2, hσb]
    rcases sq_eq_neg_one_C hξ with h1 | h1 <;> rcases sq_eq_neg_one_C hσa with h2 | h2 <;>
      rw [h2] <;> subst h1 hη <;> simp [hI, hI.symm]
  · have l : ¬ (I = σ a ∧ 0 = σ b) := fun h => hP (key I ⟨h.1.symm, h.2.symm⟩ (Or.inl rfl))
    have r : ¬ (-I = σ a ∧ 0 = σ b) := fun h => hP (key (-I) ⟨h.1.symm, h.2.symm⟩ (Or.inr rfl))
    have l' : ¬ (I = ξ ∧ 0 = η) := fun h => hP ⟨by rw [← h.1, I_sq], h.2.symm⟩
    have r' : ¬ (-I = ξ ∧ 0 = η) := fun h => hP ⟨by rw [← h.1]; simp [I_sq], h.2.symm⟩
    have e1 : σ ⟨ξ, IntermediateField.subset_adjoin ℚ _ (by simp)⟩ = σ a := rfl
    have e2 : σ ⟨η, IntermediateField.subset_adjoin ℚ _ (by simp)⟩ = σ b := rfl
    rw [e1, e2]
    simp only [Finsupp.add_apply, Finsupp.single_apply, Option.some.injEq, Prod.mk.injEq]
    simp [l, r, l', r']

end SanityRat

section SanityFrob

variable {K : Type*} [Field K] (p : ℕ) [ExpChar K p]

/-- **E-D4** on an affine point. -/
lemma frobPt_some (ξ η : K) : frobPt p (some (ξ, η)) = some (ξ ^ p, η ^ p) := by
  simp [frobPt, frobenius_def]

/-- **E-D4** fixes `∞`. -/
lemma frobPt_none : frobPt (K := K) p none = none := rfl

end SanityFrob

end Risch.G5


namespace Risch.G5

open Polynomial

section ControlsE

variable {K k : Type*} [Field K] [Field k] [Algebra k K]

lemma lkq_q0 (n : ℕ) (hn : 0 < n) (F : k[X]) (D : PtK K →₀ ℤ) (b : Fin n → k[X])
    (hb : b ∈ LKq (K := K) k n F 0 D) (P : PtK K) (hP : onCurveK n (F.map (algebraMap k K)) P) :
    ordK n (F.map (algebraMap k K)) (fun i => (b i).map (algebraMap k K)) P = ⊤ := by
  have := hb P hP
  have e : cstK n ((0 : k[X]).map (algebraMap k K)) = 0 := by
    funext i; simp [cstK]
  rw [e, ordK_zero' n hn, WithTop.top_add] at this
  exact top_le_iff.1 this

lemma lkq_offcurve (n : ℕ) (F q₀ : k[X]) (D : PtK K →₀ ℤ) (P₀ : PtK K)
    (hP₀ : ¬ onCurveK n (F.map (algebraMap k K)) P₀) (c : ℤ) :
    LKq (K := K) k n F q₀ (D + Finsupp.single P₀ c) = LKq (K := K) k n F q₀ D := by
  ext b
  refine forall_congr' fun P => forall_congr' fun hP => ?_
  have : P ≠ P₀ := fun h => hP₀ (h ▸ hP)
  simp [this.symm]

end ControlsE

end Risch.G5


/-! # Review of ADR 0038 amendment E: guards (`~/scratch/review-adr38E/a/RevE.lean`, appended for v2).

Copied verbatim apart from this header, the three finding labels (`L-?` in the reviewer's file), and
`rev_linEqK_offcurve`, which became the control of L-1's option (a): it now states that the off-curve
divisor is **not** linearly equivalent to `0`. -/

namespace Risch.G5

open Polynomial

section RevE

open IntermediateField

/-- `minpoly ℚ √2 = X² − 2`. -/
lemma rev_minpoly_sqrt2 : minpoly ℚ (√2 : ℝ) = X ^ 2 - C 2 := by
  symm
  apply minpoly.eq_of_irreducible_of_monic
  · apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
    intro b hb
    apply irrational_sqrt_two
    refine ⟨|b|, ?_⟩
    have h2 : ((|b| : ℚ) : ℝ) ^ 2 = 2 := by
      push_cast; rw [sq_abs]; exact_mod_cast hb
    rw [← h2, Real.sqrt_sq (by positivity)]
  · simp
  · exact monic_X_pow_sub_C _ two_ne_zero

/-- **`RatK` reads embeddings, not automorphisms (review L-3).** Over `ℝ ⊇ ℚ` (no nontrivial
automorphisms, `Real.RingHom.unique`), `{(√2, 0)}` is not defined over `ℚ`: the `ℚ`-embedding
`√2 ↦ −√2` of `ℚ(√2)` moves it. With automorphisms in place of embeddings this is false. -/
lemma rev_not_ratK_sqrt2 : ¬ RatK ℚ (Finsupp.single (some ((√2 : ℝ), (0 : ℝ))) (1 : ℤ)) := by
  intro h
  have hint : IsIntegral ℚ (√2 : ℝ) :=
    ⟨X ^ 2 - C 2, monic_X_pow_sub_C _ two_ne_zero, by simp⟩
  have hroot : (-√2 : ℝ) ∈ (minpoly ℚ (√2 : ℝ)).aroots ℝ := by
    rw [rev_minpoly_sqrt2, mem_aroots]
    exact ⟨X_pow_sub_C_ne_zero two_pos _, by simp⟩
  let ψ : ℚ⟮(√2 : ℝ)⟯ →ₐ[ℚ] ℝ := (algHomAdjoinIntegralEquiv ℚ hint).symm ⟨-√2, hroot⟩
  have hS : adjoin ℚ ({√2, 0} : Set ℝ) = ℚ⟮(√2 : ℝ)⟯ := by
    apply le_antisymm
    · rw [adjoin_le_iff]
      rintro x (rfl | rfl)
      · exact mem_adjoin_simple_self ℚ _
      · exact zero_mem _
    · rw [adjoin_simple_le_iff]; exact subset_adjoin ℚ _ (by simp)
  let σ : adjoin ℚ ({√2, 0} : Set ℝ) →ₐ[ℚ] ℝ := ψ.comp (equivOfEq hS).toAlgHom
  have h1 := h (√2) 0 σ
  have e1 : σ ⟨√2, subset_adjoin ℚ _ (by simp)⟩ = -√2 := by
    have : (equivOfEq hS) ⟨√2, subset_adjoin ℚ _ (by simp)⟩ = AdjoinSimple.gen ℚ (√2 : ℝ) := rfl
    change ψ ((equivOfEq hS) ⟨√2, _⟩) = -√2
    rw [this]
    exact algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hint _
  have e2 : σ ⟨0, subset_adjoin ℚ _ (by simp)⟩ = 0 := by
    have : (⟨0, subset_adjoin ℚ _ (by simp)⟩ : adjoin ℚ ({√2, 0} : Set ℝ)) = 0 := rfl
    rw [this, map_zero]
  rw [e1, e2] at h1
  have hne : (-√2 : ℝ) ≠ √2 := by
    have := Real.sqrt_pos.2 (two_pos : (0 : ℝ) < 2); intro h; linarith
  simp [hne] at h1

open Complex in
/-- `x² + 1` on `y² = x + 1` over `ℂ` at an affine point over `ξ = i`: order `1`. -/
lemma rev_ordK_x2p1_I (η : ℂ) (hη : η ≠ 0) :
    ordK 2 (X + 1 : ℂ[X]) (cstK 2 (X ^ 2 + 1)) (some (I, η)) = 1 := by
  simp only [ordK, ne_eq, hη, not_false_eq_true, ite_true]
  have hsum : (∑ k : Fin 2, shiftK (cstK 2 (X ^ 2 + 1 : ℂ[X]) k) I * brK 2 (X + 1) I η ^ (k : ℕ)) =
      ((taylor I (X ^ 2 + 1 : ℂ[X]) : ℂ[X]) : PowerSeries ℂ) := by
    simp [Fin.sum_univ_two, cstK, shiftK, taylor_apply]
  rw [hsum]
  have : ((taylor I (X ^ 2 + 1 : ℂ[X]) : ℂ[X]) : PowerSeries ℂ).order = 1 := by
    have h := (PowerSeries.order_eq_nat (φ := ((taylor I (X ^ 2 + 1 : ℂ[X]) : ℂ[X]) : PowerSeries ℂ))
      (n := 1)).2 ⟨?_, fun i hi => ?_⟩
    · exact_mod_cast h
    · rw [Polynomial.coeff_coe, taylor_coeff_one]
      simp
    · obtain rfl : i = 0 := by omega
      rw [Polynomial.coeff_coe, taylor_coeff_zero]
      simp
  rw [this]; rfl

open Complex in
/-- **`LKq` reads the points that are not `k`-rational (review L-2).** Over `ℚ ⊆ ℂ` on `y² = x + 1`:
`1/(x² + 1) ∉ L(0)`. Its poles lie over `x = ±i`, which are not `ℚ`-rational; every LKq sanity lemma
of the draft has `k = K`, where every point is rational. -/
lemma rev_lkq_nonrational : cstK 2 1 ∉ LKq (K := ℂ) ℚ 2 (X + 1) (X ^ 2 + 1) 0 := by
  intro h
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq (I + 1) two_pos
  have hη0 : η ≠ 0 := by
    rintro rfl
    have := congrArg Complex.im hη
    simp at this
  have hc := h (some (I, η)) (by simp [onCurveK, hη])
  have e1 : ((X + 1 : ℚ[X]).map (algebraMap ℚ ℂ)) = X + 1 := by simp
  have e2 : cstK 2 ((X ^ 2 + 1 : ℚ[X]).map (algebraMap ℚ ℂ)) = cstK 2 (X ^ 2 + 1) := by simp
  have e3 : (fun i => (cstK 2 (1 : ℚ[X]) i).map (algebraMap ℚ ℂ)) = cstK 2 (1 : ℂ[X]) := by
    funext i; simp [cstK]; split_ifs <;> simp
  rw [e1, e2, e3, rev_ordK_x2p1_I η hη0, ordK_cstK_one 2 (by norm_num)] at hc
  simp at hc
  exact absurd (WithTop.coe_le_coe.1 hc) (by norm_num)

/-- **`PrinK`/`LinEqK` read only divisors on the curve (review L-1, option (a); the control of
`PrinK`'s support conjunct).** On `y² = x + 1`, the off-curve point `(0, 0)` with multiplicity `1`
is not linearly equivalent to `0`. Without the conjunct it was (`cstK 2 1`, `1`): a "principal"
divisor of degree `1`. -/
lemma rev_linEqK_offcurve {K : Type*} [Field K] :
    ¬ LinEqK 2 (X + 1 : K[X]) (Finsupp.single (some ((0 : K), (0 : K))) 1) 0 := by
  rintro ⟨b, q, -, hs, -⟩
  have := hs (some (0, 0)) (by simp)
  simp [onCurveK] at this

end RevE

open Risch.GC in
/-- `hint`'s first conjunct (`μ` monic) follows from `checkSupp` (`checkIrrQ`/`checkIrrZ` check
`leadingCoeff = 1`). -/
lemma rev_hint_monic_of_checkSupp (C : Curve) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis)
    (mci : MaxCert) (s : WSupp) (hs : checkSupp C B mc Bi mci s = true) :
    ∀ fw ∈ s.fins, ∀ w ∈ fw.places, w.μ.coeff w.μ.natDegree = 1 := by
  intro fw hfw w hw
  simp only [checkSupp, Bool.and_eq_true, List.all_eq_true] at hs
  have hf : checkFibre C B fw = true := hs.1.1.1.2 fw hfw
  simp only [checkFibre, Bool.and_eq_true, List.all_eq_true] at hf
  have hp : checkPlace C B fw.π w = true := (hf.1.1.1 w hw).1
  simp only [checkPlace, Bool.and_eq_true] at hp
  have hz : checkIrrQZ w.μ w.μIrr w.μZ = true := hp.1.1.1.1.1.1.1.2
  rw [← CompPoly.CPolynomial.leadingCoeff_eq_coeff_natDegree]
  unfold checkIrrQZ at hz
  rcases Bool.or_eq_true_iff.1 hz with h | h
  · simp only [checkIrrQ, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1
  · rcases hμ : w.μZ with _ | z
    · simp [hμ] at h
    · simp only [hμ, Risch.NumField.checkIrrZ, Bool.and_eq_true, beq_iff_eq] at h
      exact h.1.1

end Risch.G5
