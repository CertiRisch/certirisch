import Risch.TB.GoodPoint1
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# ADR 0051 S2b-P1, part P6: several variables, the fiber argument (the lead, 2026-12-07)

For a nonconstant irreducible `P ∈ ℤ[c₀, …, c_k]` and finitely many irreducibles not associated to
it: pick a variable `v` that `P` involves and view `P` as a polynomial in `c_v` over the other
variables (`finSuccEquiv` after swapping `v` to the front). By Gauss's lemma it is irreducible over
their fraction field, hence coprime to its derivative and to each other one; clearing denominators
gives Bézout identities `a·P + b·Q = D(w)`. Integer values `w` of the other variables with every
`D(w)` and the leading coefficient nonzero exist (`MvPolynomial.funext`), and P5 on `P(w, ·)` gives
a prime `q` past every `|D(w)|` dividing `P(s)` exactly once and no other `P'(s)`.
-/

namespace Risch.TB.FQOps

open Polynomial

/-- **Cleared Bézout.** Polynomials coprime over the fraction field have a Bézout identity over
the ring with a nonzero constant. -/
theorem clear_coprime {A K : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] (f g : A[X])
    (h : IsCoprime (f.map (algebraMap A K)) (g.map (algebraMap A K))) :
    ∃ a b : A[X], ∃ D : A, D ≠ 0 ∧ a * f + b * g = C D := by
  obtain ⟨u, v, huv⟩ := h
  obtain ⟨b₁, hb₁, hU⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) u
  obtain ⟨b₂, hb₂, hV⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) v
  refine ⟨C b₂ * IsLocalization.integerNormalization (nonZeroDivisors A) u,
    C b₁ * IsLocalization.integerNormalization (nonZeroDivisors A) v, b₁ * b₂,
    mul_ne_zero (nonZeroDivisors.ne_zero hb₁) (nonZeroDivisors.ne_zero hb₂), ?_⟩
  apply Polynomial.map_injective (algebraMap A K) (IsFractionRing.injective A K)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hU, hV]
  rw [Algebra.smul_def, Algebra.smul_def]
  have e : ∀ c : A, algebraMap A K[X] c = C (algebraMap A K c) := fun c => rfl
  rw [e, e, map_mul, C_mul]
  linear_combination (C (algebraMap A K b₁) * C (algebraMap A K b₂)) * huv


section Fiber

variable {k : ℕ}

/-- `P` as a polynomial in `c_v` over the other variables (`v` swapped to the front). -/
noncomputable def fib (v : Fin (k + 1)) (P : MvPolynomial (Fin (k + 1)) ℤ) :
    Polynomial (MvPolynomial (Fin k) ℤ) :=
  MvPolynomial.finSuccEquiv ℤ k (MvPolynomial.rename (Equiv.swap 0 v) P)

theorem eval_fib (v : Fin (k + 1)) (P : MvPolynomial (Fin (k + 1)) ℤ) (m : ℤ) (w : Fin k → ℤ) :
    MvPolynomial.eval ((Fin.cons m w : Fin (k + 1) → ℤ) ∘ Equiv.swap 0 v) P =
      ((fib v P).map (MvPolynomial.eval w)).eval m := by
  rw [fib, ← MvPolynomial.eval_eq_eval_mv_eval', MvPolynomial.eval_rename]

/-- The fiber map is a multiplicative equivalence. -/
noncomputable def fibEquiv (v : Fin (k + 1)) :
    MvPolynomial (Fin (k + 1)) ℤ ≃* Polynomial (MvPolynomial (Fin k) ℤ) :=
  ((MvPolynomial.renameEquiv ℤ (Equiv.swap 0 v)).trans (MvPolynomial.finSuccEquiv ℤ k)).toMulEquiv

theorem fibEquiv_apply (v : Fin (k + 1)) (P : MvPolynomial (Fin (k + 1)) ℤ) :
    fibEquiv v P = fib v P := rfl

theorem natDegree_fib (v : Fin (k + 1)) (P : MvPolynomial (Fin (k + 1)) ℤ) :
    (fib v P).natDegree = MvPolynomial.degreeOf v P := by
  rw [fib, MvPolynomial.natDegree_finSuccEquiv]
  have := MvPolynomial.degreeOf_rename_of_injective (p := P) (Equiv.swap 0 v).injective v
  rwa [Equiv.swap_apply_right] at this

/-- **(P6) The fiber argument.** -/
theorem exists_fiber_prime (P : MvPolynomial (Fin (k + 1)) ℤ) (hP : Irreducible P) (v : Fin (k + 1))
    (hv : 0 < MvPolynomial.degreeOf v P) (O : Finset (MvPolynomial (Fin (k + 1)) ℤ))
    (hO : ∀ P' ∈ O, Irreducible P' ∧ ¬ Associated P P') (B : ℕ) :
    ∃ q : ℕ, B < q ∧ q.Prime ∧ ∃ s : Fin (k + 1) → ℤ,
      padicValInt q (MvPolynomial.eval s P) = 1 ∧ ∀ P' ∈ O, ¬ (q : ℤ) ∣ MvPolynomial.eval s P' := by
  classical
  set A := MvPolynomial (Fin k) ℤ
  set φ := algebraMap A (FractionRing A)
  have hTirr : Irreducible (fib v P) := by
    rw [← fibEquiv_apply]; exact (MulEquiv.irreducible_iff (fibEquiv v)).2 hP
  have hdeg : 0 < (fib v P).natDegree := by rw [natDegree_fib]; exact hv
  have hprim := hTirr.isPrimitive hdeg.ne'
  have hKirr : Irreducible ((fib v P).map φ) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map).1 hTirr
  -- coprime to the derivative
  obtain ⟨a₀, b₀, D₀, hD₀, hab₀⟩ := clear_coprime (K := FractionRing A) (fib v P)
    (derivative (fib v P)) (by rw [← derivative_map]; exact hKirr.separable)
  -- coprime to each other one
  have hcop : ∀ P' ∈ O, IsCoprime ((fib v P).map φ) ((fib v P').map φ) := by
    intro P' hP'
    rw [hKirr.coprime_iff_not_dvd]
    intro hd
    have h1 : fib v P ∣ fib v P' := hprim.dvd_of_fraction_map_dvd_fraction_map hd
    have h2 : P ∣ P' := by
      rw [← fibEquiv_apply, ← fibEquiv_apply] at h1
      simpa using (map_dvd (fibEquiv v).symm h1)
    exact (hO P' hP').2 (hP.associated_of_dvd (hO P' hP').1 h2)
  choose! a b D hD hab using fun P' hP' => clear_coprime (K := FractionRing A) (fib v P) (fib v P')
    (hcop P' hP')
  -- integer values of the other variables
  set G : A := (fib v P).leadingCoeff * D₀ * ∏ P' ∈ O, D P'
  have hlc : (fib v P).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hTirr.ne_zero
  have hG : G ≠ 0 :=
    mul_ne_zero (mul_ne_zero hlc hD₀) (Finset.prod_ne_zero_iff.2 fun P' hP' => hD P' hP')
  obtain ⟨w, hw⟩ : ∃ w : Fin k → ℤ, MvPolynomial.eval w G ≠ 0 := by
    by_contra h
    push_neg at h
    exact hG (MvPolynomial.funext fun x => by simpa using h x)
  simp only [G, map_mul, map_prod] at hw
  have hw1 : MvPolynomial.eval w (fib v P).leadingCoeff ≠ 0 := fun h => hw (by rw [h]; ring)
  have hw2 : MvPolynomial.eval w D₀ ≠ 0 := fun h => hw (by rw [h]; ring)
  have hw3 : ∀ P' ∈ O, MvPolynomial.eval w (D P') ≠ 0 := fun P' hP' h =>
    hw (by rw [Finset.prod_eq_zero hP' h]; ring)
  -- one variable
  set Q := (fib v P).map (MvPolynomial.eval w)
  have hQdeg : 0 < Q.natDegree := by
    rw [natDegree_map_of_leadingCoeff_ne_zero _ hw1]; exact hdeg
  have habQ : a₀.map (MvPolynomial.eval w) * Q + b₀.map (MvPolynomial.eval w) * derivative Q =
      C (MvPolynomial.eval w D₀) := by
    have := congrArg (Polynomial.map (MvPolynomial.eval w)) hab₀
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← derivative_map] at this
    exact this
  set B' := B + ∑ P' ∈ O, (MvPolynomial.eval w (D P')).natAbs
  obtain ⟨q, hqB, -, hq, m, hm⟩ := exists_prime_val_one Q hQdeg _ _ _ hw2 habQ B'
  have : Fact q.Prime := ⟨hq⟩
  refine ⟨q, lt_of_le_of_lt (Nat.le_add_right _ _) hqB, hq, (Fin.cons m w : Fin (k + 1) → ℤ) ∘ Equiv.swap 0 v, ?_, ?_⟩
  · rw [eval_fib]; exact hm
  · intro P' hP' hdv
    rw [eval_fib] at hdv
    have hqQ : (q : ℤ) ∣ Q.eval m := by
      have h1 := (padicValInt_dvd_iff 1 (Q.eval m)).2 (.inr hm.symm.le)
      simpa using h1
    have h := congrArg (fun p => (p.map (MvPolynomial.eval w)).eval m) (hab P' hP')
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, eval_add, eval_mul,
      eval_C] at h
    have hqD : (q : ℤ) ∣ MvPolynomial.eval w (D P') :=
      h ▸ dvd_add (dvd_mul_of_dvd_right hqQ _) (dvd_mul_of_dvd_right hdv _)
    have hle := Int.natAbs_le_of_dvd_ne_zero hqD (hw3 P' hP')
    simp only [Int.natAbs_natCast] at hle
    have : (MvPolynomial.eval w (D P')).natAbs ≤ B' :=
      le_add_left (Finset.single_le_sum (f := fun P' => (MvPolynomial.eval w (D P')).natAbs)
        (fun _ _ => Nat.zero_le _) hP')
    omega

end Fiber

end Risch.TB.FQOps
