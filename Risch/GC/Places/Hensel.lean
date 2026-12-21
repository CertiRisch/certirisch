import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.PowerSeries.Inverse
import Risch.Lint.DroppedHyp

/-!
# Hensel's lemma without monicity (ADR 0025, S6)

ADR 0025 v2 (review M-3): S6 needs Hensel's lemma for a polynomial over `K⟦t⟧` that is not monic.
Mathlib's `HenselianRing` asks for a monic polynomial, but its instance
`IsAdicComplete.henselianRing` (`Mathlib/RingTheory/Henselian.lean`) proves the root's existence by
Newton's iteration without using monicity. `exists_isRoot_of_isAdicComplete` is that proof, copied
with the monicity hypothesis removed (Mathlib's argument, not ours); `PowerSeries.exists_root_hensel`
specializes it to `K⟦t⟧` at `(t)`.
-/

open Polynomial IsLocalRing Function List
open scoped Ring

namespace Risch.GC

/-- Hensel's lemma in an `I`-adically complete ring, for any polynomial: a root mod `I` at which the
derivative is a unit lifts to a root. (Mathlib's proof of `IsAdicComplete.henselianRing`, without
its unused monicity hypothesis.) -/
theorem exists_isRoot_of_isAdicComplete {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R]
    (f : R[X]) (a₀ : R) (h₁ : f.eval a₀ ∈ I) (h₂ : IsUnit (Ideal.Quotient.mk I (f.derivative.eval a₀))) :
    ∃ a : R, f.IsRoot a ∧ a - a₀ ∈ I := by
  classical
    let f' := derivative f
    -- we define a sequence `c n` by starting at `a₀` and then continually
    -- applying the function sending `b` to `b - f(b)/f'(b)` (Newton's method).
    -- Note that `f'.eval b` is a unit, because `b` has the same residue as `a₀` modulo `I`.
    let c : ℕ → R := fun n => Nat.recOn n a₀ fun _ b => b - f.eval b * (f'.eval b)⁻¹ʳ
    have hc : ∀ n, c (n + 1) = c n - f.eval (c n) * (f'.eval (c n))⁻¹ʳ := by
      intro n
      simp only [c]
    -- we now spend some time determining properties of the sequence `c : ℕ → R`
    -- `hc_mod`: for every `n`, we have `c n ≡ a₀ [SMOD I]`
    -- `hf'c`  : for every `n`, `f'.eval (c n)` is a unit
    -- `hfcI`  : for every `n`, `f.eval (c n)` is contained in `I ^ (n+1)`
    have hc_mod : ∀ n, c n ≡ a₀ [SMOD I] := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => ?_
      rw [hc, sub_eq_add_neg, ← add_zero a₀]
      refine ih.add ?_
      rw [SModEq.zero, Ideal.neg_mem_iff]
      refine I.mul_mem_right _ ?_
      rw [← SModEq.zero] at h₁ ⊢
      exact (ih.eval f).trans h₁
    have hf'c : ∀ n, IsUnit (f'.eval (c n)) := by
      intro n
      have := isLocalHom_of_le_jacobson_bot I (IsAdicComplete.le_jacobson_bot I)
      apply IsUnit.of_map (Ideal.Quotient.mk I)
      convert h₂ using 1
      exact SModEq.def.mp ((hc_mod n).eval _)
    have hfcI : ∀ n, f.eval (c n) ∈ I ^ (n + 1) := by
      intro n
      induction n with
      | zero => simpa only [Nat.rec_zero, zero_add, pow_one] using! h₁
      | succ n ih => ?_
      rw [← taylor_eval_sub (c n), hc, sub_eq_add_neg, sub_eq_add_neg,
        add_neg_cancel_comm]
      rw [eval_eq_sum, sum_over_range' _ _ _ (lt_add_of_pos_right _ zero_lt_two), ←
        Finset.sum_range_add_sum_Ico _ (Nat.le_add_left _ _)]
      swap
      · intro i
        rw [zero_mul]
      refine Ideal.add_mem _ ?_ ?_
      · rw [← one_add_one_eq_two, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
          taylor_coeff_zero, taylor_coeff_one, pow_zero, pow_one, mul_one, mul_neg,
          mul_left_comm, Ring.mul_inverse_cancel _ (hf'c n), mul_one, add_neg_cancel]
        exact Ideal.zero_mem _
      · refine Submodule.sum_mem _ ?_
        simp only [Finset.mem_Ico]
        rintro i ⟨h2i, _⟩
        have aux : n + 2 ≤ i * (n + 1) := by trans 2 * (n + 1) <;> nlinarith only [h2i]
        refine Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right aux ?_)
        rw [pow_mul']
        exact Ideal.pow_mem_pow ((Ideal.neg_mem_iff _).2 <| Ideal.mul_mem_right _ _ ih) _
    -- we are now in the position to show that `c : ℕ → R` is a Cauchy sequence
    have aux : ∀ m n, m ≤ n → c m ≡ c n [SMOD (I ^ m • ⊤ : Ideal R)] := by
      intro m n hmn
      rw [← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      clear hmn
      induction k with
      | zero => rw [add_zero]
      | succ k ih => ?_
      rw [← add_assoc, hc, ← add_zero (c m), sub_eq_add_neg]
      refine ih.add ?_
      symm
      rw [SModEq.zero, Ideal.neg_mem_iff]
      refine Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right ?_ (hfcI _))
      rw [add_assoc]
      exact le_self_add
    -- hence the sequence converges to some limit point `a`, which is the `a` we are looking for
    obtain ⟨a, ha⟩ := IsPrecomplete.prec' c (aux _ _)
    refine ⟨a, ?_, ?_⟩
    · show f.IsRoot a
      suffices ∀ n, f.eval a ≡ 0 [SMOD (I ^ n • ⊤ : Ideal R)] by exact IsHausdorff.haus' _ this
      intro n
      specialize ha n
      rw [← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one] at ha ⊢
      refine (ha.symm.eval f).trans ?_
      rw [SModEq.zero]
      exact Ideal.pow_le_pow_right le_self_add (hfcI _)
    · show a - a₀ ∈ I
      specialize ha (0 + 1)
      rw [hc, pow_one, ← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one, sub_eq_add_neg] at ha
      rw [← SModEq.sub_mem, ← add_zero a₀]
      refine ha.symm.trans (SModEq.rfl.add ?_)
      rw [SModEq.zero, Ideal.neg_mem_iff]
      exact Ideal.mul_mem_right _ _ h₁

/-- Hensel's lemma in `K⟦t⟧`, for any polynomial `F ∈ K⟦t⟧[Z]`: a root `z₀ ∈ K` of `F mod t` that
is simple (the derivative is nonzero there) lifts to a root `Z(t)` with `Z(0) = z₀`. -/
theorem PowerSeries.exists_root_hensel {K : Type*} [Field K] (F : (PowerSeries K)[X]) (z₀ : K)
    (h₁ : (F.map PowerSeries.constantCoeff).eval z₀ = 0)
    (h₂ : (F.map PowerSeries.constantCoeff).derivative.eval z₀ ≠ 0) :
    ∃ Z : PowerSeries K, F.IsRoot Z ∧ PowerSeries.constantCoeff Z = z₀ := by
  have hev : ∀ G : (PowerSeries K)[X],
      PowerSeries.constantCoeff (G.eval (PowerSeries.C z₀)) = (G.map PowerSeries.constantCoeff).eval z₀ := by
    intro G
    rw [Polynomial.eval_map, Polynomial.eval, Polynomial.hom_eval₂, PowerSeries.constantCoeff_C]
    congr 1
  have hI : ∀ s : PowerSeries K, s ∈ Ideal.span {(PowerSeries.X : PowerSeries K)} ↔
      PowerSeries.constantCoeff s = 0 := fun s => by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  obtain ⟨Z, hZ, hZ0⟩ := exists_isRoot_of_isAdicComplete (Ideal.span {PowerSeries.X}) F
    (PowerSeries.C z₀) ((hI _).2 (by rw [hev, h₁])) (by
      apply IsUnit.map
      rw [PowerSeries.isUnit_iff_constantCoeff, hev, ← Polynomial.derivative_map]
      exact isUnit_iff_ne_zero.2 h₂)
  refine ⟨Z, hZ, ?_⟩
  have := (hI _).1 hZ0
  rwa [map_sub, PowerSeries.constantCoeff_C, sub_eq_zero] at this

end Risch.GC
