import Mathlib.FieldTheory.Differential.Liouville
import Mathlib.FieldTheory.Minpoly.Field
import Risch.Lint.DroppedHyp

/-!
# ADR 0063 step 3: an algebraic element with derivative in `F` lies in `F`

`F` a differential intermediate field of `L/C` (closed under `′`), the constants of `L` in `C`.
If `v` is algebraic over `F` and `v′ ∈ F`, then `v ∈ F`: differentiating the minimal polynomial
`P = Xⁿ + pₙ₋₁Xⁿ⁻¹ + …` gives a polynomial of degree `< n` vanishing at `v`, which is zero; its
`Xⁿ⁻¹` coefficient gives `(v + pₙ₋₁/n)′ = 0`. (The trace argument; Bronstein, *Symbolic
Integration I*, the proof of Thm 5.1.2, unverified page reference.)
-/

namespace Risch.TB.NL

open Polynomial
open scoped Differential

variable {C L : Type*} [Field C] [Field L] [Differential L] [Algebra C L] [CharZero L]

/-- The derivative restricted to a differential intermediate field. -/
def dFld (F : IntermediateField C L) (hF : ∀ a ∈ F, a′ ∈ F) (a : F) : F := ⟨(a : L)′, hF a a.2⟩

theorem sum_deriv_eq {F : IntermediateField C L} (hF : ∀ a ∈ F, a′ ∈ F) (v : L) (P : F[X])
    (n : ℕ) (hn : P.natDegree = n) :
    (aeval v P)′ = ∑ i ∈ Finset.range (n + 1),
      (((P.coeff i : L))′ * v ^ i + (P.coeff i : L) * ((i : L) * v ^ (i - 1) * v′)) := by
  rw [aeval_eq_sum_range, hn, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, Derivation.leibniz, Derivation.leibniz_pow]
  simp only [IntermediateField.algebraMap_apply, smul_eq_mul, nsmul_eq_mul]
  ring

/-- **The trace lemma.** -/
theorem mem_of_isAlgebraic_deriv_mem (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range)
    (F : IntermediateField C L) (hF : ∀ a ∈ F, a′ ∈ F) {v : L} (hv : v′ ∈ F)
    (halg : IsAlgebraic F v) : v ∈ F := by
  have hint : IsIntegral F v := halg.isIntegral
  set P := minpoly F v with hPdef
  have hmon : P.Monic := minpoly.monic hint
  have hn0 : 0 < P.natDegree := minpoly.natDegree_pos hint
  obtain ⟨m, hn'⟩ : ∃ m, P.natDegree = m + 1 := ⟨P.natDegree - 1, by omega⟩
  have hn : m + 1 = P.natDegree := hn'.symm
  set b : F := ⟨v′, hv⟩
  set Q : F[X] := ∑ i ∈ Finset.range (m + 1),
    Polynomial.C (dFld F hF (P.coeff i) + ((i + 1 : ℕ) : F) * P.coeff (i + 1) * b) * X ^ i with hQ
  have hlead : P.coeff (m + 1) = 1 := by
    have := hmon.coeff_natDegree; rwa [← hn] at this
  -- `Q(v) = (P(v))′ = 0`
  have hQv : aeval v Q = 0 := by
    have h0 : (aeval v P)′ = 0 := by rw [minpoly.aeval]; exact map_zero _
    rw [sum_deriv_eq hF v P (m + 1) hn.symm, Finset.sum_add_distrib] at h0
    have e1 : ∑ i ∈ Finset.range (m + 1 + 1), ((P.coeff i : L))′ * v ^ i =
        ∑ i ∈ Finset.range (m + 1), ((P.coeff i : L))′ * v ^ i := by
      rw [Finset.sum_range_succ, hlead]; simp
    have e2 : ∑ i ∈ Finset.range (m + 1 + 1), (P.coeff i : L) * ((i : L) * v ^ (i - 1) * v′) =
        ∑ i ∈ Finset.range (m + 1), (P.coeff (i + 1) : L) * (((i + 1 : ℕ) : L) * v ^ i * v′) := by
      rw [Finset.sum_range_succ']; simp
    rw [e1, e2, ← Finset.sum_add_distrib] at h0
    rw [hQ, map_sum, ← h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_mul, aeval_C, aeval_X_pow, IntermediateField.algebraMap_apply, dFld, b,
      IntermediateField.coe_add, IntermediateField.coe_mul, map_natCast]
    push_cast
    ring
  -- `deg Q < deg P`, so `Q = 0`
  have hQ0 : Q = 0 := by
    by_contra hne
    have h1 := minpoly.degree_le_of_ne_zero F v hne hQv
    have h2 : Q.degree < (m + 1 : ℕ) := by
      rw [hQ]
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro i hi
      exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _)
        (by exact_mod_cast Finset.mem_range.mp hi)
    have h3 : P.degree = (m + 1 : ℕ) := by rw [Polynomial.degree_eq_natDegree hmon.ne_zero, ← hn]
    rw [← hPdef, h3] at h1
    exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)
  -- the `Xᵐ` coefficient: `pₘ′ + (m + 1)·b = 0`
  have hcoef : ((P.coeff m : L))′ + ((m + 1 : ℕ) : L) * v′ = 0 := by
    have h1 : (Q.coeff m : L) = 0 := by rw [hQ0]; simp
    rw [hQ, Polynomial.finset_sum_coeff, Finset.sum_eq_single m] at h1
    · simp only [Polynomial.coeff_C_mul_X_pow, if_true, dFld, b, hlead, mul_one] at h1
      simpa using h1
    · intro j _ hj; rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hj)]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h
  -- `w = (m + 1)·v + pₘ` is a constant
  have hw : ((m + 1 : ℕ) • v + (P.coeff m : L))′ = 0 := by
    rw [map_add, map_nsmul, nsmul_eq_mul, add_comm]; exact hcoef
  obtain ⟨c, hc⟩ := hC _ hw
  have hcF : algebraMap C L c ∈ F := F.algebraMap_mem c
  rw [hc] at hcF
  have h1 : (m + 1 : ℕ) • v ∈ F := by
    have := F.sub_mem hcF (P.coeff m).2
    simpa using this
  have hm1 : ((m + 1 : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  rw [nsmul_eq_mul] at h1
  have := F.div_mem h1 (F.natCast_mem (m + 1))
  rwa [mul_div_cancel_left₀ _ hm1] at this

end Risch.TB.NL
