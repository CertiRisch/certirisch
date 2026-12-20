import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Risch.Lint.DroppedHyp

/-!
# The base-case degree bound (Bronstein Lemma 6.3.1, p.193; RdeBoundDegreeBase, p.199)

ADR 0005, P8; signed off 2026-11-02. For `D = d/dt` on `ℚ[t]` (level 0 of a tower) and `a ≠ 0`,
every polynomial solution of `a·q′ + b·q = c` has `deg q ≤ boundBase a b c`. The bound is
computed, with no witnesses. `deg 0 = −∞` is taken for `b`: with `b = 0` the term `deg b` drops
out (pre-sign-off checklist, item 2; `boundBase 1 0 1 = 1`, since `q′ = 1` has the solution
`q = t`).
-/

namespace Risch.Rde

open Polynomial

/-- The no-cancellation part of RdeBoundDegreeBase: `max(0, deg c − max(deg b, deg a − 1))`, with
`deg 0 = −∞` for `b`. -/
noncomputable def boundBaseN (a b c : ℚ[X]) : ℤ :=
  max 0 ((c.natDegree : ℤ) - (if b = 0 then (a.natDegree : ℤ) - 1
    else max (b.natDegree : ℤ) ((a.natDegree : ℤ) - 1)))

/-- RdeBoundDegreeBase (p.199), as signed off. The `let` of the draft is the definition
`boundBaseN`; the cancellation case `deg b = deg a − 1` adds `m = −lc b/lc a` when `m ∈ ℤ`. -/
noncomputable def boundBase (a b c : ℚ[X]) : ℤ :=
  if b ≠ 0 ∧ (b.natDegree : ℤ) = a.natDegree - 1 ∧ (-b.leadingCoeff / a.leadingCoeff).den = 1 then
    max (boundBaseN a b c) (max (-b.leadingCoeff / a.leadingCoeff).num
      ((c.natDegree : ℤ) - b.natDegree))
  else boundBaseN a b c

theorem le_boundBase (a b c : ℚ[X]) : boundBaseN a b c ≤ boundBase a b c := by
  unfold boundBase
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

/-- `deg (a·q′) = deg a + deg q − 1` for `deg q ≥ 1` (characteristic 0). -/
theorem natDegree_mul_derivative {a q : ℚ[X]} (ha : a ≠ 0) (hq : 0 < q.natDegree) :
    (a * derivative q).natDegree = a.natDegree + (q.natDegree - 1) := by
  have hd : derivative q ≠ 0 := derivative_ne_zero.mpr (by omega)
  rw [natDegree_mul ha hd, natDegree_derivative]

/-- **Lemma 6.3.1 (p.193), base case**: every polynomial solution of `a·q′ + b·q = c` has
`deg q ≤ boundBase a b c`. -/
theorem boundBase_sound (a b c q : ℚ[X]) (ha : a ≠ 0) (hq : a * derivative q + b * q = c) :
    q = 0 ∨ (q.natDegree : ℤ) ≤ boundBase a b c := by
  by_cases hq0 : q = 0
  · exact Or.inl hq0
  right
  have hle := le_boundBase a b c
  have hN : boundBaseN a b c = max 0 ((c.natDegree : ℤ) - (if b = 0 then (a.natDegree : ℤ) - 1
      else max (b.natDegree : ℤ) ((a.natDegree : ℤ) - 1))) := rfl
  rw [hN] at hle
  set dq := q.natDegree
  -- degree-0 solutions are always within the bound (the bound is `≥ 0`)
  by_cases hdq : dq = 0
  · have : (0 : ℤ) ≤ boundBase a b c := le_trans (le_max_left _ _) hle
    omega
  have hdq' : 0 < dq := Nat.pos_of_ne_zero hdq
  have hA := natDegree_mul_derivative ha hdq'
  set A := a * derivative q
  have hlcA : A.coeff (a.natDegree + (dq - 1)) = a.leadingCoeff * (dq * q.leadingCoeff) := by
    rw [← hA, coeff_natDegree, leadingCoeff_mul, leadingCoeff_derivative]
    ring
  by_cases hb : b = 0
  · -- `a·q′ = c`: `deg q = deg c − deg a + 1`
    subst hb
    rw [zero_mul, add_zero] at hq
    have : c.natDegree = a.natDegree + (dq - 1) := by rw [← hq, hA]
    have h := le_trans (le_max_right _ _) hle
    simp only [↓reduceIte] at h
    omega
  have hB : (b * q).natDegree = b.natDegree + dq := natDegree_mul hb hq0
  rcases lt_trichotomy (b.natDegree : ℤ) ((a.natDegree : ℤ) - 1) with hlt | heq | hgt
  · -- `deg b < deg a − 1`: `deg c = deg a + deg q − 1`
    have hc : c.natDegree = a.natDegree + (dq - 1) := by
      rw [← hq, natDegree_add_eq_left_of_natDegree_lt (by rw [hA, hB]; omega), hA]
    have h := le_trans (le_max_right _ _) hle
    simp only [hb, ↓reduceIte] at h
    omega
  · -- `deg b = deg a − 1`: cancellation, or `deg q = −lc b / lc a`
    have hdeg : (b * q).natDegree = A.natDegree := by rw [hB, hA]; omega
    by_cases hcanc : a.leadingCoeff * (dq * q.leadingCoeff) + b.leadingCoeff * q.leadingCoeff = 0
    · -- `deg q = −lc b / lc a`, an integer
      have hlq : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq0
      have hla : a.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr ha
      have hm : -b.leadingCoeff / a.leadingCoeff = (dq : ℚ) := by
        field_simp
        have := mul_right_cancel₀ hlq (by linear_combination hcanc :
          (a.leadingCoeff * dq + b.leadingCoeff) * q.leadingCoeff = 0 * q.leadingCoeff)
        linear_combination -this
      have h : (dq : ℤ) ≤ boundBase a b c := by
        unfold boundBase
        have hc : b ≠ 0 ∧ (b.natDegree : ℤ) = a.natDegree - 1 ∧
            (-b.leadingCoeff / a.leadingCoeff).den = 1 := ⟨hb, heq, by rw [hm]; rfl⟩
        simp only [hc, ne_eq, not_false_eq_true, hm, Rat.num_natCast]
        exact le_trans (le_max_left _ _) (le_max_right _ _)
      exact h
    · -- no cancellation: `deg c = deg b + deg q`
      have hc : c.natDegree = b.natDegree + dq := by
        rw [← hq]
        apply le_antisymm
        · exact (natDegree_add_le _ _).trans (by rw [hA, hB]; omega)
        · apply le_natDegree_of_ne_zero
          rw [coeff_add, show b.natDegree + dq = a.natDegree + (dq - 1) by omega, hlcA,
            show a.natDegree + (dq - 1) = b.natDegree + dq by omega, ← hB, coeff_natDegree,
            leadingCoeff_mul]
          exact hcanc
      have h := le_trans (le_max_right _ _) hle
      simp only [hb, ↓reduceIte] at h
      omega
  · -- `deg b > deg a − 1`: `deg c = deg b + deg q`
    have hc : c.natDegree = b.natDegree + dq := by
      rw [← hq, natDegree_add_eq_right_of_natDegree_lt (by rw [hA, hB]; omega), hB]
    have h := le_trans (le_max_right _ _) hle
    simp only [hb, ↓reduceIte] at h
    omega

end Risch.Rde
