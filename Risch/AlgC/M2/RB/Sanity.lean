import Risch.AlgC.M2.RB.RatPart
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.NumberTheory.Real.Irrational

/-!
# ADR 0058 part B, stage B1: A-D5′ is not vacuous (L-5)

Signed off with part B v3 (Appendix A, B.2's L-5 texts), here with their proofs:
* `exists_algReal`: realizations exist on G5's curves (milestone 1's `exists_algReal`, with
  `Ck = AlgebraicClosure ℚ`), so `CompleteOn2.sound` is not vacuous;
* `holds2_sqrt2`: a hand-built answer for `1/(x² − 2)` on `y² = x³ + 1`, one block over `ℚ(√2)`,
  holds in every realization (so A-D5′ is satisfiable by a block with irrational roots).
-/

set_option linter.unusedSectionVars false

universe u

namespace Risch.AlgC.M2

open CompPoly Polynomial Risch.GC Risch.GCInt Risch.AlgC Risch.NumField
open scoped Differential

local notation "tp" => CPolynomial.toPoly

/-- **L-5 (new; realizations exist, checklist 10).** A-D5′ quantifies over realizations; on G5's
curves they exist (A-D4's existence argument, `AlgebraicClosure` of `ℚ` and the function field of
the curve over it), so `CompleteOn2.sound` is not vacuous. -/
theorem exists_algReal (inp : AlgInput) (hS : Risch.AlgC.M1.superM1 inp.C = true) :
    ∃ (Ck L : Type) (_ : Field Ck) (_ : IsAlgClosed Ck) (_ : CharZero Ck) (_ : Field L)
      (_ : Differential L) (_ : Algebra Ck L) (_ : CharZero L), Nonempty (AlgReal inp Ck L) := by
  obtain ⟨L, i1, i2, i3, i4, hR⟩ := Risch.AlgC.M1.exists_algReal hS
  exact ⟨AlgebraicClosure ℚ, L, inferInstance, inferInstance, inferInstance, i1, i2, i3, i4, hR⟩

/-- The input `1/(x² − 2)` on `y² = x³ + 1`: residues `±√2/4·…` of the rational part (H-1's example). -/
def inpSqrt2 : AlgInput := ⟨⟨2, [-(pX ^ 3 + 1), 0]⟩, [1], pX ^ 2 - pC 2⟩

/-- Its hand-built answer: `Σ_{ρ² = 2} (ρ/4)·log(x − ρ)`, one block over `ℚ(√2)`. -/
def ansSqrt2 : AlgAntider2 :=
  ⟨⟨[], [1]⟩, [(pX ^ 2 - pC 2, [(pC (1 / 4) * pX, ⟨[[-pX, 1]], [1]⟩)])]⟩

lemma toPoly_sqrt2 : tp (pX ^ 2 - pC 2) = X ^ 2 - Polynomial.C (2 : ℚ) := by
  rw [CPolynomial.toPoly_sub, CPolynomial.toPoly_pow, toPoly_pX, pC, CPolynomial.C_toPoly]

lemma irreducible_sqrt2 : Irreducible (X ^ 2 - Polynomial.C (2 : ℚ)) := by
  refine X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb => irrational_sqrt_two ?_
  refine ⟨|b|, ?_⟩
  have h : ((b : ℝ)) ^ 2 = 2 := by exact_mod_cast hb
  rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, h]

open Classical in
/-- The roots of `z² − 2` in `Ck` are `s, −s` for any `s` with `s² = 2`, and they are distinct. -/
lemma rootsZ_sqrt2 {Ck : Type u} [Field Ck] [CharZero Ck] {s : Ck} (hs : s ^ 2 = 2) :
    rootsZ Ck (pX ^ 2 - pC 2) = {s, -s} ∧ s ≠ -s := by
  classical
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hne : s ≠ -s := fun h => hs0 (by linear_combination h / 2)
  refine ⟨?_, hne⟩
  have hfac : (tp (pX ^ 2 - pC 2)).map (algebraMap ℚ Ck) = (X - Polynomial.C s) * (X - Polynomial.C (-s)) := by
    rw [toPoly_sqrt2, Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_C, map_ofNat,
      ← hs, Polynomial.C_neg, Polynomial.C_pow]
    ring
  rw [rootsZ, hfac, roots_mul (by rw [← hfac]; exact Polynomial.map_ne_zero (by
      rw [toPoly_sqrt2]; exact (irreducible_sqrt2).ne_zero)), roots_X_sub_C, roots_X_sub_C]
  ext a
  simp [Finset.mem_insert, Finset.mem_singleton]

section Holds

variable {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

lemma algReal_x_ne_const {inp : AlgInput} (R : AlgReal inp Ck L) (c : Ck) : R.x - algebraMap Ck L c ≠ 0 := by
  intro h
  have h1 := congrArg (fun z : L => z′) h
  simp only [Derivation.map_sub, R.x_deriv, R.const, sub_zero, Derivation.map_zero] at h1
  exact one_ne_zero h1

/-- **L-5 (new; non-vacuity of A-D5′).** The hand-built answer holds in every realization. -/
theorem holds2_sqrt2 (R : AlgReal inpSqrt2 Ck L) :
    (AlgResult2.integral ansSqrt2 : AlgResult2 inpSqrt2).Holds R := by
  classical
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (2 : Ck) two_pos
  obtain ⟨hroots, hne⟩ := rootsZ_sqrt2 hs
  have hcomp : (algebraMap Ck L).comp (algebraMap ℚ Ck) = algebraMap ℚ L := RingHom.ext_rat _ _
  have hkx1 : ∀ ρ : Ck, R.kx ρ [1] = 1 := fun ρ => by
    simp [AlgReal.kx, cval, CPolynomial.toPoly_one]
  have hu : ∀ ρ : Ck, R.eval ρ ⟨[[-pX, 1]], [1]⟩ = R.x - algebraMap Ck L ρ := fun ρ => by
    simp only [AlgReal.eval, div_one, pow_zero, mul_one, List.getD_cons_zero, AlgReal.kx, List.length_cons, List.length_nil, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, cval, CPolynomial.toPoly_neg, toPoly_pX, eval₂_neg, eval₂_X,
      CPolynomial.toPoly_one, eval₂_one, map_neg, map_one, pow_one]
    simp [List.getD]
    ring
  have hv : R.eval 0 ansSqrt2.v = 0 := by simp [AlgReal.eval, ansSqrt2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b hb
    simp only [ansSqrt2, List.mem_singleton] at hb
    subst hb
    rw [toPoly_sqrt2]
    exact ⟨monic_X_pow_sub_C _ two_ne_zero, irreducible_sqrt2⟩
  · show R.kx 0 [1] ≠ 0; rw [hkx1]; exact one_ne_zero
  · intro b hb ρ _ cu hcu
    simp only [ansSqrt2, List.mem_singleton] at hb
    subst hb
    simp only [List.mem_singleton] at hcu
    subst hcu
    exact ⟨by show R.kx ρ [1] ≠ 0; rw [hkx1]; exact one_ne_zero, by rw [hu]; exact algReal_x_ne_const R ρ⟩
  · -- `1/(x² − 2) = (√2/4)/(x − √2) − (√2/4)/(x + √2)`
    have hg : R.gVal = 1 / (R.x ^ 2 - 2) := by
      simp [AlgReal.gVal, inpSqrt2, AlgReal.vx, CPolynomial.toPoly_one]
      simp [toPoly_pX, pC, CPolynomial.C_toPoly]
    have hblk : blockVal R (pX ^ 2 - pC 2, [(pC (1 / 4) * pX, (⟨[[-pX, 1]], [1]⟩ : AElt))]) =
        algebraMap Ck L s / 4 / (R.x - algebraMap Ck L s) -
          algebraMap Ck L s / 4 / (R.x + algebraMap Ck L s) := by
      rw [blockVal, hroots, Finset.sum_pair hne]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hu,
        Derivation.map_sub, R.x_deriv, R.const, sub_zero, cval, CPolynomial.toPoly_mul, pC,
        CPolynomial.C_toPoly, toPoly_pX, eval₂_mul, eval₂_C, eval₂_X, map_mul, map_neg]
      rw [← RingHom.comp_apply, hcomp]
      simp only [map_div₀, map_one, map_ofNat, sub_neg_eq_add]
      ring
    have hs' : algebraMap Ck L s ^ 2 = 2 := by rw [← map_pow, hs, map_ofNat]
    have h1 := algReal_x_ne_const R s
    have h2 := algReal_x_ne_const R (-s)
    rw [map_neg, sub_neg_eq_add] at h2
    have h3 : R.x ^ 2 - 2 ≠ 0 := by
      rw [← hs', show R.x ^ 2 - algebraMap Ck L s ^ 2 =
        (R.x - algebraMap Ck L s) * (R.x + algebraMap Ck L s) by ring]
      exact mul_ne_zero h1 h2
    show R.gVal = (R.eval 0 ansSqrt2.v)′ + ([(pX ^ 2 - pC 2, [(pC (1 / 4) * pX,
      (⟨[[-pX, 1]], [1]⟩ : AElt))])].map (blockVal R)).sum
    rw [hg, hv, Derivation.map_zero, zero_add, List.map_singleton, List.sum_singleton, hblk,
      div_sub_div _ _ h1 h2, div_eq_div_iff h3 (mul_ne_zero h1 h2)]
    linear_combination (-(R.x ^ 2) / 2) * hs'

end Holds

end Risch.AlgC.M2
