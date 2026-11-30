import Risch.AlgC.M2.RB.Answer
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# ADR 0058 part B, stage B2: the averaging maps `π_ρ`

Signed off with part B v3 (2026-11-30): Appendix A, B.4's `avgOver` (M2-D8, verbatim) and its texts,
here with their proofs:
* `avg_eq_trace`: the average of `v`'s conjugates over a field `F` is `Tr_{M/F}(v)/[M : F]` for any
  finite `M ∋ v` (Mathlib's `trace_eq_finrank_mul_minpoly_nextCoeff` and the tower law);
* M2-S8a `avgOver_add`, `avgOver_smul` (ℚ-linearity on algebraic elements, through a common `M`);
* L-5's `avgOver_rat`, `avgOver_self`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.AlgC.M2

open Polynomial Module IntermediateField

/-- The average of `v`'s conjugates over `F` is the trace from any finite `M ∋ v`, divided by
`[M : F]`. -/
theorem avg_eq_trace {F E : Type*} [Field F] [Field E] [Algebra F E] [CharZero F]
    (M : IntermediateField F E) [FiniteDimensional F M] (v : E) (hv : v ∈ M) :
    algebraMap F E (-(minpoly F v).nextCoeff) / ((minpoly F v).natDegree : E) =
      algebraMap F E (Algebra.trace F M ⟨v, hv⟩) / (finrank F M : E) := by
  set x : M := ⟨v, hv⟩
  have hmin : minpoly F x = minpoly F v :=
    (minpoly.algebraMap_eq (algebraMap M E).injective x).symm
  have hint : IsIntegral F x := .of_finite F x
  have htr := trace_eq_finrank_mul_minpoly_nextCoeff (K := F) (L := M) x
  have hfr : finrank F M = finrank F F⟮x⟯ * finrank F⟮x⟯ M := (finrank_mul_finrank F F⟮x⟯ M).symm
  rw [adjoin.finrank hint, hmin] at hfr
  rw [hmin] at htr
  have hchar : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  have h1 : (finrank F⟮x⟯ M : E) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have h2 : ((minpoly F v).natDegree : E) ≠ 0 := by
    rw [← hmin]; exact Nat.cast_ne_zero.2 (minpoly.natDegree_pos hint).ne'
  rw [htr, hfr, map_mul, map_natCast, Nat.cast_mul]
  field_simp

section Span

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

/-- **M2-D8 (v1 text). The averaging map `π_ρ`** (semantic). -/
noncomputable def avgOver (ρ v : Ck) : Ck :=
  (-((minpoly (IntermediateField.adjoin ℚ {ρ}) v).nextCoeff : Ck)) /
    ((minpoly (IntermediateField.adjoin ℚ {ρ}) v).natDegree : Ck)

/-- `π_ρ` through a finite `M ∋ v` over `ℚ(ρ)`. -/
lemma avgOver_eq_trace (ρ v : Ck) (M : IntermediateField (IntermediateField.adjoin ℚ {ρ}) Ck)
    [FiniteDimensional (IntermediateField.adjoin ℚ {ρ}) M] (hv : v ∈ M) :
    avgOver ρ v = algebraMap (IntermediateField.adjoin ℚ {ρ}) Ck
      (Algebra.trace (IntermediateField.adjoin ℚ {ρ}) M ⟨v, hv⟩) / (finrank (IntermediateField.adjoin ℚ {ρ}) M : Ck) := by
  rw [← avg_eq_trace M v hv, avgOver, map_neg]
  rfl

/-- `v` algebraic over ℚ is integral over `ℚ(ρ)`. -/
lemma isIntegral_over_adjoin (ρ v : Ck) (hv : IsAlgebraic ℚ v) :
    IsIntegral (IntermediateField.adjoin ℚ {ρ}) v :=
  (hv.isIntegral).tower_top

/-- **M2-S8a (new; H-2 item 6: `π_ρ` is ℚ-linear on algebraic elements).** For `ρ` algebraic,
`π_ρ(v) = Tr_{M/ℚ(ρ)}(v)/[M : ℚ(ρ)]` for any finite `M ⊇ ℚ(ρ, v)`, so additive and ℚ-homogeneous. -/
theorem avgOver_add (ρ v w : Ck) (hρ : IsAlgebraic ℚ ρ) (hv : IsAlgebraic ℚ v)
    (hw : IsAlgebraic ℚ w) : avgOver ρ (v + w) = avgOver ρ v + avgOver ρ w := by
  set K := IntermediateField.adjoin ℚ {ρ}
  set M : IntermediateField K Ck := IntermediateField.adjoin K {v, w}
  have : FiniteDimensional K M := finiteDimensional_adjoin (by
    rintro x (rfl | rfl)
    · exact isIntegral_over_adjoin ρ x hv
    · exact isIntegral_over_adjoin ρ x hw)
  have hvM : v ∈ M := subset_adjoin K _ (by simp)
  have hwM : w ∈ M := subset_adjoin K _ (by simp)
  rw [avgOver_eq_trace ρ v M hvM, avgOver_eq_trace ρ w M hwM,
    avgOver_eq_trace ρ (v + w) M (M.add_mem hvM hwM), ← add_div, ← map_add, ← map_add]
  rfl

theorem avgOver_smul (ρ v : Ck) (q : ℚ) (hρ : IsAlgebraic ℚ ρ) (hv : IsAlgebraic ℚ v) :
    avgOver ρ ((q : Ck) * v) = (q : Ck) * avgOver ρ v := by
  set K := IntermediateField.adjoin ℚ {ρ}
  set M : IntermediateField K Ck := IntermediateField.adjoin K {v}
  have : FiniteDimensional K M := finiteDimensional_adjoin (by
    rintro x rfl; exact isIntegral_over_adjoin ρ x hv)
  have hvM : v ∈ M := subset_adjoin K _ (by simp)
  have hqv : (q : Ck) * v ∈ M := M.mul_mem (M.algebraMap_mem (q : K)) hvM
  rw [avgOver_eq_trace ρ v M hvM, avgOver_eq_trace ρ _ M hqv, mul_div_assoc']
  congr 1
  have : (⟨(q : Ck) * v, hqv⟩ : M) = (q : K) • (⟨v, hvM⟩ : M) := by
    ext; simp [Algebra.smul_def]
  rw [this, LinearMap.map_smul, smul_eq_mul, map_mul, map_ratCast]

/-- **L-5 (new; sanity): `π_ρ` fixes `ℚ(ρ)`** (in particular `π_{√2}(−√2) = −√2`). -/
theorem avgOver_self (ρ v : Ck) (hρ : IsAlgebraic ℚ ρ) (hv : v ∈ IntermediateField.adjoin ℚ {ρ}) :
    avgOver ρ v = v := by
  have h : v = algebraMap (IntermediateField.adjoin ℚ {ρ}) Ck ⟨v, hv⟩ := rfl
  rw [avgOver, h, minpoly.eq_X_sub_C_of_algebraMap_inj _ (algebraMap (IntermediateField.adjoin ℚ {ρ}) Ck).injective,
    nextCoeff_X_sub_C, natDegree_X_sub_C]
  simp

/-- **L-5 (new; sanity): `π_ρ` fixes rationals.** -/
theorem avgOver_rat (ρ : Ck) (r : ℚ) : avgOver ρ (r : Ck) = r := by
  have h : (r : Ck) = algebraMap (IntermediateField.adjoin ℚ {ρ}) Ck (r : IntermediateField.adjoin ℚ {ρ}) := by
    simp
  rw [avgOver, h, minpoly.eq_X_sub_C_of_algebraMap_inj _ (algebraMap (IntermediateField.adjoin ℚ {ρ}) Ck).injective,
    nextCoeff_X_sub_C, natDegree_X_sub_C]
  simp

end Span

end Risch.AlgC.M2
