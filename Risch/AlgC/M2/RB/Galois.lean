import Risch.AlgC.M2.RB.PsiSound
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.SplittingField.IsSplittingField

/-!
# ADR 0058 part B, stage B2: `π_ρ` as an average over a Galois group

For a splitting field `Ω ⊆ Ck` of `f ∈ ℚ[X]` (`omega f`: finite, Galois over ℚ) and `ρ, x ∈ Ω`,
`π_ρ(x)` is the average of `h x` over the stabilizer `H` of `ρ` in `Gal(Ω/ℚ)` (`avgOver_galois`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open Polynomial Module IntermediateField

/-- The average of `x`'s conjugates over `F` is `Tr_{E/F}(x)/[E : F]`. -/
theorem avg_eq_trace_top {F E : Type*} [Field F] [Field E] [Algebra F E] [CharZero F]
    [FiniteDimensional F E] (x : E) :
    algebraMap F E (-(minpoly F x).nextCoeff) / ((minpoly F x).natDegree : E) =
      algebraMap F E (Algebra.trace F E x) / (finrank F E : E) := by
  have hint : IsIntegral F x := .of_finite F x
  have htr := trace_eq_finrank_mul_minpoly_nextCoeff (K := F) (L := E) x
  have hfr : finrank F E = finrank F F⟮x⟯ * finrank F⟮x⟯ E := (finrank_mul_finrank F F⟮x⟯ E).symm
  rw [adjoin.finrank hint] at hfr
  have hchar : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  have h1 : (finrank F⟮x⟯ E : E) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have h2 : ((minpoly F x).natDegree : E) ≠ 0 := Nat.cast_ne_zero.2 (minpoly.natDegree_pos hint).ne'
  rw [htr, hfr, map_mul, map_natCast, Nat.cast_mul]
  field_simp

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

/-- The splitting field of `f` inside `Ck`. -/
noncomputable def omega (f : ℚ[X]) : IntermediateField ℚ Ck := IntermediateField.adjoin ℚ (f.rootSet Ck)

instance omega_isSplittingField (f : ℚ[X]) : IsSplittingField ℚ (omega (Ck := Ck) f) f :=
  IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

instance omega_finite (f : ℚ[X]) : FiniteDimensional ℚ (omega (Ck := Ck) f) :=
  IsSplittingField.finiteDimensional _ f

instance omega_isGalois (f : ℚ[X]) : IsGalois ℚ (omega (Ck := Ck) f) :=
  isGalois_iff.2 ⟨inferInstance, Normal.of_isSplittingField f⟩

end Risch.AlgC.M2
