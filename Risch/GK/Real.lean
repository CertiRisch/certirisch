import Risch.GK.Defs
import Risch.NonVac.Algebraic
import Risch.GC.K.Defs
import Risch.Algebraic.Generic.G0.Param
import Risch.Algebraic.Generic.G0K.Exists

/-!
# ADR 0065 field-generic class C, stage 1: S-K5 `exists_algRealK` (non-vacuity)

Statement verbatim from the signed draft v1 (ADR 0065 §28.49). The proof is GI-S9's `exists_gReal_of` over `K₀`:
`L = K̄₀(x)[Y]/(f)` with Mathlib's `Differential` on `AdjoinRoot` over the repo's `d/dx` on `RatFunc K̄₀`; its
constants are `K̄₀` (`Risch.NonVac.constants_of_algebraic`, `G0K.ratFunc_constants`); `K̄₀(x, y) = L`
(`G0.subfield_top`). `f` is irreducible over `K̄₀(x)` from `SCK`'s `AbsIrr` by Gauss's lemma (`f` monic). The
`K₀`-algebra structure on `L` is the composite `K₀ → K̄₀ → K̄₀(x) → L`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Differential Risch

namespace Risch.AlgCK

open Risch.GC

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ClassCBase K₀]

local notation "Qb" => AlgebraicClosure K₀

/-- **S-K5 (non-vacuity, checklist item 10).** Every input in `SCK` has a realization (over `AlgebraicClosure K₀`), so
`notElementary` and `integral` answers are not vacuously sound (the ℚ analogue is C6c-5's `exists_algReal_C`). -/
theorem exists_algRealK {inp : AlgInputK K₀} (hS : SCK inp) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra (AlgebraicClosure K₀) L) (_ : Algebra K₀ L)
      (_ : CharZero L), Nonempty (AlgRealK inp (AlgebraicClosure K₀) L) := by
  obtain ⟨-, habs⟩ := hS
  letI : Differential Qb := ⟨0⟩
  have : Fact (∀ c : Qb, c′ = 0) := ⟨fun _ => rfl⟩
  set ι : K₀[X] →+* RatFunc Qb :=
    (algebraMap (Polynomial Qb) (RatFunc Qb)).comp (Polynomial.mapRingHom (algebraMap K₀ Qb)) with hι
  set fK : (RatFunc Qb)[X] := inp.C.toPoly.map ι with hfK
  have hmon0 : inp.C.toPoly.Monic := Risch.GC.K.toPoly_monic inp.C
  have hirr : Irreducible fK := by
    rw [hfK, hι, ← Polynomial.map_map]
    exact (Monic.irreducible_iff_irreducible_map_fraction_map (hmon0.map _)).1 habs
  have hmon : fK.Monic := hmon0.map ι
  have : Fact (Irreducible fK) := ⟨hirr⟩
  have : Fact fK.Monic := ⟨hmon⟩
  set L := AdjoinRoot fK
  set of := AdjoinRoot.of fK
  set x : L := of RatFunc.X
  set y : L := AdjoinRoot.root fK
  have hfK0 : fK ≠ 0 := hmon.ne_zero
  haveI : Module.Finite (RatFunc Qb) L := (AdjoinRoot.powerBasis hfK0).finite
  haveI : Algebra.IsAlgebraic (RatFunc Qb) L := Algebra.IsAlgebraic.of_finite _ _
  have hCharL : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  letI iK : Algebra K₀ L := ((algebraMap Qb L).comp (algebraMap K₀ Qb)).toAlgebra
  have halg : ∀ k : Qb, algebraMap Qb L k = of (RatFunc.C k) := fun k => by
    rw [IsScalarTower.algebraMap_apply Qb (RatFunc Qb) L, RatFunc.algebraMap_eq_C]; rfl
  have hofι : of.comp ι = Polynomial.eval₂RingHom (algebraMap K₀ L) x := by
    refine Polynomial.ringHom_ext (fun q => ?_) ?_
    · rw [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      show of (ι (Polynomial.C q)) = algebraMap Qb L (algebraMap K₀ Qb q)
      rw [halg, hι]
      simp [RatFunc.algebraMap_C]
    · simp [hι, x, RatFunc.algebraMap_X]
  set Kx : IntermediateField Qb L := IntermediateField.adjoin Qb {x}
  have hof : ∀ a : RatFunc Qb, of a ∈ Kx := by
    let T : Subfield (RatFunc Qb) := Kx.toSubfield.comap of
    have hT := Risch.G0.subfield_top T
      (fun k => by show of (RatFunc.C k) ∈ Kx; rw [← halg]; exact Kx.algebraMap_mem k)
      (IntermediateField.subset_adjoin Qb _ (Set.mem_singleton x))
    intro a
    have : a ∈ T := hT ▸ Subfield.mem_top a
    exact this
  refine ⟨L, inferInstance, inferInstance, inferInstance, iK, hCharL, ⟨{
    x := x
    y := y
    x_deriv := by
      show (algebraMap (RatFunc Qb) L RatFunc.X)′ = 1
      rw [← algebraMap.coe_deriv, deriv_X]; exact algebraMap.coe_one
    curve := by
      have h := AdjoinRoot.eval₂_root fK
      rw [hfK, eval₂_map, hofι] at h
      exact h
    const := fun k => by
      rw [halg]
      show (algebraMap (RatFunc Qb) L (RatFunc.C k))′ = 0
      rw [← algebraMap.coe_deriv, deriv_C]; exact algebraMap.coe_zero
    constants := fun z hz => by
      have h := Risch.NonVac.constants_of_algebraic (C := Qb) (K := RatFunc Qb) (M := L)
        (algebraMap Qb (RatFunc Qb)) (fun a ha => by
          obtain ⟨k, hk⟩ := Risch.G0K.ratFunc_constants Qb a ha
          exact ⟨k, by rw [← hk, RatFunc.algebraMap_eq_C]⟩) z hz
      rwa [← IsScalarTower.algebraMap_eq] at h
    gen := ?_ }⟩⟩
  set S := IntermediateField.adjoin Qb ({x, y} : Set L)
  have hxS : Kx ≤ S := IntermediateField.adjoin.mono _ _ _ (by simp)
  have hyS : y ∈ S := IntermediateField.subset_adjoin Qb _ (by simp)
  rw [eq_top_iff]
  rintro z -
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective z
  induction g using Polynomial.induction_on with
  | C a => exact hxS (hof a)
  | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
  | monomial k a _ =>
    rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    exact S.mul_mem (hxS (hof a)) (_root_.pow_mem hyS _)

end Risch.AlgCK
