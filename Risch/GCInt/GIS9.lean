import Risch.GCInt.AbsIrrQbar
import Risch.GCInt.Places
import Risch.NonVac.Algebraic
import Risch.G0K.Exists
import Risch.G0.Param

/-!
# ADR 0032 GI-S9 (amendment A1): non-vacuity over `ℚ̄`

`L = ℚ̄(x)[Y]/(f)`, a field by GI-S1 (`checkCurveG_absIrr`), with Mathlib's `Differential` on
`AdjoinRoot` over the repo's `d/dx` on `RatFunc ℚ̄`. Its constants are `ℚ̄`
(`Risch.NonVac.constants_of_algebraic`: an algebraic extension of `ℚ̄(x)`, whose constants are `ℚ̄`
(`G0K.ratFunc_constants`)). `ℚ̄(x, y) = L` (`G0.subfield_top`), and `[L : ℚ̄(x)] = n` (the power basis,
transported along `ℚ̄(x) ≃ ℚ̄⟮x⟯`).
-/

set_option linter.unusedSectionVars false

open Polynomial
open scoped Differential Risch

namespace Risch.GCInt

open Risch.GC

local notation "Qb" => AlgebraicClosure ℚ

section GIS9

variable {inp : GInput}

/-- **Non-vacuity from absolute irreducibility:** a curve with `f` irreducible over `ℚ̄(x)` has a
realization over `ℚ̄`. -/
theorem exists_gReal_of (hirr0 : Irreducible (inp.C.toPoly.map
      ((algebraMap (Polynomial Qb) (RatFunc Qb)).comp (Polynomial.mapRingHom (algebraMap ℚ Qb))))) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra (AlgebraicClosure ℚ) L)
      (_ : CharZero L), Nonempty (GReal inp (AlgebraicClosure ℚ) L) := by
  letI : Differential Qb := ⟨0⟩
  have : Fact (∀ c : Qb, c′ = 0) := ⟨fun _ => rfl⟩
  set ι : ℚ[X] →+* RatFunc Qb :=
    (algebraMap (Polynomial Qb) (RatFunc Qb)).comp (Polynomial.mapRingHom (algebraMap ℚ Qb)) with hι
  set fK : (RatFunc Qb)[X] := inp.C.toPoly.map ι with hfK
  have hirr : Irreducible fK := hirr0
  have hmon : fK.Monic := (toPoly_monic' inp.C).map ι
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
  have halg : ∀ k : Qb, algebraMap Qb L k = of (RatFunc.C k) := fun k => by
    rw [IsScalarTower.algebraMap_apply Qb (RatFunc Qb) L, RatFunc.algebraMap_eq_C]; rfl
  have hofι : of.comp ι = Polynomial.eval₂RingHom (algebraMap ℚ L) x := by
    refine Polynomial.ringHom_ext (fun q => ?_) ?_
    · exact congrArg (· q) (Subsingleton.elim ((of.comp ι).comp Polynomial.C)
        ((Polynomial.eval₂RingHom (algebraMap ℚ L) x).comp Polynomial.C))
    · simp [hι, x, RatFunc.algebraMap_X]
  -- `ℚ̄(x) = of(ℚ̄(X))` inside `L`
  set Kx : IntermediateField Qb L := IntermediateField.adjoin Qb {x}
  have hof : ∀ a : RatFunc Qb, of a ∈ Kx := by
    let T : Subfield (RatFunc Qb) := Kx.toSubfield.comap of
    have hT := Risch.G0.subfield_top T
      (fun k => by show of (RatFunc.C k) ∈ Kx; rw [← halg]; exact Kx.algebraMap_mem k)
      (IntermediateField.subset_adjoin Qb _ (Set.mem_singleton x))
    intro a
    have : a ∈ T := hT ▸ Subfield.mem_top a
    exact this
  have hKx : ∀ z ∈ Kx, ∃ a, of a = z := by
    have hle : Kx ≤ (of.fieldRange).toIntermediateField (fun k => ⟨RatFunc.C k, (halg k).symm⟩) := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact ⟨RatFunc.X, rfl⟩
    intro z hz
    exact hle hz
  refine ⟨L, inferInstance, inferInstance, inferInstance, hCharL, ⟨{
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
    gen := ?_
    deg := ?_ }⟩⟩
  · -- generation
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
  · -- `[L : ℚ̄(x)] = n`
    let e : RatFunc Qb ≃+* Kx := RingEquiv.ofBijective (of.codRestrict Kx.toSubfield hof)
      ⟨fun a b h => of.injective (congrArg Subtype.val h), fun z => by
        obtain ⟨a, ha⟩ := hKx z.1 z.2
        exact ⟨a, Subtype.ext ha⟩⟩
    rw [← Algebra.finrank_eq_of_equiv_equiv e (RingEquiv.refl L) (RingHom.ext fun a => rfl),
      (AdjoinRoot.powerBasis hfK0).finrank, AdjoinRoot.powerBasis_dim, hfK,
      (toPoly_monic' inp.C).natDegree_map, toPoly_natDegree']

/-- **GI-S9 (amendment A1). Non-vacuity:** a checked curve has a realization over `ℚ̄`. -/
theorem exists_gReal (c : GCert) (hc : checkCurveG inp c = true) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra (AlgebraicClosure ℚ) L)
      (_ : CharZero L), Nonempty (GReal inp (AlgebraicClosure ℚ) L) :=
  exists_gReal_of (checkCurveG_absIrr c hc)

end GIS9

end Risch.GCInt
