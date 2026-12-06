import Risch.AlgC.M1.LP
import Risch.GCInt.Lin

/-!
# ADR 0054 stage P4 (M1⁰): a realization of a G5 curve is a GI realization

`AlgReal` (ADR 0052) has no degree field; GI's `GReal` (ADR 0032 amendment A1) has
`[Ck⟮x⟯ : … ] = n`. On G5's curves `f` is irreducible over `Ck(x)` (the Eisenstein witness, AB-S1),
so `f` is the minimal polynomial of `y` over `Ck⟮x⟯` and the degree is `n` (`AlgReal.deg`). The
`Ck⟮x⟯ ≅ Ck(X)` lemmas below are GI's (`GCInt/Places.lean`), restated for `AlgReal` (they read no
degree).
-/

universe u

namespace Risch.AlgC.M1

open Risch Risch.GC Risch.GCInt Polynomial CompPoly
open scoped Differential

/-- The GI input of an algebraic input (same fields). -/
def gin (inp : AlgInput) : GInput := ⟨inp.C, inp.num, inp.den⟩

end Risch.AlgC.M1

namespace Risch.AlgC

open Risch.AlgC.M1 Risch Risch.GC Risch.GCInt Polynomial CompPoly
open scoped Differential

variable {inp : AlgInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L)

lemma AlgReal.aeval_x_ne_zero_Ck {p : Ck[X]} (hp : p ≠ 0) : aeval R.x p ≠ 0 := by
  intro h0
  obtain ⟨k, hk⟩ := mem_range_of_isIntegral_algClosed (show IsAlgebraic Ck R.x from ⟨p, hp, h0⟩).isIntegral
  have := R.x_deriv
  rw [← hk, R.const k] at this
  exact zero_ne_one this

/-- `ψ : Ck(X) → L`, `X ↦ x`. -/
noncomputable def AlgReal.ψ : RatFunc Ck →+* L :=
  RatFunc.liftRingHom (aeval R.x).toRingHom fun p hp =>
    mem_nonZeroDivisors_of_ne_zero (R.aeval_x_ne_zero_Ck (nonZeroDivisors.ne_zero hp))

lemma AlgReal.ψ_algebraMap (p : Ck[X]) : R.ψ (algebraMap Ck[X] (RatFunc Ck) p) = aeval R.x p := by
  have := RatFunc.liftRingHom_apply_div (aeval R.x).toRingHom (fun p hp =>
    mem_nonZeroDivisors_of_ne_zero (R.aeval_x_ne_zero_Ck (nonZeroDivisors.ne_zero hp))) p 1
  rw [map_one, div_one, map_one, div_one] at this
  exact this

lemma AlgReal.ψ_C (k : Ck) : R.ψ (RatFunc.C k) = algebraMap Ck L k := by
  rw [← RatFunc.algebraMap_C, R.ψ_algebraMap, aeval_C]

lemma AlgReal.ψ_X : R.ψ RatFunc.X = R.x := by
  rw [← RatFunc.algebraMap_X, R.ψ_algebraMap, aeval_X]

/-- `Ck⟮x⟯` inside `L`. -/
abbrev AlgReal.Kx : IntermediateField Ck L := IntermediateField.adjoin Ck {R.x}

lemma AlgReal.ψ_mem (r : RatFunc Ck) : R.ψ r ∈ R.Kx := by
  induction r using RatFunc.induction_on with
  | f p q _ =>
    rw [map_div₀, R.ψ_algebraMap, R.ψ_algebraMap]
    have hx : R.x ∈ R.Kx := IntermediateField.mem_adjoin_simple_self Ck R.x
    have hmem : ∀ p : Ck[X], aeval R.x p ∈ R.Kx := by
      intro p
      induction p using Polynomial.induction_on with
      | C a => rw [aeval_C]; exact IntermediateField.algebraMap_mem _ a
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
      | monomial k a _ =>
        rw [map_mul, map_pow, aeval_C, aeval_X]
        exact mul_mem (IntermediateField.algebraMap_mem _ a) (pow_mem hx _)
    exact div_mem (hmem p) (hmem q)

lemma AlgReal.Kx_le_range :
    R.Kx ≤ (R.ψ.fieldRange).toIntermediateField (fun k => ⟨RatFunc.C k, R.ψ_C k⟩) := by
  rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
  exact ⟨RatFunc.X, R.ψ_X⟩

/-- `ψ : Ck(X) ≃ Ck⟮x⟯`. -/
noncomputable def AlgReal.eψ : RatFunc Ck ≃+* R.Kx :=
  RingEquiv.ofBijective (R.ψ.codRestrict R.Kx.toSubfield R.ψ_mem)
    ⟨fun a b h => R.ψ.injective (congrArg Subtype.val h), fun z => by
      obtain ⟨r, hr⟩ := R.Kx_le_range z.2
      exact ⟨r, Subtype.ext hr⟩⟩

lemma AlgReal.eψ_apply (r : RatFunc Ck) : (R.eψ r : L) = R.ψ r := rfl

/-- `ℚ[x] → Ck⟮x⟯`. -/
noncomputable def AlgReal.σ : ℚ[X] →+* R.Kx :=
  R.eψ.toRingHom.comp ((algebraMap Ck[X] (RatFunc Ck)).comp (mapRingHom (algebraMap ℚ Ck)))

lemma AlgReal.σ_val (p : ℚ[X]) : (R.σ p : L) = p.eval₂ (algebraMap ℚ L) R.x := by
  show R.ψ _ = _
  rw [RingHom.comp_apply, coe_mapRingHom, R.ψ_algebraMap, aeval_def, eval₂_map]
  congr 1
  exact RingHom.ext fun a => by simp only [eq_ratCast, map_ratCast]

/-- `f` over `Ck⟮x⟯`. -/
noncomputable def AlgReal.fK : R.Kx[X] := inp.C.toPoly.map R.σ

lemma AlgReal.fK_monic : R.fK.Monic := (toPoly_monic' inp.C).map _

lemma AlgReal.aeval_y_fK : aeval R.y R.fK = 0 := by
  rw [AlgReal.fK, aeval_def, eval₂_map]
  have : (algebraMap R.Kx L).comp R.σ = Polynomial.eval₂RingHom (algebraMap ℚ L) R.x :=
    RingHom.ext fun p => R.σ_val p
  rw [this]; exact R.curve

lemma AlgReal.y_isIntegral : IsIntegral R.Kx R.y := ⟨R.fK, R.fK_monic, R.aeval_y_fK⟩

lemma AlgReal.adjoin_y_eq_top : IntermediateField.adjoin R.Kx {R.y} = ⊤ := by
  have h := IntermediateField.adjoin_simple_adjoin_simple Ck (α := R.x) R.y
  rw [show (IntermediateField.adjoin Ck {R.x, R.y} : IntermediateField Ck L) = ⊤ from R.gen] at h
  exact IntermediateField.restrictScalars_injective Ck (h.trans IntermediateField.restrictScalars_top.symm)

/-- `f` is irreducible over `Ck⟮x⟯` once the Eisenstein witness passes (AB-S1 through `ψ`; ADR 0060 S6a: the only
use of `superM1` in `fK_irreducible`, generalized in place, so K1's `checkEis_eisOf3` serves too). -/
lemma AlgReal.fK_irreducible_E (hE : checkEis inp.C (eisOf inp.C) = true) : Irreducible R.fK := by
  have h := irreducible_of_checkEis inp.C _ hE Ck
  have he : R.fK = (inp.C.toPoly.map ((algebraMap Ck[X] (RatFunc Ck)).comp
      (mapRingHom (algebraMap ℚ Ck)))).map R.eψ.toRingHom := by
    rw [AlgReal.fK, Polynomial.map_map]; rfl
  rw [he]
  exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv R.eψ)).2 h

/-- On G5's curves `f` is irreducible over `Ck⟮x⟯`. -/
lemma AlgReal.fK_irreducible (hS : superM1 inp.C = true) : Irreducible R.fK :=
  R.fK_irreducible_E (checkEis_eisOf inp.C hS)

/-- **`[L : Ck⟮x⟯] = n`** when `f` is irreducible over `Ck⟮x⟯` (ADR 0060 S3: `AlgReal.deg`'s only use of
`superM1`, generalized in place). -/
theorem AlgReal.deg_of (hirr : Irreducible R.fK) :
    Module.finrank (IntermediateField.adjoin Ck {R.x}) L = inp.C.n := by
  have hmin : minpoly R.Kx R.y = R.fK :=
    (minpoly.eq_of_irreducible_of_monic hirr R.aeval_y_fK R.fK_monic).symm
  have hfin : Module.finrank R.Kx (IntermediateField.adjoin R.Kx {R.y}) = inp.C.n := by
    rw [IntermediateField.adjoin.finrank R.y_isIntegral, hmin, AlgReal.fK,
      (toPoly_monic' inp.C).natDegree_map, toPoly_natDegree']
  rw [R.adjoin_y_eq_top, IntermediateField.finrank_top'] at hfin
  exact hfin

/-- **`[L : Ck⟮x⟯] = n`** on G5's curves. -/
theorem AlgReal.deg (hS : superM1 inp.C = true) :
    Module.finrank (IntermediateField.adjoin Ck {R.x}) L = inp.C.n :=
  R.deg_of (R.fK_irreducible hS)

/-- **The GI realization** of a realization whose degree `[L : Ck⟮x⟯]` is `n` (ADR 0060 S3: `toG`'s
only use of `superM1`, generalized in place). -/
noncomputable def AlgReal.toGd (hdeg : Module.finrank (IntermediateField.adjoin Ck {R.x}) L = inp.C.n) :
    GReal (gin inp) Ck L :=
  ⟨R.x, R.y, R.x_deriv, R.curve, R.const, R.constants, R.gen, hdeg⟩

/-- **The GI realization** of a realization whose curve passes its Eisenstein witness (ADR 0060 S6a). -/
noncomputable def AlgReal.toGE (hE : checkEis inp.C (eisOf inp.C) = true) : GReal (gin inp) Ck L :=
  R.toGd (R.deg_of (R.fK_irreducible_E hE))

/-- **The GI realization** of a realization of a G5 curve. -/
noncomputable def AlgReal.toG (hS : superM1 inp.C = true) : GReal (gin inp) Ck L :=
  R.toGd (R.deg hS)

/-- `toG` is `toGE` at `superM1`'s Eisenstein witness (the degree fields are proofs). -/
theorem AlgReal.toG_eq_toGE (hS : superM1 inp.C = true) : R.toG hS = R.toGE (checkEis_eisOf inp.C hS) := rfl

end Risch.AlgC
