import Risch.GK.GCInt.Complete

/-!
# ADR 0065 GK group 2 (over a field `K`): ADR 0032 stage GI3: the family's embeddings, at the good fibres

Ported from `Risch/GCInt/Embed.lean` (ADR 0065 §28.49, route R): only the declarations in the closure of class C's old ℚ run
(`integrateMCc`, removed in ADR 0065 §28.59) and its completeness proof that are specific to `ℚ`, with a constant field `K` for `ℚ`; same bodies and
proofs, the generic twins (`Risch.GC.K`) in place of the ℚ lemmas. The ℚ file is unchanged. Its original description
follows.

Off the listed fibres (`∀ k, πₖ(α) ≠ 0`), `f(α, Y)` has `n` distinct roots (`cover_fy_ne`: every root
is simple), and the `n` Hensel places through them are `n` distinct embeddings over `x ↦ α + t`
(`GReal.embOver_good`), pole-free at any `w` of order `0` at the family.
-/

set_option autoImplicit false

universe u

open Polynomial CompPoly Module
open scoped Differential

set_option linter.unusedSectionVars false

namespace Risch.GK.GCInt

open Risch.GCInt (C_eq_algebraMap DPlace)

open Risch.GC.K

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open Risch.Hyp
open Risch.GC

variable {inp : Risch.AlgCK.AlgInputK K} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [CharZero L] [Algebra K Ck] [IsScalarTower K Ck L]
  (R : GReal inp Ck L)

/-- A place is determined on `Ck(x)` by the image of `x`. -/
lemma DPlace.φ_comp_Kx (p : DPlace Ck L) {s : LaurentSeries Ck} (hs : IsTransc s) (hx : p.φ R.x = s) :
    p.φ.comp (algebraMap R.Kx L) = (expand s hs).comp R.eψ.symm.toRingHom := by
  have h : (p.φ.comp (algebraMap R.Kx L)).comp R.eψ.toRingHom = expand s hs := by
    refine Risch.G0.ringHom_ext_RF (fun c => ?_) ?_
    · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      rw [show algebraMap R.Kx L (R.eψ (RatFunc.C c)) = R.ψ (RatFunc.C c) from rfl, R.ψ_C, p.φ_C,
        Hyp.expand_C, Risch.GCInt.C_eq_algebraMap]
    · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      rw [show algebraMap R.Kx L (R.eψ RatFunc.X) = R.ψ RatFunc.X from rfl, R.ψ_X, hx, Hyp.expand_X]
  refine RingHom.ext fun a => ?_
  have := RingHom.congr_fun h (R.eψ.symm a)
  simpa using this

/-- `f(α, Y)` over `Ck`. -/
noncomputable def fAt (α : Ck) : Ck[X] := inp.C.toPoly.map (Polynomial.eval₂RingHom (algebraMap K Ck) α)

lemma fAt_monic (α : Ck) : (fAt (inp := inp) α).Monic := (toPoly_monic' inp.C).map _

lemma fAt_natDegree (α : Ck) : (fAt (inp := inp) α).natDegree = inp.C.n := by
  rw [fAt, (toPoly_monic' inp.C).natDegree_map, toPoly_natDegree']

end Risch.GK.GCInt
