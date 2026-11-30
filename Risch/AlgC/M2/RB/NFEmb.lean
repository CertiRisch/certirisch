import Risch.AlgC.M2.RB.PsGen
import Risch.NumField.Embed

/-!
# ADR 0058 part B, stage B2: the embeddings `τ_ρ : NF P → Ck`

For a root `ρ` of `P.poly` in a field `Ck`, `embAt P ρ` sends the generator to `ρ`; on `NF P`'s
coordinates it is `x ↦ Σᵢ xᵢ ρⁱ` (`embAt_apply`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.NumField

variable {Ck : Type} [Field Ck] [CharZero Ck]
variable (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]

/-- `τ_ρ : NF P → Ck`, `gen ↦ ρ`. -/
noncomputable def embAt (ρ : Ck) (hρ : aeval ρ P.poly = 0) : NF P →+* Ck :=
  (AdjoinRoot.lift (algebraMap ℚ Ck) ρ (by rw [← aeval_def]; exact hρ)).comp
    (NF.equivAdjoinRoot P).toRingHom

lemma embAt_apply (ρ : Ck) (hρ : aeval ρ P.poly = 0) (x : NF P) :
    embAt P ρ hρ x = ∑ i : Fin P.d, (x.coord i : Ck) * ρ ^ (i : ℕ) := by
  rw [embAt, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    equivAdjoinRoot_apply, toPoly_toCPoly, AdjoinRoot.lift_mk, eval₂_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval₂_mul, eval₂_C, eval₂_X_pow, eq_ratCast]

lemma embAt_gen (ρ : Ck) (hρ : aeval ρ P.poly = 0) : embAt P ρ hρ NF.gen = ρ := by
  rw [embAt, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    equivAdjoinRoot_gen, AdjoinRoot.lift_root]

lemma embAt_ofRat (ρ : Ck) (hρ : aeval ρ P.poly = 0) (q : ℚ) :
    embAt P ρ hρ (NF.ofRat q) = (q : Ck) := by
  rw [embAt, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    equivAdjoinRoot_ofRat]
  exact DFunLike.congr_fun (RingHom.ext_rat ((AdjoinRoot.lift (algebraMap ℚ Ck) ρ
    (by rw [← aeval_def]; exact hρ)).comp (algebraMap ℚ (AdjoinRoot P.poly))) (Rat.castHom Ck)) q

end Risch.AlgC.M2
