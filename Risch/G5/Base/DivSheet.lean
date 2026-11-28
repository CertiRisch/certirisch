import Risch.G5.Base.SheetInt
import Risch.G5.Defs
import Risch.GC.Div.Bridge
import Risch.GC.Places.Ideal

/-! Moved verbatim from `Risch.G5.DivSheet` (debt 21 S4, pure moves): the declarations of that module the generic
`Risch.G5.K` chain reuses, so that the chain does not import a module whose ℚ proofs become wrappers. -/

namespace Risch.G5

open Risch.GC Risch.GCInt Polynomial IsDedekindDomain CompPoly

/-- `rescale c` of a polynomial is the polynomial composed with `c·X`. -/
lemma rescale_coe {K : Type*} [CommRing K] (c : K) (Q : K[X]) :
    PowerSeries.rescale c (Q : PowerSeries K) = ((Q.comp (Polynomial.C c * X) : K[X]) : PowerSeries K) := by
  have key : (PowerSeries.rescale c).comp (Polynomial.coeToPowerSeries.ringHom (R := K)) =
      (Polynomial.coeToPowerSeries.ringHom (R := K)).comp (Polynomial.compRingHom (Polynomial.C c * X)) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp [rescale_C']
    · simp [PowerSeries.rescale_X]
  exact congrArg (fun φ => φ Q) key

section Internal

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- `aeval` at the image of a polynomial in `𝕂⟦t⟧⧸I` is the image of the composite. -/
lemma aeval_mk_coe (I : Ideal (PowerSeries 𝕂)) (G : 𝕂[X]) (P : ℤ_[p][X]) :
    aeval (Ideal.Quotient.mk I (G : PowerSeries 𝕂)) P =
      Ideal.Quotient.mk I (((P.map (algebraMap ℤ_[p] 𝕂)).comp G : 𝕂[X]) : PowerSeries 𝕂) := by
  have key : (aeval (Ideal.Quotient.mk I (G : PowerSeries 𝕂))).toRingHom =
      (Ideal.Quotient.mk I).comp ((Polynomial.coeToPowerSeries.ringHom (R := 𝕂)).comp
        ((Polynomial.compRingHom G).comp (Polynomial.mapRingHom (algebraMap ℤ_[p] 𝕂)))) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, RingHom.comp_apply,
        Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.coe_compRingHom, C_comp,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
      rw [← PowerSeries.algebraMap_apply, Ideal.Quotient.mk_algebraMap]
    · simp
  exact congrArg (fun φ => φ P) key

end Internal

end Risch.G5
