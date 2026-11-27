import Risch.K0.CompatGC
import Risch.GC.K.Defs

/-!
# K0-2b: ℚ's expansions are the generic ones (ADR 0057 A.9c, the Mathlib side)

With ADR 0057 amendment B the generic `IsExpansion` has a fourth conjunct, `ε` `K`-linear. Over ℚ it
is automatic (there is one ring map out of ℚ), so ℚ's `IsExpansion` is the generic one at `K = ℚ`
(`isExpansion_toK`), and the ℚ statements that mention expansions are unaffected.
-/

namespace Risch.GC.K

open CompPoly

theorem xSeries_toK (w : GC.PlaceW) : (PlaceW.toK w).xSeries = w.xSeries := rfl

theorem isExpansion_toK (C : GC.Curve) [hC : Fact (Irreducible C.toPolyK)] (w : GC.PlaceW) {R : Type}
    [CommRing R] (ι : AdjoinRoot (CPolynomial.toPoly w.μ) ≃+* R) (ε : GC.FF C →+* LaurentSeries R) :
    IsExpansion C (PlaceW.toK w) ι ε ↔ GC.IsExpansion C w ι ε := by
  constructor
  · rintro ⟨h1, h2, h3, -⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, h3, fun a => ?_⟩
    have key := RingHom.congr_fun (RingHom.ext_rat (ε.comp (algebraMap ℚ (FF C)))
      (HahnSeries.C.comp (ι.toRingHom.comp (algebraMap ℚ (AdjoinRoot (CPolynomial.toPoly w.μ)))))) a
    convert key using 3
    all_goals
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      try congr 2
      try exact RingHom.ext_rat _ _

end Risch.GC.K
