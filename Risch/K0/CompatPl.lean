import Risch.GC.Generic
import Risch.GC.Places.Defs
import Risch.GC.K.Defs
import Risch.Fac.Instances
import Risch.NumField.PlaceIrr

/-!
# K0-2a: ℚ's fast path and the conversions, the places part (ADR 0057, Appendix A.8–A.9c)

`irrQZ`, the `PlaceW`/`FibreW` conversions, the place and fibre checks' conversion lemmas (A.8), and
`isExpansion_toK` (A.9c, the Mathlib side: with amendment B the generic `IsExpansion` has a fourth
conjunct, `ε` `K`-linear, automatic over ℚ). Debt 21 S3 (2026-11-27): moved verbatim from
`Risch.K0.CompatGC` and `Risch.K0.CompatK` (deleted), and `k0wrap`, `factToK`, `isExp_toK` and
`aeval_conv` from `Risch.K0.DivToK`, below ℚ's place proofs, which are proved from the generic ones
through these. `CompatGC` keeps the divisor layer's part (A.9b).
-/

/-- Debt 21: prove a ℚ statement from the generic one named, at `K = ℚ` (`S = irrQZ` where it has
one), when the two statements agree up to unfolding. -/
syntax (name := k0wrap) "k0wrap " ident : tactic

macro_rules
  | `(tactic| k0wrap $t) => `(tactic| first
      | exact $t ..
      | exact $t (K := ℚ) ..
      | (apply $t <;> assumption)
      | (apply $t (K := ℚ) <;> assumption)
      | (apply $t (S := Risch.GC.K.irrQZ) <;> assumption)
      | exact $t (S := Risch.GC.K.irrQZ) ..)

set_option hygiene false in
/-- Debt 21 S3: `k0wrap`, also passing the section's `h : BasisFacts`/`OrderFacts`/`checkMaxAt`
hypothesis through the conversions (in `Risch.GC.Maximal`), and converting a generic `OrderFacts`/`BasisFacts` conclusion. -/
macro "k0wrapH " t:ident : tactic => `(tactic| first
  | k0wrap $t
  | exact $t (h := Risch.K0.Wrap.basisFacts_toK h) ..
  | exact $t (h := Risch.K0.Wrap.orderFacts_toK h) ..
  | exact Risch.K0.Wrap.orderFacts_ofK ($t (h := h) ..)
  | exact Risch.K0.Wrap.basisFacts_ofK ($t (h := h) ..))

namespace Risch.GC.K

open CompPoly
open Risch.AlgC (IrrCertSystem)

/-! ## A.8 ℚ's fast path as an `IrrCertSystem`, and the `PlaceW` conversion (review M-3) -/

/-- **K0-Q1. ℚ's fast path:** Rabin (`checkIrrQ`, no producer: an accelerator) or ADR 0033's
`ZCert` (producer `zcertOf`, which carries completeness). -/
def irrQZ : IrrCertSystem ℚ (GC.IrrCert × Option NumField.ZCert) where
  check g w := GC.checkIrrQZ g w.1 w.2
  produce g := (⟨2, []⟩, some (AlgC.zcertOf g))
  sound g w h := GC.irreducible_of_checkIrrQZ g w.1 w.2 h
  complete g hlc hi := by
    simp [GC.checkIrrQZ, AlgC.zcertOf_complete g hlc hi]

/-- **K0-Q2. The `PlaceW` conversion** (this one is real in the build too: ℚ's `PlaceW` keeps its
four irreducibility fields, decision on v1 (3)). -/
def PlaceW.toK (w : GC.PlaceW) : PlaceWK ℚ (GC.IrrCert × Option NumField.ZCert) :=
  ⟨(w.πIrr, w.πZ), w.μ, (w.μIrr, w.μZ), w.α, w.e, w.c, w.cinv, w.ys, w.M, w.z0, w.dinv, w.unif,
   w.resgen⟩

def FibreW.toK (fw : GC.FibreW) : FibreWK ℚ (GC.IrrCert × Option NumField.ZCert) :=
  ⟨fw.π, fw.places.map PlaceW.toK, fw.sep⟩

/-- `checkIrrQZ` certifies a monic polynomial (both Rabin's and ADR 0033's checks test the leading
coefficient). -/
theorem leadingCoeff_of_checkIrrQZ {g : PQ} {c : GC.IrrCert} {z : Option NumField.ZCert}
    (h : GC.checkIrrQZ g c z = true) : g.leadingCoeff = 1 := by
  have := GC.monic_of_checkIrrQZ h
  rw [CPolynomial.leadingCoeff_toPoly]; exact this

/-- **K0-Q3. The conversion lemma:** ℚ's place check is the generic one at `irrQZ` (ADR 0057
amendment A: the monicity conjuncts are implied by `checkIrrQZ`). -/
theorem checkPlace_toK (C : GC.Curve) (B : GC.OrderBasis) (π : PQ) (w : GC.PlaceW) :
    GC.checkPlace C B π w = checkPlaceK irrQZ C B π (PlaceW.toK w) := by
  have key : ∀ (a b c d r : Bool), (a = true → c = true) → (b = true → d = true) →
      (a && (b && r)) = (c && (d && (a && (b && r)))) := by
    intro a b c d r ha hb
    cases a <;> cases b <;> simp_all
  have hπ : GC.checkIrrQZ π w.πIrr w.πZ = true → (π.leadingCoeff == 1) = true := fun h => by
    rw [leadingCoeff_of_checkIrrQZ h]; rfl
  have hμ : GC.checkIrrQZ w.μ w.μIrr w.μZ = true → (w.μ.leadingCoeff == 1) = true := fun h => by
    rw [leadingCoeff_of_checkIrrQZ h]; rfl
  unfold GC.checkPlace checkPlaceK
  simp only [Bool.and_assoc]
  exact key _ _ _ _ _ hπ hμ

/-- **K0-Q3.** The fibre check likewise. -/
theorem checkFibre_toK (C : GC.Curve) (B : GC.OrderBasis) (fw : GC.FibreW) :
    GC.checkFibre C B fw = checkFibreK irrQZ C B (FibreW.toK fw) := by
  have hd : PlaceW.toK default = default := rfl
  have hg : ∀ (l : List GC.PlaceW) (i : ℕ), (l.map PlaceW.toK).getD i default = PlaceW.toK (l.getD i default) := by
    intro l i; rw [← hd, List.getD_map]
  simp only [GC.checkFibre, checkFibreK, FibreW.toK, List.all_map, List.length_map, List.map_map,
    Function.comp_def, hg, ← checkPlace_toK]
  rfl

/-! ### A.9c ℚ's expansions are the generic ones (moved from `Risch.K0.CompatK`) -/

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

namespace Risch.K0.Wrap

open Risch.GC CompPoly

/-! ### Debt 21: the expansion facts (moved from `Risch.K0.DivToK`) -/

section Facts

variable {C : Curve} [Fact (Irreducible C.toPolyK)]

instance factToK (w : PlaceW) [h : Fact (Irreducible (CPolynomial.toPoly w.μ))] :
    Fact (Irreducible (CPolynomial.toPoly (Risch.GC.K.PlaceW.toK w).μ)) := h

theorem isExp_toK {w : PlaceW} {R : Type} [CommRing R] {ι : AdjoinRoot (CPolynomial.toPoly w.μ) ≃+* R}
    {ε : FF C →+* LaurentSeries R} (h : IsExpansion C w ι ε) :
    Risch.GC.K.IsExpansion C (Risch.GC.K.PlaceW.toK w) ι ε :=
  (Risch.GC.K.isExpansion_toK C w ι ε).2 h

/-- `aeval` under the two `Algebra ℚ (FF D)` instances (ℚ's canonical one, and `AdjoinRoot`'s over
`RatFunc ℚ`, which the generic statements at `K = ℚ` carry). -/
theorem aeval_conv {D : Curve} [Fact (Irreducible D.toPolyK)] (x : FF D) (q : Polynomial ℚ) :
    @Polynomial.aeval ℚ (FF D) _ _
      (@AdjoinRoot.instAlgebra (RatFunc ℚ) ℚ _ D.toPolyK _ (RatFunc.instAlgebraOfPolynomial ℚ ℚ)) x q =
      Polynomial.aeval x q := by
  show Polynomial.eval₂ _ x q = Polynomial.eval₂ _ x q
  exact congrArg (fun f => Polynomial.eval₂ f x q) (RingHom.ext_rat _ _)

end Facts

end Risch.K0.Wrap
