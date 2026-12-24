import Risch.AlgC.M4.P6.SupportP
import Risch.Algebraic.Generic.AlgC.M4.P6.SuppAuxP

/-!
# ADR 0062 P6-S1 for `supportP`: generic lemmas

- `list_split`, `taylor_split`: if `f = Π gⱼ^{eⱼ}` and `η` is a simple root of `gᵢ` and a root of no other `gⱼ`, then `η`
  is a root of `f` of multiplicity exactly `eᵢ` (in the Taylor form `placeP`'s hypotheses read);
- `checkFibreK_of_parts`: a fibre passes `checkFibreK` from its parts.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial CompPoly Risch.GC Risch.GC.K
open Risch.AlgC (IrrCertSystem)

section Mult

variable {E : Type} [Field E]


end Mult

section Parts

variable {K : Type} [Field K] [DecidableEq K] {W : Type} [Inhabited W]

/-- **A fibre passes `checkFibreK` from its parts.** -/
lemma checkFibreK_of_parts (S : IrrCertSystem K W) (C : Curve K) (B : OrderBasis K) (fw : FibreWK K W)
    (hpl : ∀ w ∈ fw.places, checkPlaceK S C B fw.π w = true ∧ w.μ.natDegree % fw.π.natDegree = 0)
    (hsum : (fw.places.map fun w => w.e * (w.μ.natDegree / fw.π.natDegree)).sum = C.n)
    (hlen : ((List.range fw.places.length).flatMap fun i =>
      ((List.range fw.places.length).filter (i < ·)).map fun j => (i, j)).length = fw.sep.length)
    (hsep : ∀ x ∈ ((List.range fw.places.length).flatMap fun i =>
        ((List.range fw.places.length).filter (i < ·)).map fun j => (i, j)).zip fw.sep,
      let wi := fw.places.getD x.1.1 default
      let wj := fw.places.getD x.1.2 default
      let Ti := max (wi.M + 1) (wi.ys.length + 1)
      let Tj := max (wj.M + 1) (wj.ys.length + 1)
      sord wi.μ Ti (wi.elemSeries C B Ti x.2).2 + 1 < wi.ys.length ∧
        sord wi.μ Ti (wi.elemSeries C B Ti x.2).1 > sord wi.μ Ti (wi.elemSeries C B Ti x.2).2 ∧
        sord wj.μ Tj (wj.elemSeries C B Tj x.2).2 < wj.ys.length ∧
        sord wj.μ Tj (wj.elemSeries C B Tj x.2).1 = sord wj.μ Tj (wj.elemSeries C B Tj x.2).2) :
    checkFibreK S C B fw = true := by
  unfold checkFibreK
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨fun w hw => ?_, hsum⟩, hlen⟩, fun x hx => ?_⟩
  · exact ⟨(hpl w hw).1, (hpl w hw).2⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hsep x hx
    exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

end Parts

end Risch.AlgC.M4.P6
