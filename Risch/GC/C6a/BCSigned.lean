import Risch.GC.C6a.BCSupp
import Risch.GC.C6a.LocalC
import Risch.GC.C6a.BCBridge

/-!
# ADR 0065 C6a-3 (d), (e): the signed `suppFacts_bcSupp` and `listed_bcSupp`

Assembled from `suppFacts_bcSupp_of` / `listed_bcSupp_of` and the algebraic local facts `place_complete_C` /
`place_distinct_C`, with the basis facts and span over `NF P` from the ℚ checks (`basisFacts_bcC`, `span_bcC`).
-/

set_option linter.unusedVariables false
set_option autoImplicit false

open Polynomial CompPoly Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P6 Risch.AlgC.M4.P8
open IsDedekindDomain Risch.NumField

namespace Risch.GC.C6a

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
  {W₀ : Type} [Inhabited W₀]

/-- **C6a-3-S6. `SuppFacts` over `NF P`** for any ℚ-support with `SuppFacts`, given the ℚ checks of its own bases
(P8's `suppFacts_supportPK` without class P). The ℚ side is `checkSupp_facts` of `checkSupp_resSupp` (C4's `resSuppC`)
or of `supportC2_total`. -/
theorem suppFacts_bcSupp (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ)
    [Fact (Irreducible P.poly)] (S₀ : IrrCertSystem ℚ W₀) (C : Curve) [Fact (Irreducible C.toPolyK)]
    [Fact (Irreducible (C.baseChange (NF P)).toPolyK)] (hn : 2 ≤ C.n) {B Bi : OrderBasis} {mc mci : MaxCert}
    (hB : checkMax C B mc = true) (hBi : checkMaxAt C.atInf Bi mci = true)
    (s : Risch.GC.K.WSuppK ℚ W₀) (hs : Risch.GC.K.SuppFacts S₀ C B mc Bi mci s) :
    Risch.GC.K.SuppFacts (F P).toIrrCert (C.baseChange (NF P)) (OrderBasis.bc B) (MaxCert.bc mc)
      (OrderBasis.bc Bi) (MaxCert.bc mci) (bcSupp F P C mc mci s) := by
  haveI : FiniteDimensional ℚ (NF P) := inferInstance
  have hK : Algebra.IsAlgebraic ℚ (NF P) := Algebra.IsAlgebraic.of_finite ℚ (NF P)
  obtain ⟨hBK, -⟩ := basisFacts_bcC (K := NF P) C hB hBi
  have hspK := span_bcC (K := NF P) C hB
  exact suppFacts_bcSupp_of F P S₀ C hn hB hBi s hs
    (place_complete_C hK S₀ (F P).toIrrCert C B mc hs.fin hs.span hBK hspK)
    (place_distinct_C hK S₀ (F P).toIrrCert C B mc hs.fin hs.span hBK hspK)

/-- **C6a-3-S7. Coverage over `NF P`** (`SuppFacts` does not say which fibres are listed; probe 6). If every finite
place of `C` containing `g` is named in `s` (C4's `listed_of_mem` for `g = R.d`), then every finite place of `C_K`
containing `g` is named in `bcSupp s`. -/
theorem listed_bcSupp (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ)
    [Fact (Irreducible P.poly)] (S₀ : IrrCertSystem ℚ W₀) (C : Curve) [Fact (Irreducible C.toPolyK)]
    [Fact (Irreducible (C.baseChange (NF P)).toPolyK)] (hn : 2 ≤ C.n) {B Bi : OrderBasis} {mc mci : MaxCert}
    (hB : checkMax C B mc = true) (hBi : checkMaxAt C.atInf Bi mci = true)
    (s : Risch.GC.K.WSuppK ℚ W₀) (hs : Risch.GC.K.SuppFacts S₀ C B mc Bi mci s) (g : PQ)
    (hcov : ∀ v : HeightOneSpectrum (Risch.GC.OC C),
      algebraMap (Polynomial ℚ) (Risch.GC.OC C) (CPolynomial.toPoly g) ∈ v.asIdeal →
        ∃ fw ∈ s.fins, ∃ w ∈ fw.places, Risch.GC.K.PlaceIs C w v.asIdeal)
    (Q' : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange (NF P))))
    (hQ' : algebraMap (Polynomial (NF P)) (Risch.GC.K.OC (C.baseChange (NF P)))
      ((CPolynomial.toPoly g).map (algebraMap ℚ (NF P))) ∈ Q'.asIdeal) :
    ∃ fK ∈ (bcSupp F P C mc mci s).fins, ∃ wK ∈ fK.places,
      Risch.GC.K.PlaceIs (C.baseChange (NF P)) wK Q'.asIdeal := by
  haveI : FiniteDimensional ℚ (NF P) := inferInstance
  have hK : Algebra.IsAlgebraic ℚ (NF P) := Algebra.IsAlgebraic.of_finite ℚ (NF P)
  obtain ⟨hBK, -⟩ := basisFacts_bcC (K := NF P) C hB hBi
  have hspK := span_bcC (K := NF P) C hB
  exact listed_bcSupp_of F P S₀ C hn hB hBi s hs
    (place_complete_C hK S₀ (F P).toIrrCert C B mc hs.fin hs.span hBK hspK)
    (place_distinct_C hK S₀ (F P).toIrrCert C B mc hs.fin hs.span hBK hspK) g hcov Q' hQ'

end Risch.GC.C6a
