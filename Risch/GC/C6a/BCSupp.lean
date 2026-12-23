import Risch.GC.C6a.BCBridge
import Risch.GC.C6a.B2Gen
import Risch.GK.BC.RatC6a
import Risch.GK.BC.ResDivStruct

/-!
# ADR 0065 C6a-3 (d), (e): `bcSupp`'s `SuppFacts` and coverage, given the local facts (§27.9; draft `4f4df082…`)

`suppFacts_bcSupp_of` and `listed_bcSupp_of`: the signed `suppFacts_bcSupp` (C6a-3-S6) and `listed_bcSupp`
(C6a-3-S7) with `CompleteBC` / `DistinctBC` as extra hypotheses. The signed statements follow once
`place_complete_C` / `place_distinct_C` supply them (with `hsp` from `span_eq_integralClosure`).
P8's `suppFacts_supportPK` over any checked ℚ-support `s`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

open Polynomial CompPoly Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P6 Risch.AlgC.M4.P8
open IsDedekindDomain Risch.NumField

open scoped Risch.GK.BC.RatInst

namespace Risch.GC.C6a

variable {W₀ : Type} [Inhabited W₀]

/-- **C6a-3-S6 given the local facts.** `SuppFacts` over `NF P` for any ℚ-support with `SuppFacts`, given the ℚ
checks of its own bases and `CompleteBC` / `DistinctBC`. -/
theorem suppFacts_bcSupp_of (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ)
    [Fact (Irreducible P.poly)] (S₀ : IrrCertSystem ℚ W₀) (C : Curve) [Fact (Irreducible C.toPolyK)]
    [Fact (Irreducible (C.baseChange (NF P)).toPolyK)] (hn : 2 ≤ C.n) {B Bi : OrderBasis} {mc mci : MaxCert}
    (hB : checkMax C B mc = true) (hBi : checkMaxAt C.atInf Bi mci = true)
    (s : Risch.GC.K.WSuppK ℚ W₀) (hs : Risch.GC.K.SuppFacts S₀ C B mc Bi mci s)
    (hc : CompleteBC S₀ (F P).toIrrCert C B) (hd : DistinctBC S₀ (F P).toIrrCert C B) :
    Risch.GC.K.SuppFacts (F P).toIrrCert (C.baseChange (NF P)) (OrderBasis.bc B) (MaxCert.bc mc)
      (OrderBasis.bc Bi) (MaxCert.bc mci) (bcSupp F P C mc mci s) :=
  Risch.GK.BC.suppFacts_bcSupp_of (Rat.castHom (NF P)) (F P) S₀ C hn
    (Risch.GK.BC.RatC6a.isAlgebraic_rat NF.isAlgebraic) hB hBi s hs
    ((Risch.GK.BC.RatC6a.completeBC_iff _ _ C B).1 hc) hd

/-- **C6a-3-S7 given the local facts.** Coverage over `NF P`: if every finite place of `C` containing `g` is named in
`s`, then every finite place of `C_K` containing `g` is named in `bcSupp s`. -/
theorem listed_bcSupp_of (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ)
    [Fact (Irreducible P.poly)] (S₀ : IrrCertSystem ℚ W₀) (C : Curve) [Fact (Irreducible C.toPolyK)]
    [Fact (Irreducible (C.baseChange (NF P)).toPolyK)] (hn : 2 ≤ C.n) {B Bi : OrderBasis} {mc mci : MaxCert}
    (hB : checkMax C B mc = true) (hBi : checkMaxAt C.atInf Bi mci = true)
    (s : Risch.GC.K.WSuppK ℚ W₀) (hs : Risch.GC.K.SuppFacts S₀ C B mc Bi mci s)
    (hc : CompleteBC S₀ (F P).toIrrCert C B) (hd : DistinctBC S₀ (F P).toIrrCert C B) (g : PQ)
    (hcov : ∀ v : HeightOneSpectrum (Risch.GC.OC C),
      algebraMap (Polynomial ℚ) (Risch.GC.OC C) (CPolynomial.toPoly g) ∈ v.asIdeal →
        ∃ fw ∈ s.fins, ∃ w ∈ fw.places, Risch.GC.K.PlaceIs C w v.asIdeal)
    (Q' : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange (NF P))))
    (hQ' : algebraMap (Polynomial (NF P)) (Risch.GC.K.OC (C.baseChange (NF P)))
      ((CPolynomial.toPoly g).map (algebraMap ℚ (NF P))) ∈ Q'.asIdeal) :
    ∃ fK ∈ (bcSupp F P C mc mci s).fins, ∃ wK ∈ fK.places,
      Risch.GC.K.PlaceIs (C.baseChange (NF P)) wK Q'.asIdeal := by
  have hr : (algebraMap ℚ (NF P)) = Rat.castHom (NF P) := RingHom.ext_rat _ _
  rw [hr] at hQ'
  exact Risch.GK.BC.listed_bcSupp_of (Rat.castHom (NF P)) (F P) S₀ C hn
    (Risch.GK.BC.RatC6a.isAlgebraic_rat NF.isAlgebraic) hB hBi s hs
    ((Risch.GK.BC.RatC6a.completeBC_iff _ _ C B).1 hc) hd g hcov Q' hQ'

end Risch.GC.C6a
