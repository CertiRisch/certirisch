import Risch.G5.Kprime5
import Risch.G5.Run
import Risch.G5.RouteBDefs
import Risch.K0.G5Compat

/-!
# ADR 0038 G5-S3, S5, S6: soundness

* **S3** `checkK5_sound`: `prin_sound` gives `m·D′ = X + (a)` on `s′` (`D′` the padded `D`); if
  `k·D = (b)`, then `k·X = (bᵐ/aᵏ)`, contradicting S1 (`kprime5`) with `N = k`.
* **S5** `checkK5_checkTor5`: S3 and S4.
* **S6** `rischG5_sound`: S7 (`rischG5_src`), S3, S4.

Debt 21 S5: S3, S5 and S6 are proved from their generic versions (`Risch.G5.K`, K0-G3/G5/G6) at
`K = ℚ`, `S = irrQZ`, `D = degOnePrimeQ`, through `Risch.K0.G5Compat`'s conversions.
-/

namespace Risch.G5

open Risch.GC Risch.GCInt CompPoly IsDedekindDomain Polynomial

variable {C : Curve} [Fact (Irreducible C.toPolyK)]

lemma placeVal_mul (P : Place C) (a b : FF C) :
    Place.val C P (a * b) = Place.val C P a * Place.val C P b := by
  cases P with
  | inl v => exact map_mul (v.valuation (FF C)) a b
  | inr w => exact map_mul (vInf C w) a b

lemma placeVal_inv (P : Place C) (a : FF C) : Place.val C P a⁻¹ = (Place.val C P a)⁻¹ := by
  cases P with
  | inl v => exact map_inv₀ (v.valuation (FF C)) a
  | inr w => exact map_inv₀ (vInf C w) a

variable (inp : TorInput5) [Fact (Irreducible inp.C.toPolyK)]

open Risch.K0.G5C in
/-- **G5-S3 (soundness of the non-torsion certificate).** -/
theorem checkK5_sound_of (c : KCert5)
    (hs' : SuppFacts inp.C inp.B inp.mc inp.Bi inp.mci (extS (repS inp.s c.rep) c.ext))
    (h : checkK5Rest inp c = true) : PessTorsion inp.C inp.s inp.D := by
  have : Fact (Irreducible (TorInput5.toK inp).C.toPolyK) := ‹Fact (Irreducible inp.C.toPolyK)›
  have hs := Risch.GC.suppFacts_toK inp.C hs'
  rw [← extSK_toK, ← Risch.GC.K.repS_toK] at hs
  exact (pessTorsion_iff inp.C inp.s inp.D).1
    (Risch.G5.K.checkK5_sound_ofK Risch.GC.K.degOnePrimeQ (TorInput5.toK inp) (KCert5.toK c) hs
      (checkK5RestK_toK inp c h))

open Risch.K0.G5C in
theorem checkK5_sound (c : KCert5) (h : checkK5 inp c = true) : PessTorsion inp.C inp.s inp.D := by
  have : Fact (Irreducible (TorInput5.toK inp).C.toPolyK) := ‹Fact (Irreducible inp.C.toPolyK)›
  exact (pessTorsion_iff inp.C inp.s inp.D).1
    (Risch.G5.K.checkK5_soundK Risch.GC.K.irrQZ Risch.GC.K.degOnePrimeQ (TorInput5.toK inp) (KCert5.toK c)
      (checkK5_toK inp c h))

open Risch.K0.G5C in
/-- **G5-S5 (consistency).** The two certificates exclude each other on the same `D`. -/
theorem checkK5_checkTor5 (c : KCert5) (t : TCert5) :
    ¬ (checkK5 inp c = true ∧ checkTor5 inp t = true) := by
  have : Fact (Irreducible (TorInput5.toK inp).C.toPolyK) := ‹Fact (Irreducible inp.C.toPolyK)›
  rintro ⟨hc, ht⟩
  exact Risch.G5.K.checkK5_checkTor5K Risch.GC.K.irrQZ Risch.GC.K.degOnePrimeQ (TorInput5.toK inp) (KCert5.toK c)
    (TCert5.toK t) ⟨checkK5_toK inp c hc, (checkTor5K_toK inp t).trans ht⟩

open Risch.K0.G5C in
/-- **G5-S6 (the run's soundness).** Every answer holds, for every producer and all bounds. -/
theorem rischG5_sound (prod : Prod5) (b : Bounds5) : (rischG5 prod inp b).Holds inp := by
  have : Fact (Irreducible (TorInput5.toK inp).C.toPolyK) := ‹Fact (Irreducible inp.C.toPolyK)›
  have h := Risch.G5.K.rischG5_soundK Risch.GC.K.irrQZ Risch.GC.K.degOnePrimeQ (TorInput5.toK inp) (prodToK prod inp) b
  rw [rischG5K_toK] at h
  exact (holds_toK inp _).1 h

end Risch.G5
