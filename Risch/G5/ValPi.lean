import Risch.G5.Defs
import Risch.GC.Div.Bridge
import Risch.GC.Places.Ideal
import Risch.G5.K.ValPi
import Risch.K0.G5Compat
import Risch.K0.DivToK

/-!
# ADR 0038 P3e: `π`'s order at a listed place

At a place `v` witnessed by `w ∈ fw.places` of a checked support, `ord_v π̂_fw(x) = e_w`
(`val_piHat`). The expansion `ε` of `PlaceIs` has `ord ε(π) = e_w` (`X_pow_dvd_rho_pi`), and the
valuation bridge (`Bridge.intValuation_eq`) reads the order through `ε`. On a checked fibre `π` is
monic (`monic_of_checkIrrQZ`), so `π̂ = π`.
-/

namespace Risch.G5

open Risch.GC Risch.GCInt CompPoly IsDedekindDomain Polynomial

/-- On a checked fibre, `π` is monic: `piHat π = π`. -/
lemma piHat_of_monic (π : PQ) (hm : (CPolynomial.toPoly π).Monic) :
    piHat π = algebraMap ℚ[X] (RatFunc ℚ) (CPolynomial.toPoly π) :=
  Risch.G5.K.piHat_of_monicK π hm

theorem val_piHat (C : Curve) [Fact (Irreducible C.toPolyK)]
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hsupp : checkSupp C B mc Bi mci s = true) (fw : FibreW) (hfw : fw ∈ s.fins)
    (w : PlaceW) (hwf : w ∈ fw.places) (v : HeightOneSpectrum (OC C)) (hw : PlaceIs C w v.asIdeal) :
    Place.val C (.inl v) (algebraMap (RatFunc ℚ) (FF C) (piHat fw.π)) =
      WithZero.exp (-(w.e : ℤ)) := by
  have := Risch.G5.K.val_piHatK (S := Risch.GC.K.irrQZ) C B mc Bi mci (Risch.GC.K.WSupp.toK s)
    (by rw [← Risch.GC.K.checkSupp_toK]; exact hsupp) (Risch.GC.K.FibreW.toK fw) (List.mem_map_of_mem hfw)
    (Risch.GC.K.PlaceW.toK w) (List.mem_map_of_mem hwf) v ((Risch.K0.Wrap.placeIs_iff C w _).2 hw)
  rw [Risch.K0.Wrap.placeVal_eq] at this; exact this

end Risch.G5
