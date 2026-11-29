import Risch.G5.SheetInt
import Risch.G5.ValPi
import Risch.G5.Base.DivSheet
import Risch.G5.K.DivSheet
import Risch.K0.G5Compat
import Risch.K0.DivToK

/-!
# ADR 0038 P3c: a place in `A`'s disc divides the sheet-0 expansion

`div_on_sheet0`. With `Π = π(x_A + s)` (distinguished over `ℤ_p`: its roots are `α(θ) − x_A` for the
roots `θ` of `μ`, all in the open disc, and `deg μ = deg π` by `Risch.G5.K.natDegree_mu_leσ`), Weierstrass
division `S = Πᵏ q + r` of the sheet expansion `S`; at each root `θ`, evaluating `S` modulo
`(s − β_θ)ᵏ` (`evQ` into `𝕂⟦t⟧⧸(tᵏ)` at `β_θ + c_θ t`) gives the place's expansion of `z` modulo
`tᵏ`, which is `0` because `ord_v z ≥ k`; so `(X − β_θ)ᵏ ∣ r` for every `θ`, and `r = 0`.
-/

namespace Risch.G5

open Risch.GC Risch.GCInt Polynomial IsDedekindDomain CompPoly

section Internal

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- **P3c (the bridge: a place in `A`'s disc).** Let `fw` be a fibre of a checked support
(`fw ∈ s.fins`, `checkSupp … s = true`: ADR 0029's fibre check, so `π` is certified irreducible and
`π(α) ≡ 0 mod μ`; v3, re-review H-1), `w ∈ fw.places` a witness of `v`, passing `inDisc p x_A y_A`;
`Y₀` the sheet-0 branch (`Y₀(0) = y_A`, a `p`-unit); and `z ∈ R` with `p`-integral coordinates and
`ord_v z ≥ k`. Then `π̂(x_A + t)^{k·(deg μ / deg π)}` (`π̂ = π/lc π`) divides `z`'s sheet-0 expansion
in `ℤ_p⟦t⟧` (the factor `W` of step 3). The exponent `k·(deg μ/deg π)` is right only because
`inDisc` forces residue degree 1 over the fibre on sheet 0: two points of `v` over one root of `π`
would lie on different sheets (re-review H-1). Without the fibre hypothesis the statement is false
(`RevP3c.lean`: `π = x` for the place `(7, 1)` of `C_g5f`). -/
theorem div_on_sheet0_of (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ)
    (hf : superF C = some f) (gw : GoodW) (hp : goodRed5 p C.n f gw = true)
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hsupp : SuppFacts C B mc Bi mci s)
    (v : HeightOneSpectrum (OC C)) (fw : FibreW) (hfw : fw ∈ s.fins) (w : PlaceW) (hwf : w ∈ fw.places)
    (hw : PlaceIs C w v.asIdeal) (xA yA : ℚ) (hyA : pUnit p yA = true)
    (hdisc : inDisc p xA yA w = true)
    (Y₀ : PowerSeries ℚ_[p]) (hY : Y₀ ^ C.n = shiftQp p f xA)
    (hY0 : PowerSeries.constantCoeff Y₀ = (yA : ℚ_[p]))
    (b : Fin C.n → Polynomial ℚ) (hb : ∀ j i, pInt p ((b j).coeff i) = true)
    (z : FF C) (hz : InR C z b) (k : ℕ) (hk : Place.val C (.inl v) z ≤ WithZero.exp (-(k : ℤ))) :
    ∃ q : PowerSeries ℚ_[p], IntPS q ∧
      sheetExp xA Y₀ b = (PowerSeries.C ((fw.π.coeff fw.π.natDegree : ℚ_[p])⁻¹) * shiftQp p fw.π xA) ^
        (k * (w.μ.natDegree / fw.π.natDegree)) * q := by
  obtain ⟨q, hq, heq⟩ := Risch.G5.K.div_on_sheet0_ofσ (Risch.K0.G5C.Rp p) (Risch.K0.G5C.realizes_alg (p := p)) C f hf ⟨gw.s, gw.t⟩
    ((Risch.K0.G5C.goodRed5K_eq _ _ _).trans hp) B mc Bi mci (Risch.GC.K.WSupp.toK s) (suppFacts_toK C hsupp) v
    (Risch.GC.K.FibreW.toK fw) (List.mem_map_of_mem hfw) (Risch.GC.K.PlaceW.toK w)
    (List.mem_map_of_mem hwf) ((Risch.K0.Wrap.placeIs_iff C w _).2 hw) xA yA ((Risch.K0.G5C.pUnitK_eq _).trans hyA)
    ((Risch.K0.G5C.inDiscK_toK _ _ _).trans hdisc) Y₀
    (by have h : Y₀ ^ C.n = Risch.G5.K.shiftQpσ (algebraMap ℚ ℚ_[p]) f xA := by rw [Risch.K0.G5C.shiftQpσ_eq]; exact hY
        exact h)
    (by have h : PowerSeries.constantCoeff Y₀ = algebraMap ℚ ℚ_[p] yA := by rw [hY0, eq_ratCast]
        exact h) b
    (fun j i => (Risch.K0.G5C.pIntK_eq _).trans (hb j i)) z hz k (by rw [Risch.K0.Wrap.placeVal_eq]; exact hk)
  refine ⟨q, hq, ?_⟩
  have heq' : Risch.G5.K.sheetExpσ (algebraMap ℚ ℚ_[p]) xA Y₀ b =
      (PowerSeries.C (((algebraMap ℚ ℚ_[p]) (fw.π.coeff fw.π.natDegree))⁻¹) *
        Risch.G5.K.shiftQpσ (algebraMap ℚ ℚ_[p]) fw.π xA) ^ (k * (w.μ.natDegree / fw.π.natDegree)) * (show PowerSeries ℚ_[p] from q) := heq
  rw [Risch.K0.G5C.sheetExpσ_eq, Risch.K0.G5C.shiftQpσ_eq, eq_ratCast] at heq'
  exact heq'

theorem div_on_sheet0 (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ)
    (hf : superF C = some f) (gw : GoodW) (hp : goodRed5 p C.n f gw = true)
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hsupp : checkSupp C B mc Bi mci s = true)
    (v : HeightOneSpectrum (OC C)) (fw : FibreW) (hfw : fw ∈ s.fins) (w : PlaceW) (hwf : w ∈ fw.places)
    (hw : PlaceIs C w v.asIdeal) (xA yA : ℚ) (hyA : pUnit p yA = true)
    (hdisc : inDisc p xA yA w = true)
    (Y₀ : PowerSeries ℚ_[p]) (hY : Y₀ ^ C.n = shiftQp p f xA)
    (hY0 : PowerSeries.constantCoeff Y₀ = (yA : ℚ_[p]))
    (b : Fin C.n → Polynomial ℚ) (hb : ∀ j i, pInt p ((b j).coeff i) = true)
    (z : FF C) (hz : InR C z b) (k : ℕ) (hk : Place.val C (.inl v) z ≤ WithZero.exp (-(k : ℤ))) :
    ∃ q : PowerSeries ℚ_[p], IntPS q ∧
      sheetExp xA Y₀ b = (PowerSeries.C ((fw.π.coeff fw.π.natDegree : ℚ_[p])⁻¹) * shiftQp p fw.π xA) ^
        (k * (w.μ.natDegree / fw.π.natDegree)) * q := by
  classical
  exact div_on_sheet0_of (p := p) (hsupp := checkSupp_facts _ hsupp) (C := C) (f := f) (hf := hf) (gw := gw) (hp := hp) (B := B) (mc := mc) (Bi := Bi) (mci := mci) (s := s) (v := v) (fw := fw) (hfw := hfw) (w := w) (hwf := hwf) (hw := hw) (xA := xA) (yA := yA) (hyA := hyA) (hdisc := hdisc) (Y₀ := Y₀) (hY := hY) (hY0 := hY0) (b := b) (hb := hb) (z := z) (hz := hz) (k := k) (hk := hk)

end Internal

end Risch.G5
