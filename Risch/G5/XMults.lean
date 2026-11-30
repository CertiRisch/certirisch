import Risch.G5.DivSheet
import Risch.GC.Div.G4b
import Risch.G5.K.XMults
import Risch.K0.G5Compat
import Risch.K0.DivToK

/-!
# ADR 0038 P4, part 1: `X = E − d·A` as a divisor

`wdivFun_xMults`: on a checked support, lowering `A`'s multiplicity by `d` (`xMults`) subtracts
`d·[v_A]` from the witnessed divisor (ADR 0029's `wdivFun_subA_fin` with `d` for `1`).
-/

namespace Risch.G5

open Risch.GC Polynomial IsDedekindDomain CompPoly

variable (C : Curve) [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert} {Bi : OrderBasis}
  {mci : MaxCert} {s : WSupp}

lemma checkMults_xMults {E : Mults} (hE : checkMults s E = true) (A : ℕ × ℕ) (d : ℤ) :
    checkMults s (xMults E A d) = true := by
  have := Risch.G5.K.checkMults_xMultsK (s := Risch.GC.K.WSupp.toK s)
    (by rw [Risch.GC.K.checkMults_toK]; exact hE) A d
  rwa [Risch.GC.K.checkMults_toK] at this

/-- **`wdivFun (E − d·A) = wdivFun E − d·[v_A]`.** -/
lemma wdivFun_xMults_of (hs : SuppFacts C B mc Bi mci s) {E : Mults} (hE : checkMults s E = true)
    (A : ℕ × ℕ) (hk : A.1 < s.fins.length) (hi : A.2 < s.fins[A.1].places.length) (d : ℤ)
    (v₀ : HeightOneSpectrum (OC C)) (hv₀ : PlaceIs C s.fins[A.1].places[A.2] v₀.asIdeal) (q : Place C) :
    wdivFun C s (xMults E A d) q = wdivFun C s E q - d * Finsupp.single (.inl v₀ : Place C) 1 q := by
  have hk' : A.1 < (Risch.GC.K.WSupp.toK s).fins.length := by simpa [Risch.GC.K.WSupp.toK] using hk
  have hi' : A.2 < (Risch.GC.K.WSupp.toK s).fins[A.1].places.length := by
    simpa [Risch.GC.K.WSupp.toK, Risch.GC.K.FibreW.toK] using hi
  have hw : (Risch.GC.K.WSupp.toK s).fins[A.1].places[A.2] =
      Risch.GC.K.PlaceW.toK s.fins[A.1].places[A.2] := by
    simp [Risch.GC.K.WSupp.toK, Risch.GC.K.FibreW.toK]
  have := Risch.G5.K.wdivFun_xMults_ofK C (suppFacts_toK C hs)
    (by rw [Risch.GC.K.checkMults_toK]; exact hE) A hk' hi' d v₀
    (by rw [hw]; exact (Risch.K0.Wrap.placeIs_iff C _ _).2 hv₀) q
  rw [Risch.K0.Wrap.wdivFun_eq, Risch.K0.Wrap.wdivFun_eq] at this
  exact this

lemma wdivFun_xMults (hs : checkSupp C B mc Bi mci s = true) {E : Mults} (hE : checkMults s E = true)
    (A : ℕ × ℕ) (hk : A.1 < s.fins.length) (hi : A.2 < s.fins[A.1].places.length) (d : ℤ)
    (v₀ : HeightOneSpectrum (OC C)) (hv₀ : PlaceIs C s.fins[A.1].places[A.2] v₀.asIdeal) (q : Place C) :
    wdivFun C s (xMults E A d) q = wdivFun C s E q - d * Finsupp.single (.inl v₀ : Place C) 1 q := by
  classical
  exact wdivFun_xMults_of (hs := checkSupp_facts _ hs) (E := E) (hE := hE) (A := A) (hk := hk) (hi := hi) (d := d) (v₀ := v₀) (hv₀ := hv₀) (q := q)

end Risch.G5
