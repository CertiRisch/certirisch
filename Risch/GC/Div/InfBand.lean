import Risch.K0.DivToK
import Risch.GC.Div.InfLocal

/-!
# Divisors: the bands at infinity (ADR 0029, stage G3b)

At a place of `C.atInf` over `t`: power-basis elements and their numerator series (`eps_vecL_powB`,
`approx_numP`); the orders of `t^S` and of a unit polynomial (`orderTop_t_zpow`, `orderTop_unit`).
-/

namespace Risch.GC

open Polynomial CompPoly

local notation "ofPS" => HahnSeries.ofPowerSeries ℤ

/-- `orderTop` of an integer power, over a field. -/
lemma orderTop_zpow {K : Type} [Field K] {x : LaurentSeries K} {o : ℤ} (hx : x.orderTop = o) (S : ℤ) :
    (x ^ S).orderTop = ((o * S : ℤ) : WithTop ℤ) := by
  exact Risch.GC.K.orderTop_zpow hx S

section Place

variable {D : Curve} [Fact (Irreducible D.toPolyK)] {Bi : OrderBasis} {w : PlaceW}
  [Fact (Irreducible (CPolynomial.toPoly w.μ))] (hμm : (CPolynomial.toPoly w.μ).Monic)
  {ε : FF D →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion D w (RingEquiv.refl _) ε)

local notation "ιI" => algebraMap (Polynomial ℚ) (FF D)

/-- The numerator series of a power-basis element. -/
noncomputable def numP (a : List PQ) : PowerSeries (Kμ w.μ) :=
  ∑ i ∈ Finset.range D.n, rhoW w (CPolynomial.toPoly (lget a i)) * sigmaW hε (yOC D) ^ i

/-- **P1.** `ε` of a power-basis element is its numerator series. -/
lemma eps_vecL_powB (a : List PQ) : ε (vecL (powB D.n) D a) = ofPS (Kμ w.μ) (numP hε a) := by
  exact Risch.GC.K.eps_vecL_powB (Risch.K0.Wrap.isExp_toK hε) a

include hμm in
/-- **P2.** The computed numerator approximates it below the precision. -/
lemma approx_numP {T : ℕ} (hT : w.ys.length ≤ T) (a : List PQ) :
    Approx w.μ w.ys.length (w.elemSeries D (powB D.n) T a).1 (numP hε a) := by
  exact Risch.GC.K.approx_numP hμm (Risch.K0.Wrap.isExp_toK hε) hT a

variable (pc : PlaceCheck D Bi pX w)

include pc hε in
/-- **P3.** At a place over `t`: `ord t = e`. -/
lemma orderTop_t : (ε (xF D)).orderTop = ((w.e : ℤ) : WithTop ℤ) := by
  have pc' : Risch.GC.K.PlaceCheck Risch.GC.K.irrQZ D Bi Risch.GC.pXK (Risch.GC.K.PlaceW.toK w) :=
    Risch.K0.Wrap.placeCheck_toK pc
  have h := Risch.GC.K.orderTop_t (Bi := Bi) (Risch.K0.Wrap.isExp_toK hε) pc'
  exact h

include pc hε in
/-- **P3.** A polynomial with a nonzero constant term is a unit at a place over `t`. -/
lemma orderTop_unit (p : ℚ[X]) (hp : p.coeff 0 ≠ 0) : (ε (ιI p)).orderTop = ((0 : ℤ) : WithTop ℤ) := by
  exact Risch.GC.K.orderTop_unit (Risch.K0.Wrap.isExp_toK hε) (Risch.K0.Wrap.placeCheck_toK pc) p hp

end Place

section AtInf

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {Bi : OrderBasis} {w : PlaceW}
  [Fact (Irreducible (CPolynomial.toPoly w.μ))] (hμm : (CPolynomial.toPoly w.μ).Monic)
  {ε : FF C.atInf →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C.atInf w (RingEquiv.refl _) ε)
  (pc : PlaceCheck C.atInf Bi pX w)

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)
local notation "ιI" => algebraMap (Polynomial ℚ) (FF C.atInf)

include pc hε in
/-- The common denominator at infinity, `t^S · Q̃(t)`, has exact order `e·S`. -/
lemma orderTop_den (S : ℤ) (Qt : ℚ[X]) (hQ0 : Qt.coeff 0 ≠ 0) :
    (ε (xF C.atInf) ^ S * ε (ιI Qt)).orderTop = ((w.e * S : ℤ) : WithTop ℤ) := by
  exact Risch.GC.K.orderTop_den (Risch.K0.Wrap.isExp_toK hε) (Risch.K0.Wrap.placeCheck_toK pc) S Qt hQ0

end AtInf

/-! ## Shapes and nonvanishing -/

lemma toPoly_denAll_ne_zero {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}
    (hmax : BasisFacts C B mc) : CPolynomial.toPoly (denExcept B C.n C.n) ≠ 0 := by
  exact Risch.GC.K.toPoly_denAll_ne_zero (Risch.K0.Wrap.basisFacts_toK hmax)

/-- The reversal's constant term is the leading coefficient. -/
lemma coeff_zero_recip (Q : PQ) (hQ : CPolynomial.toPoly Q ≠ 0) :
    (CPolynomial.toPoly (recip Q Q.natDegree)).coeff 0 ≠ 0 := by
  k0wrap Risch.GC.K.coeff_zero_recip

lemma psiInf_eq (C : Curve) (S : ℤ) (As : List (List PQ)) (fw : FibreW) (ms : List ℤ) :
    psiInf C S As fw ms = As.map fun a => (fw.places.zip ms).flatMap fun wm =>
      (List.range wm.1.e).flatMap fun r : ℕ => resCoords wm.1.μ
        (iget (infBand C S wm.1 wm.2 a).2.1 ((infBand C S wm.1 wm.2 []).1 + (r : ℤ))) := by
  simp only [psiInf, infBand]
  congr 1; funext a; congr 1; funext wm
  rw [show (do let a ← List.range wm.1.e; pure (a : ℤ) : List ℤ) =
    List.flatMap (fun a : ℕ => [(a : ℤ)]) (List.range wm.1.e) from rfl, Risch.GC.K.flatMap_cast_int]

section LocalInf

variable (C : Curve) [Fact (Irreducible C.toPolyK)] (B : OrderBasis) (mc : MaxCert)

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)
local notation "ιI" => algebraMap (Polynomial ℚ) (FF C.atInf)

lemma phiInf_aeval_inv (q : ℚ[X]) : phiInf C (aeval (xF C)⁻¹ q) = ιI q := by
  rw [← Risch.K0.Wrap.phiInf_eq, ← Risch.K0.Wrap.aeval_conv]
  exact Risch.GC.K.phiInf_aeval_inv C q

end LocalInf

end Risch.GC
