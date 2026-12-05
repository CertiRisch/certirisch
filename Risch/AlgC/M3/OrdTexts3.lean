import Risch.AlgC.M3.OrdSound3

/-!
# ADR 0060 stage S5a: the restated `ordRedK_sound3` (§11q, signed off 2026-12-05; `HintInfK` as amended in §11s (b))

The K1 text of M2-S10sK on `ordRedK3`, with `hinf : HintInfK R C s`; proved from `ordRedK_sound3_core`
(`deg f ≥ 1` from `kumSqf`). Cyclic-specific (its rows at infinity are `pieceK`'s).
-/

section
namespace Risch.AlgC.M2
open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K Valued IsDedekindDomain
open Risch.AlgC.M3
/-- **M3-K1-ordRedK_sound v2 (S5).** On `ordRedK3`, with `HintInfK`. -/
theorem ordRedK_sound3 {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
    (hK : Algebra.IsAlgebraic ℚ K) (S : IrrCertSystem K W) (C : Curve K)
    [Fact (Irreducible C.toPolyK)]
    (C₀ : Curve) (hS : kumSqf C₀ = true) (hC : C = C₀.baseChange K)
    (f : Poly K) (hf : Risch.GC.K.superF C = some f)
    (gw : Risch.GC.K.GoodWK K) (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime]
    (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ) (hp5 : Risch.GC.K.goodRed5K R C.n f gw = true)
    (B : Risch.GC.OrderBasis K) (mc : Risch.GC.MaxCert K) (Bi : Risch.GC.OrderBasis K)
    (mci : Risch.GC.MaxCert K) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (hdeg : degWK s m = 0)
    (hint : HintK R s) (hinf : Risch.AlgC.M3.HintInfK R C s) (hsep : SepRedK R σ s f)
    (fuel N : ℕ) (hN : Risch.AlgC.M3.ordRedK3 R C s m fuel = some N)
    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) :
    1 ≤ N ∧ Risch.AlgC.M3.LinEqK3 C.n (Risch.G5.K.redPolyσ σ (CPolynomial.toPoly f))
      (N • Risch.AlgC.M3.redDivσ3 σ C f D) 0 :=
  ordRedK_sound3_core R hR C f hf (one_le_deg_of_kumSqf C₀ hS C hC f hf) gw hp5 B mc Bi mci s hs m hm hdeg hint
    hinf hsep fuel N hN D hD
end Risch.AlgC.M2
end
