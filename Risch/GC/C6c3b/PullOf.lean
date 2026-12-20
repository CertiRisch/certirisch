import Risch.GC.C6c3b.InfMain

/-!
# ADR 0065 C6c-3b E: S10's conclusion from the two cases (gate facts as hypotheses)

`redSuppC_pullback_of'`: S10's conclusion (the frozen text's, with the reduced support's certificate argument `mcx`
generic; S10 takes `mcx = mcs₀`), with every fact the gate gives as an explicit hypothesis: the union of
`redSuppC_pullback_fin'`'s and `redSuppC_pullback_inf'`'s. `D₀` from `wdiv_exists_of` on the reduced support; the
four-way case split on `Q'`/`Q`: finite/finite (`redSuppC_pullback_fin'`), infinite/infinite
(`redSuppC_pullback_inf'`), and the two mixed cases, vacuous by D1 (`not_val_inl_inr`, `not_val_inr_inl`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CompPoly Risch Risch.GC Risch.GC.C5c Polynomial IsDedekindDomain
open Risch.GC.C6c.Ord (redP0 redSuppC facZp intPlace intP RelMap0 irrZp)
open Risch.GC.C5c.OverK (redCurveK redDivK)
open Risch.AlgC (IrrCertSystem)

namespace Risch.GC.C6c3b

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
variable (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime]

/-- **S10's conclusion, the gate's facts as hypotheses.** -/
theorem redSuppC_pullback_of' {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) (S : IrrCertSystem K W) (C : Curve K)
    [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] {B Bi Bs : OrderBasis K}
    {mc mci mcs : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true)
    (hg : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (m : Mults) (hm : Risch.GC.K.checkMults s m = true)
    (hint : ∀ fw ∈ s.fins, intP R fw.π = true ∧ ∀ w ∈ fw.places, intPlace R w = true)
    (hintI : ∀ w ∈ s.inf.places, intPlace R w = true)
    {C0 : Curve (ZMod R.p)} [Fact (Irreducible C0.toPolyK)] [Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0)]
    {B0 Bi0 Bs0 : OrderBasis (ZMod R.p)} {mc0 mci0 mcs0 mcx : MaxCert (ZMod R.p)}
    (hC0 : Risch.GC.C6.redCK R C = some C0) (hB0 : Risch.GC.C6.redBK R B = some B0)
    (hmc0 : Risch.GC.C6.redMCK R mc = some mc0) (hBi0 : Risch.GC.C6.redBK R Bi = some Bi0)
    (hmci0 : Risch.GC.C6.redMCK R mci = some mci0)
    (hs0 : Risch.GC.K.SuppFacts (irrZp R.p) C0 B0 mc0 Bs0 mcs0 (redSuppC R C0.n mc0 mcx s m).1)
    (hm0 : Risch.GC.K.checkMults (redSuppC R C0.n mc0 mcx s m).1 (redSuppC R C0.n mc0 mcx s m).2 = true)
    (hirr : ∀ fw ∈ s.fins, ∀ πj ∈ facZp R.p (redP0 R fw.π), Irreducible (tp πj))
    (hcop : (s.fins.flatMap fun fw => facZp R.p (redP0 R fw.π)).Pairwise fun a b => IsCoprime (tp a) (tp b))
    [Fact (Irreducible (redCurveK R C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]
    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) :
    ∃ D0 : Risch.GC.K.Divisor C0,
      ⇑D0 = Risch.GC.K.wdivFun C0 (redSuppC R C0.n mc0 mcx s m).1 (redSuppC R C0.n mc0 mcx s m).2 ∧
      ∀ ιF : FF C0 →+* FF (redCurveK R C), RelMap0 (algebraMap (ZMod R.p) (Kbar R.p)) C0 (redCurveK R C) ιF →
        ∀ (Q' : Risch.GC.K.Place (redCurveK R C)) (Q : Risch.GC.K.Place C0),
          (∀ z, Risch.GC.K.Place.val _ Q' (ιF z) = Risch.GC.K.Place.val C0 Q z) →
          redDivK R C B Bi D Q' = D0 Q := by
  obtain ⟨D0, hD0⟩ := Risch.GC.K.wdiv_exists_of C0 B0 mc0 Bs0 mcs0 _ _ hs0 hm0
  refine ⟨D0, hD0, fun ιF hι Q' Q hv => ?_⟩
  rcases Q' with Q' | Q' <;> rcases Q with Q | Q
  · exact redSuppC_pullback_fin' R hR S C hA hg s hs m hm hint hC0 hB0 hmc0 hs0 hm0 hirr hcop D hD D0 hD0 ιF hι
      Q' Q hv
  · exact absurd hv (not_val_inl_inr R C0 _ ιF hι Q' Q)
  · exact absurd hv (not_val_inr_inl R C0 _ ιF hι Q' Q)
  · exact redSuppC_pullback_inf' R hR S C hA hg s hs m hm hint hintI hC0 hB0 hmc0 hBi0 hmci0 hs0 hm0 D hD D0 hD0
      ιF hι Q' Q hv

end Risch.GC.C6c3b
