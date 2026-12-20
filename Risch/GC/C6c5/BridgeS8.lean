import Risch.GC.C6c5.BridgeCore

/-!
# ADR 0065 C6c-5: S8′ `redSuppC_pullback_divBCK` and S6 `hred_ext'` (signed texts, draft v2)

Statements and docstrings verbatim from the signed draft v2 (`~/scratch/adr65/c6c/d5/v2/Draft.lean`, ADR 0065 §28.31,
namespace `Risch.GC.C6c.D5`, its `open`s). S8′ is proved from C6c-3b's S10 (`redSuppC_pullback`) at `comapF ι R′`
and the internal core P5 `Risch.GC.C6c5.redDiv_divBCK_eq`; the place `Q̄` of `redCurveK (R′∘ι) C` over `Q` comes
from `Q′` itself (`exists_over_of_eq`, the curves being equal, P1d) in place of the draft's P7 `exists_over_C0`
(departure: P7 is not stated). S6 is proved from S8′ as in the draft.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c.D5

open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Polynomial
open Risch.GC.K (DegOnePrime)
open Risch.GC.C5c.OverK (redCurveK redDivK)
open Risch.GC.C5c (Kbar)
open Risch.GC.C6c.Ord Risch.GC.C6c.Srch

section Bridge

variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K'] [CharZero K']
  {W : Type} [Inhabited W]

/-- (internal, unsigned; replaces the draft's P7) A place of `Cb′` over `Q` gives a place of `Cb = Cb′` over `Q`. -/
theorem exists_over_of_eq (p : ℕ) [Fact p.Prime] (C0 : Curve (ZMod p)) [Fact (Irreducible C0.toPolyK)]
    [Algebra.IsSeparable (RatFunc (ZMod p)) (FF C0)] (Cb Cb' : Curve (Kbar p)) (h : Cb = Cb')
    [Fact (Irreducible Cb.toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar p)) (FF Cb)]
    [Fact (Irreducible Cb'.toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar p)) (FF Cb')]
    (ιF : FF C0 →+* FF Cb') (hι : RelMap0 (algebraMap (ZMod p) (Kbar p)) C0 Cb' ιF)
    (Q' : Risch.GC.K.Place Cb') (Q : Risch.GC.K.Place C0)
    (hv : ∀ z, Risch.GC.K.Place.val _ Q' (ιF z) = Risch.GC.K.Place.val C0 Q z) :
    ∃ ιF0 : FF C0 →+* FF Cb, RelMap0 (algebraMap (ZMod p) (Kbar p)) C0 Cb ιF0 ∧
      ∃ Qb : Risch.GC.K.Place Cb, ∀ z, Risch.GC.K.Place.val _ Qb (ιF0 z) = Risch.GC.K.Place.val C0 Q z := by
  subst h
  exact ⟨ιF, hι, Q', hv⟩

/-- **C6c-5-S8′ `redSuppC_pullback_divBCK`** (signed; new in v2, replaces v1's S7 and S8). Behind the gate at
`R′ ∘ ι` on the run's support data (`S, s, hs, m, hm, hgate, hD`; the run holds all of them at `ordAtC`'s prime,
the gate through H1): C6c-3b's S10 conclusion for `divBCK D` at `R′`, with the reduced support computed at
`R′ ∘ ι` (the gate's), i.e. the reduction of `divBCK D` at `R′` is the pullback of the same `D₀` on `C₀`. Proved
from S10 at `comapF ι R′` and the internal P5, P7. -/
theorem redSuppC_pullback_divBCK (hK : Algebra.IsAlgebraic ℚ K) [FiniteDimensional ℚ K'] (ι : K →+* K')
    (R : DegOnePrime K') [Fact R.p.Prime] {σ : K' →+* ℚ_[R.p]} (hR : R.Realizes σ)
    (S : IrrCertSystem K W) (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]
    [Fact (Irreducible (CM.mapC ι C).toPolyK)] [Algebra.IsSeparable (RatFunc K') (FF (CM.mapC ι C))]
    {B Bi Bs : OrderBasis K} {mc mci mcs : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true)
    (s : Risch.GC.K.WSuppK K W) (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (hgate : redGateC (comapF ι R) C B mc Bi mci Bs mcs δ s m = true)
    {C0 : Curve (ZMod R.p)} {B0 Bi0 Bs0 : OrderBasis (ZMod R.p)} {mc0 mci0 mcs0 : MaxCert (ZMod R.p)}
    (hred : redAll (comapF ι R) C B mc Bi mci Bs mcs = some (C0, B0, mc0, Bi0, mci0, Bs0, mcs0))
    [Fact (Irreducible C0.toPolyK)] [Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0)]
    [Fact (Irreducible (redCurveK R (CM.mapC ι C)).toPolyK)]
    [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R (CM.mapC ι C)))]
    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) :
    ∃ D0 : Risch.GC.K.Divisor C0,
      ⇑D0 = Risch.GC.K.wdivFun C0 (redSuppC (comapF ι R) C0.n mc0 mcs0 s m).1
        (redSuppC (comapF ι R) C0.n mc0 mcs0 s m).2 ∧
      ∀ ιF : FF C0 →+* FF (redCurveK R (CM.mapC ι C)),
        RelMap0 (algebraMap (ZMod R.p) (Kbar R.p)) C0 (redCurveK R (CM.mapC ι C)) ιF →
        ∀ (Q' : Risch.GC.K.Place (redCurveK R (CM.mapC ι C))) (Q : Risch.GC.K.Place C0),
          (∀ z, Risch.GC.K.Place.val _ Q' (ιF z) = Risch.GC.K.Place.val C0 Q z) →
          redDivK R (CM.mapC ι C) (CM.mapB ι B) (CM.mapB ι Bi) (divBCK ι C (CM.mapC ι C) D) Q' = D0 Q := by
  have hR0 := comapF_realizes ι R σ hR
  obtain ⟨hC0, -⟩ := Risch.GC.C6c.Ord.redAll_eq_some (comapF ι R) hred
  obtain ⟨hpn, hgood, -⟩ := Risch.GC.C6c.Ord.gate_parts (comapF ι R) hgate hred
  -- the instances on both spellings of `p` (`(comapF ι R).p` is `R.p` by definition, not reducibly)
  obtain ⟨hirr0, hsep0, hirrb, hsepb⟩ := Risch.GC.C6c.Ord.redInst (comapF ι R) C B mc Bi mci δ C0 hC0 hgood hpn
  haveI : Fact (Irreducible (redCurveK (comapF ι R) C).toPolyK) := ⟨hirrb⟩
  haveI : Algebra.IsSeparable (RatFunc (Kbar (comapF ι R).p)) (FF (redCurveK (comapF ι R) C)) := hsepb
  haveI : Fact (Irreducible (show Curve (ZMod (comapF ι R).p) from C0).toPolyK) := ⟨hirr0⟩
  haveI : Algebra.IsSeparable (RatFunc (ZMod (comapF ι R).p)) (FF (show Curve (ZMod (comapF ι R).p) from C0)) :=
    hsep0
  obtain ⟨D0, hD0, hpb⟩ := Risch.GC.C6c.Ord.redSuppC_pullback (comapF ι R) S C hA s hs m hm (σ.comp ι) hR0 hgate
    hred D hD
  refine ⟨D0, hD0, fun ιF hι Q' Q hv => ?_⟩
  -- a place `Q̄` of the reduced curve at `R' ∘ ι` over `Q`: the two reduced curves are equal (P1d)
  haveI : Fact (Irreducible (show Curve (Kbar R.p) from redCurveK (comapF ι R) C).toPolyK) := ⟨hirrb⟩
  haveI : Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (show Curve (Kbar R.p) from redCurveK (comapF ι R) C)) :=
    hsepb
  obtain ⟨ιF0, hι0, Qb, hQb⟩ := exists_over_of_eq R.p C0 (redCurveK (comapF ι R) C) (redCurveK R (CM.mapC ι C))
    (Risch.GC.C6c5.redCurveK_comapF ι R C) ιF hι Q' Q hv
  rw [Risch.GC.C6c5.redDiv_divBCK_eq hK ι R hR S C hA s hs m hm hgate hC0 ιF0 hι0 ιF hι Q Qb Q' hQb hv D hD]
  exact hpb ιF0 hι0 Qb Q hQb

/-- **C6c-5-S6 `hred_ext'`** (signed; restated in v2). C6c-3b's S11 at `R′ ∘ ι`, carried to `K′` through S8′: a
passing order test at a prime where the gate passes gives `torsion_iff_red_C_ext`'s `hred` for `divBCK D`, `D` with
`⇑D = wdivFun s m`. Against v1's S6: `hgood` at `R′` dropped (the gate gives good reduction at `R′ ∘ ι`), `hN`
dropped (not needed), the separability instances added (inferable in characteristic 0; the `example` above).
Proved from S8′, `ordTestC_sound`, `exists_ffRed_of_eq`, `principal_baseChange`. -/
theorem hred_ext' (hK : Algebra.IsAlgebraic ℚ K) [FiniteDimensional ℚ K'] (ι : K →+* K')
    (S : IrrCertSystem K W) (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]
    {B Bi Bs : OrderBasis K} {mc mci mcs : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true)
    [Fact (Irreducible (CM.mapC ι C).toPolyK)] [Algebra.IsSeparable (RatFunc K') (FF (CM.mapC ι C))]
    (s : Risch.GC.K.WSuppK K W) (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true)
    (R : DegOnePrime K') [Fact R.p.Prime] (σ : K' →+* ℚ_[R.p]) (hR : R.Realizes σ)
    (hgate : redGateC (comapF ι R) C B mc Bi mci Bs mcs δ s m = true)
    [Fact (Irreducible (redCurveK R (CM.mapC ι C)).toPolyK)]
    [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R (CM.mapC ι C)))]
    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) (N : ℕ)
    (hT : ordTestC (comapF ι R) C B mc Bi mci Bs mcs δ s m N = true) :
    ∃ φ : FF (redCurveK R (CM.mapC ι C)),
      Risch.GC.K.PrincipalRel (redCurveK R (CM.mapC ι C))
        (N • redDivK R (CM.mapC ι C) (CM.mapB ι B) (CM.mapB ι Bi) (divBCK ι C (CM.mapC ι C) D)) 0 φ := by
  obtain ⟨C0, B0, mc0, Bi0, mci0, Bs0, mcs0, hred⟩ : ∃ (C0 : Curve (ZMod R.p)) (B0 : OrderBasis (ZMod R.p))
      (mc0 : MaxCert (ZMod R.p)) (Bi0 : OrderBasis (ZMod R.p)) (mci0 : MaxCert (ZMod R.p))
      (Bs0 : OrderBasis (ZMod R.p)) (mcs0 : MaxCert (ZMod R.p)),
      redAll (comapF ι R) C B mc Bi mci Bs mcs = some (C0, B0, mc0, Bi0, mci0, Bs0, mcs0) := by
    obtain ⟨⟨C0, B0, mc0, Bi0, mci0, Bs0, mcs0⟩, h⟩ :=
      Option.isSome_iff_exists.1 (Risch.GC.C6c.Ord.redAll_isSome_of_gate (comapF ι R) hgate)
    exact ⟨C0, B0, mc0, Bi0, mci0, Bs0, mcs0, h⟩
  obtain ⟨hpn, hgood, -⟩ := Risch.GC.C6c.Ord.gate_parts (comapF ι R) hgate hred
  obtain ⟨hC0, -⟩ := Risch.GC.C6c.Ord.redAll_eq_some (comapF ι R) hred
  obtain ⟨hirr, hsep, -, -⟩ := Risch.GC.C6c.Ord.redInst (comapF ι R) C B mc Bi mci δ C0 hC0 hgood hpn
  haveI : Fact (Irreducible C0.toPolyK) := ⟨hirr⟩
  haveI : Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0) := hsep
  haveI : Fact (Irreducible (show Curve (ZMod (comapF ι R).p) from C0).toPolyK) := ⟨hirr⟩
  haveI : Algebra.IsSeparable (RatFunc (ZMod (comapF ι R).p)) (FF (show Curve (ZMod (comapF ι R).p) from C0)) :=
    hsep
  obtain ⟨D0, hD0, hpull⟩ :=
    redSuppC_pullback_divBCK hK ι R hR S C hA s hs m hm hgate hred D hD
  obtain ⟨φ, hφ⟩ := Risch.GC.C6c.Ord.ordTestC_sound (comapF ι R) C B mc Bi mci Bs mcs δ s m hgate hred D0 hD0 N hT
  have hC0' : Risch.GC.C6.redCK R (CM.mapC ι C) = some C0 := by rw [← Risch.GC.C6c5.redCK_comapF]; exact hC0
  obtain ⟨ιF, hι, hover⟩ := Risch.GC.C6c.Ord.exists_ffRed_of_eq R.p C0 (redCurveK R (CM.mapC ι C))
    (Risch.GC.C6c.Ord.redCurveK_eq_mapC R hC0')
  refine ⟨ιF φ, Risch.GC.C6c.Ord.principal_baseChange C0 (redCurveK R (CM.mapC ι C)) ιF D0
    (redDivK R (CM.mapC ι C) (CM.mapB ι B) (CM.mapB ι Bi) (divBCK ι C (CM.mapC ι C) D)) (fun Q' => ?_) N φ hφ⟩
  obtain ⟨Q, hQ⟩ := hover Q'
  exact ⟨Q, hQ, hpull ιF hι Q' Q hQ⟩

end Bridge

end Risch.GC.C6c.D5
