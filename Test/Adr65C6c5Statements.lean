import Risch

/-!
# ADR 0065 C1's statements (draft, for sign-off), machine-checked against the repository

Each copy is the proposed text, proved by the repository lemma of the same name, plus
`type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as `Test/Adr25Statements.lean`). If a
repository statement drifts from its text, this file stops compiling. Negative control:
`scripts/test_adr65c6c5_statements.py`. Docstrings are not compared.
-/

universe u

open Lean Elab Command in
/-- Fail unless two constants have the same leading binders: count, kinds, and names (instance
binders' names excepted). -/
elab "#same_binders " a:ident b:ident : command => do
  let sig (id : Ident) : CommandElabM (List String) := do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let ci ← getConstInfo n
    let rec go (e : Expr) (acc : List String) : List String :=
      match e with
      | .forallE nm _ body bi =>
        let k := match bi with
          | .default => s!"({nm})" | .implicit => "{" ++ toString nm ++ "}"
          | .strictImplicit => s!"⦃{nm}⦄" | .instImplicit => "[inst]"
        go body (acc ++ [k])
      | _ => acc
    return go ci.type []
  let sa ← sig a
  let sb ← sig b
  unless sa == sb do
    throwError "binders differ:\n  {a}: {sa}\n  {b}: {sb}"


namespace Adr65Check

open Risch.GC CompPoly Risch.GC.R2

/-! C6c-3b's statements (S10, S11, S11c; moved from C6c-3, §28.23), the signed C6c-3 draft's texts as amended by
§28.27 (A) (the two-pair draft, d2p frozen-v1), with the draft's section variables. C6c-3b adds no definition a
pinned statement names; its helper `infExp_red_eq` (G1) is not a signed statement. -/
section C6c3b
open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Polynomial
open Risch.GC.K (DegOnePrime)
open Risch.GC.C5c.OverK (redCurveK redDivK)
open Risch.GC.C5c (Kbar)
open Risch.GC.C6c.Ord

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
variable (R : DegOnePrime K) [Fact R.p.Prime]

-- C6c-3-S10 (amended, §28.27 (A): the two-pair draft's text, d2p frozen-v1)
theorem redSuppC_pullback (S : IrrCertSystem K W) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    [Algebra.IsSeparable (RatFunc K) (FF C)] {B Bi Bs : OrderBasis K} {mc mci mcs : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (m : Mults) (hm : Risch.GC.K.checkMults s m = true)
    (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ) (hgate : redGateC R C B mc Bi mci Bs mcs δ s m = true)
    {C0 : Curve (ZMod R.p)} {B0 Bi0 Bs0 : OrderBasis (ZMod R.p)} {mc0 mci0 mcs0 : MaxCert (ZMod R.p)}
    (hred : redAll R C B mc Bi mci Bs mcs = some (C0, B0, mc0, Bi0, mci0, Bs0, mcs0))
    [Fact (Irreducible C0.toPolyK)] [Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0)]
    [Fact (Irreducible (redCurveK R C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]
    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) :
    ∃ D0 : Risch.GC.K.Divisor C0,
      ⇑D0 = Risch.GC.K.wdivFun C0 (redSuppC R C0.n mc0 mcs0 s m).1 (redSuppC R C0.n mc0 mcs0 s m).2 ∧
      ∀ ιF : FF C0 →+* FF (redCurveK R C), RelMap0 (algebraMap (ZMod R.p) (Kbar R.p)) C0 (redCurveK R C) ιF →
        ∀ (Q' : Risch.GC.K.Place (redCurveK R C)) (Q : Risch.GC.K.Place C0),
          (∀ z, Risch.GC.K.Place.val _ Q' (ιF z) = Risch.GC.K.Place.val C0 Q z) →
          redDivK R C B Bi D Q' = D0 Q := by
  exact _root_.Risch.GC.C6c.Ord.redSuppC_pullback R S C hA s hs m hm σ hR hgate hred D hD

example : type_of% @redSuppC_pullback = type_of% @_root_.Risch.GC.C6c.Ord.redSuppC_pullback := rfl
#same_binders redSuppC_pullback _root_.Risch.GC.C6c.Ord.redSuppC_pullback

-- C6c-3-S11 (amended, §28.27 (A): the two-pair draft's text, d2p frozen-v1)
theorem hred_of_ordTestC (S : IrrCertSystem K W) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    [Algebra.IsSeparable (RatFunc K) (FF C)] {B Bi Bs : OrderBasis K} {mc mci mcs : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (m : Mults) (hm : Risch.GC.K.checkMults s m = true)
    (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ) (hgate : redGateC R C B mc Bi mci Bs mcs δ s m = true)
    [Fact (Irreducible (redCurveK R C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]
    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m)
    (N : ℕ) (hN : 1 ≤ N) (hT : ordTestC R C B mc Bi mci Bs mcs δ s m N = true) :
    ∃ φ : FF (redCurveK R C), Risch.GC.K.PrincipalRel (redCurveK R C) (N • redDivK R C B Bi D) 0 φ := by
  exact _root_.Risch.GC.C6c.Ord.hred_of_ordTestC R S C hA s hs m hm σ hR hgate D hD N hN hT

example : type_of% @hred_of_ordTestC = type_of% @_root_.Risch.GC.C6c.Ord.hred_of_ordTestC := rfl
#same_binders hred_of_ordTestC _root_.Risch.GC.C6c.Ord.hred_of_ordTestC

-- C6c-3-S11c (amended, §28.27 (A): the two-pair draft's text, d2p frozen-v1)
theorem ordC_hred (S : IrrCertSystem K W) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    [Algebra.IsSeparable (RatFunc K) (FF C)] {B Bi Bs : OrderBasis K} {mc mci mcs : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (m : Mults) (hm : Risch.GC.K.checkMults s m = true)
    (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ) (hgate : redGateC R C B mc Bi mci Bs mcs δ s m = true)
    [Fact (Irreducible (redCurveK R C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]
    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) :
    ∃ φ : FF (redCurveK R C), Risch.GC.K.PrincipalRel (redCurveK R C)
      (ordC R C B mc Bi mci Bs mcs δ s m hgate • redDivK R C B Bi D) 0 φ := by
  exact _root_.Risch.GC.C6c.Ord.ordC_hred R S C hA s hs m hm σ hR hgate D hD

example : type_of% @ordC_hred = type_of% @_root_.Risch.GC.C6c.Ord.ordC_hred := rfl
#same_binders ordC_hred _root_.Risch.GC.C6c.Ord.ordC_hred

end C6c3b

/-! C6c-5's statements (ADR 0065; draft v2 signed off by the lead 2026-12-19, sha256 `2ec52bba8eb5b660…`,
`~/scratch/adr65/c6c/d5/v2/Draft.lean`): S1 `integrateMC1_holds`, S2 `integrateMC1_sound`, S3 `integrateMC1_refused`,
S4 `ordAtC_spec`, S5 `ordAtC_isSome`, S6 `hred_ext'`, S8′ `redSuppC_pullback_divBCK`, S9 `torsion_step`, S10a
`ratBranchC1_pair`, S10b `rbFactorC1_pair`, S11 `principal_dvd`, S12 `exists_algReal_C`, S13 `hbase_runK`, S14
`hbase_runQ`, with the draft's section variables and `open`s. In a namespace of their own. Not pinned: S7 (retired in
v2), the helpers H1–H3, H6 (proof terms, `theorem`s: a body names them only as proofs) and the internal, unsigned
P1–P7 (`redDiv_divBCK_eq`, the draft's `exists_over_C0`, …). -/
namespace C6c5
open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField Polynomial
open Risch.GC.K (DegOnePrime DegOnePrimeSystem degOnePrimeNF)
open Risch.GC.C5c.OverK (redCurveK redDivK)
open Risch.GC.C5c (Kbar genusC)
open Risch.GC.C6c.Ord Risch.GC.C6c.Srch
open Risch.GC.C6c Risch.GC.C6c.D5
open scoped Differential Risch

section Helpers

-- C6c-5 S13 (the signed draft v2's text, d5 v2 line 125)
theorem hbase_runK (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] (C : Curve)
    [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n) {B Bi : OrderBasis} {mc mci : MaxCert}
    {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true)
    (hf : C6a.checkFlat (fibFacNF (P := P) C (xASearch (P := P) C hn hl hA))
      (C6a.flattenNF (fibFacNF (P := P) C (xASearch (P := P) C hn hl hA))) = true) :
    haveI := (C6a.checkFlat_sound _ _ hf).1
    baseCheckC (CM.mapC (embOf _ _ hf) (C.baseChange (NF P))) (CM.mapB (embOf _ _ hf) (OrderBasis.bc B))
      (CM.mapMC (embOf _ _ hf) (MaxCert.bc mc)) δ ((xASearch (P := P) C hn hl hA : ℕ) : NF (C6a.flatField _))
      (NF.ofCPoly (C6a.flattenNF (fibFacNF (P := P) C (xASearch (P := P) C hn hl hA))).α)
      (aOfY (CM.mapC (embOf _ _ hf) (C.baseChange (NF P))) (CM.mapB (embOf _ _ hf) (OrderBasis.bc B))
        ((xASearch (P := P) C hn hl hA : ℕ) : NF (C6a.flatField _))
        (NF.ofCPoly (C6a.flattenNF (fibFacNF (P := P) C (xASearch (P := P) C hn hl hA))).α)) = true := by
  exact _root_.Risch.GC.C6c.D5.hbase_runK P C hn hl hA hf

example : type_of% @hbase_runK = type_of% @_root_.Risch.GC.C6c.D5.hbase_runK := rfl
#same_binders hbase_runK _root_.Risch.GC.C6c.D5.hbase_runK

-- C6c-5 S14 (the signed draft v2's text, d5 v2 line 143)
theorem hbase_runQ (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] (C : Curve)
    [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n) {B Bi : OrderBasis} {mc mci : MaxCert}
    {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true)
    (hf : C6a.checkFlat (fibFacNF (P := P) C (xASearch (P := P) C hn hl hA))
      (C6a.flattenNF (fibFacNF (P := P) C (xASearch (P := P) C hn hl hA))) = true) :
    haveI := (C6a.checkFlat_sound _ _ hf).1
    baseCheckC (CM.mapC ((embOf _ _ hf).comp (algebraMap ℚ (NF P))) C)
      (CM.mapB ((embOf _ _ hf).comp (algebraMap ℚ (NF P))) B)
      (CM.mapMC ((embOf _ _ hf).comp (algebraMap ℚ (NF P))) mc) δ
      ((xASearch (P := P) C hn hl hA : ℕ) : NF (C6a.flatField _))
      (NF.ofCPoly (C6a.flattenNF (fibFacNF (P := P) C (xASearch (P := P) C hn hl hA))).α)
      (aOfY (CM.mapC ((embOf _ _ hf).comp (algebraMap ℚ (NF P))) C)
        (CM.mapB ((embOf _ _ hf).comp (algebraMap ℚ (NF P))) B)
        ((xASearch (P := P) C hn hl hA : ℕ) : NF (C6a.flatField _))
        (NF.ofCPoly (C6a.flattenNF (fibFacNF (P := P) C (xASearch (P := P) C hn hl hA))).α)) = true := by
  exact _root_.Risch.GC.C6c.D5.hbase_runQ P C hn hl hA hf

example : type_of% @hbase_runQ = type_of% @_root_.Risch.GC.C6c.D5.hbase_runQ := rfl
#same_binders hbase_runQ _root_.Risch.GC.C6c.D5.hbase_runQ

end Helpers

section Ord
variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K'] [CharZero K']
  {W : Type} [Inhabited W]

-- C6c-5 S4 (the signed draft v2's text, d5 v2 line 217)
theorem ordAtC_spec (D' : DegOnePrimeSystem K') (ι : K →+* K') (S : IrrCertSystem K W) (C : Curve K)
    [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CM.mapC ι C).toPolyK)]
    {B Bi Bs : OrderBasis K} {mc mci mcs : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true)
    (s : Risch.GC.K.WSuppK K W) (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (xA yA : K') (a : List K')
    (hbase : baseCheckC (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a = true) (m : Mults) (N : ℕ)
    (h : ordAtC D' ι S C hA s hs xA yA a hbase m = some N) :
    1 ≤ N ∧ Risch.GC.K.checkMults s m = true ∧ degWK s m = 0 ∧
      ∃ b : ℕ, primeTestC D' 1 ι C B mc Bi mci Bs mcs δ s m xA yA a b = true ∧
        (haveI : Fact (D'.find b 1).p.Prime := ⟨D'.prime b 1⟩
         ordTestC (comapF ι (D'.find b 1)) C B mc Bi mci Bs mcs δ s m N = true) := by
  exact _root_.Risch.GC.C6c.D5.ordAtC_spec D' ι S C hA s hs xA yA a hbase m N h

example : type_of% @ordAtC_spec = type_of% @_root_.Risch.GC.C6c.D5.ordAtC_spec := rfl
#same_binders ordAtC_spec _root_.Risch.GC.C6c.D5.ordAtC_spec

-- C6c-5 S5 (the signed draft v2's text, d5 v2 line 231)
theorem ordAtC_isSome (D' : DegOnePrimeSystem K') (ι : K →+* K') (S : IrrCertSystem K W) (C : Curve K)
    [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CM.mapC ι C).toPolyK)]
    {B Bi Bs : OrderBasis K} {mc mci mcs : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true)
    (s : Risch.GC.K.WSuppK K W) (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (xA yA : K') (a : List K')
    (hbase : baseCheckC (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a = true) (m : Mults)
    (hBs : Risch.GC.checkMaxAt C.atInf Bs mcs = true) (hm : Risch.GC.K.checkMults s m = true)
    (hdeg : degWK s m = 0) (hone : mc.one.length ≤ C.n) :
    (ordAtC D' ι S C hA s hs xA yA a hbase m).isSome = true := by
  exact _root_.Risch.GC.C6c.D5.ordAtC_isSome D' ι S C hA s hs xA yA a hbase m hBs hm hdeg hone

example : type_of% @ordAtC_isSome = type_of% @_root_.Risch.GC.C6c.D5.ordAtC_isSome := rfl
#same_binders ordAtC_isSome _root_.Risch.GC.C6c.D5.ordAtC_isSome

end Ord

section Bridge
open Risch.GC.C5c.OverK (redPlaceK redK IntP)
open Risch.GC.C5c (xInf eInf divOf)
variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K'] [CharZero K']
  {W : Type} [Inhabited W]

-- C6c-5 S8′ (the signed draft v2's text, d5 v2 line 441)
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
  exact _root_.Risch.GC.C6c.D5.redSuppC_pullback_divBCK hK ι R hR S C hA s hs m hm hgate hred D hD

example : type_of% @redSuppC_pullback_divBCK = type_of% @_root_.Risch.GC.C6c.D5.redSuppC_pullback_divBCK := rfl
#same_binders redSuppC_pullback_divBCK _root_.Risch.GC.C6c.D5.redSuppC_pullback_divBCK

-- C6c-5 S6 (the signed draft v2's text, d5 v2 line 487)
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
  exact _root_.Risch.GC.C6c.D5.hred_ext' hK ι S C hA s hs m hm R σ hR hgate D hD N hT

example : type_of% @hred_ext' = type_of% @_root_.Risch.GC.C6c.D5.hred_ext' := rfl
#same_binders hred_ext' _root_.Risch.GC.C6c.D5.hred_ext'

-- C6c-5 S11 (the signed draft v2's text, d5 v2 line 530)
theorem principal_dvd {F : Type} [Field F] [DecidableEq F] [PerfectField F] (C : Curve F)
    [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc F) (FF C)] (D : Risch.GC.K.Divisor C)
    {N₀ N : ℕ} (hdvd : N₀ ∣ N) (h : ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N₀ • D) 0 φ) :
    ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • D) 0 φ := by
  exact _root_.Risch.GC.C6c.D5.principal_dvd C D hdvd h

example : type_of% @principal_dvd = type_of% @_root_.Risch.GC.C6c.D5.principal_dvd := rfl
#same_binders principal_dvd _root_.Risch.GC.C6c.D5.principal_dvd

end Bridge

section Pair

-- C6c-5 S10a (the signed draft v2's text, d5 v2 line 693)
theorem ratBranchC1_pair (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert)
    (δ : List ℤ) (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (m : ℕ) (s : Risch.GC.K.WSuppK ℚ (IrrCert × Option ZCert)) (Δ : Mults)
    (hr : C4.resDivC inp.C B mc (remC inp B mc) = some (m, s, Δ)) (hdeg : degWK s (divMults (scaleOf Δ) Δ) = 0)
    (Bs : OrderBasis) (mcs : MaxCert) (hf : R2.finite inp.C.atInf = some (Bs, mcs))
    (hcs : Risch.GC.K.checkSuppK C4.S inp.C B mc Bs mcs s = false) :
    ratBranchC1 inp B mc Bi mci δ hA hn hl = .refused .outOfScope := by
  exact _root_.Risch.GC.C6c.D5.ratBranchC1_pair inp B mc Bi mci δ hA hn hl m s Δ hr hdeg Bs mcs hf hcs

example : type_of% @ratBranchC1_pair = type_of% @_root_.Risch.GC.C6c.D5.ratBranchC1_pair := rfl
#same_binders ratBranchC1_pair _root_.Risch.GC.C6c.D5.ratBranchC1_pair

-- C6c-5 S10b (the signed draft v2's text, d5 v2 line 707)
theorem rbFactorC1_pair (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert)
    (δ : List ℤ) (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) (i : ℕ)
    (hi : i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length)
    (h2 : 2 ≤ ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree)
    [Fact (Irreducible (C6a.resFieldC inp.C B mc (remC inp B mc) i).poly)]
    (m N : ℕ) (gs : List ℕ) (us : List AElt)
    (h : rbFactorC1 inp B mc Bi mci δ hA hn hl hd i hi h2 = .ok m N gs us) :
    ∃ Bs mcs, R2.finite inp.C.atInf = some (Bs, mcs) ∧
      ∃ (s : Risch.GC.K.WSuppK (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)) Unit) (mDs : List Mults),
        C6a.resDivCK inp.C B mc (remC inp B mc) i = some (m, s, mDs) ∧
        ∀ k < mDs.length, ∃ (Kp : Type) (_ : Field Kp) (_ : DecidableEq Kp) (_ : CharZero Kp)
            (ι : NF (C6a.resFieldC inp.C B mc (remC inp B mc) i) →+* Kp) (R : DegOnePrime Kp) (_ : Fact R.p.Prime),
            redGateC (comapF ι R) (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)))
              (OrderBasis.bc B) (MaxCert.bc mc) (OrderBasis.bc Bi) (MaxCert.bc mci) (OrderBasis.bc Bs)
              (MaxCert.bc mcs) δ s (divMults (scaleOf (mDs.getD k default)) (mDs.getD k default)) = true ∧
            ordTestC (comapF ι R) (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)))
              (OrderBasis.bc B) (MaxCert.bc mc) (OrderBasis.bc Bi) (MaxCert.bc mci) (OrderBasis.bc Bs)
              (MaxCert.bc mcs) δ s (divMults (scaleOf (mDs.getD k default)) (mDs.getD k default))
              N = true := by
  exact _root_.Risch.GC.C6c.D5.rbFactorC1_pair inp B mc Bi mci δ hA hn hl hd i hi h2 m N gs us h

example : type_of% @rbFactorC1_pair = type_of% @_root_.Risch.GC.C6c.D5.rbFactorC1_pair := rfl
#same_binders rbFactorC1_pair _root_.Risch.GC.C6c.D5.rbFactorC1_pair

end Pair

section Run
variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]
  [CharZero L]

-- C6c-5 S9 (the signed draft v2's text, d5 v2 line 739)
theorem torsion_step {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K'] [CharZero K']
    {W : Type} [Inhabited W] (hK : Algebra.IsAlgebraic ℚ K) [FiniteDimensional ℚ K']
    (D' : DegOnePrimeSystem K') (ι : K →+* K') (S : IrrCertSystem K W) (C : Curve K)
    [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CM.mapC ι C).toPolyK)] (hn : 2 ≤ C.n)
    (hl : C.low.length = C.n) {B Bi Bs : OrderBasis K} {mc mci mcs : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (xA yA : K') (a : List K')
    (hbase : baseCheckC (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a = true) (m : Mults)
    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m)
    (htor : ∃ k : ℕ, 1 ≤ k ∧ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (k • D) 0 φ)
    (N₀ N : ℕ) (h : ordAtC D' ι S C hA s hs xA yA a hbase m = some N₀) (hdvd : N₀ ∣ N) :
    ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • D) 0 φ := by
  exact _root_.Risch.GC.C6c.D5.torsion_step hK D' ι S C hn hl hA s hs xA yA a hbase m D hD htor N₀ N h hdvd

example : type_of% @torsion_step = type_of% @_root_.Risch.GC.C6c.D5.torsion_step := rfl
#same_binders torsion_step _root_.Risch.GC.C6c.D5.torsion_step

-- C6c-5 S12 (the signed draft v2's text, d5 v2 line 756)
theorem exists_algReal_C {inp : AlgInput} (hS : SC inp) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra (AlgebraicClosure ℚ) L) (_ : CharZero L),
      Nonempty (AlgReal inp (AlgebraicClosure ℚ) L) := by
  exact _root_.Risch.GC.C6c.D5.exists_algReal_C hS

example : type_of% @exists_algReal_C = type_of% @_root_.Risch.GC.C6c.D5.exists_algReal_C := rfl
#same_binders exists_algReal_C _root_.Risch.GC.C6c.D5.exists_algReal_C

-- C6c-5 S1 (the signed draft v2's text, d5 v2 line 762)
theorem integrateMC1_holds (inp : AlgInput) (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (a : AlgAntider2)
    (h : integrateMC1 inp = .integral a) : (AlgResult2.integral a : AlgResult2 inp).Holds R := by
  exact _root_.Risch.GC.C6c.D5.integrateMC1_holds inp Ck L R a h

example : type_of% @integrateMC1_holds = type_of% @_root_.Risch.GC.C6c.D5.integrateMC1_holds := rfl
#same_binders integrateMC1_holds _root_.Risch.GC.C6c.D5.integrateMC1_holds

-- C6c-5 S2 (the signed draft v2's text, d5 v2 line 770)
theorem integrateMC1_sound (inp : AlgInput) (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) : (integrateMC1 inp).Holds R := by
  exact _root_.Risch.GC.C6c.D5.integrateMC1_sound inp Ck L R

example : type_of% @integrateMC1_sound = type_of% @_root_.Risch.GC.C6c.D5.integrateMC1_sound := rfl
#same_binders integrateMC1_sound _root_.Risch.GC.C6c.D5.integrateMC1_sound

-- C6c-5 S3 (the signed draft v2's text, d5 v2 line 777)
theorem integrateMC1_refused (inp : AlgInput) (why : AlgRefuse) (h : integrateMC1 inp = .refused why) :
    why.Meaning (fun inp => SC inp ∧ genusMC inp ≠ 0) inp := by
  exact _root_.Risch.GC.C6c.D5.integrateMC1_refused inp why h

example : type_of% @integrateMC1_refused = type_of% @_root_.Risch.GC.C6c.D5.integrateMC1_refused := rfl
#same_binders integrateMC1_refused _root_.Risch.GC.C6c.D5.integrateMC1_refused

end Run


end C6c5

/-! C6c-5's definitions, as body pins (`rfl` against the signed draft v2's bodies, verbatim; the body-pinning rule,
§18.17): D1 `ordAtC`, D2 `rbFactorC1`, D3 `ratBranchC1`, D4 `rbAtC1`/`rbBranchC1`, D5 `integrateMC1`, and the `ℚ(i)`
parameters D3 names, H5 `piQi` and H5b `Qi`. These bodies fix which pair at infinity the run passes to the gate: the
run's `R2.finite C.atInf` pair (§28.27). H5c `Qi_irr` is a `Prop`-valued instance (`Fact`): its body is a proof
(the draft's `native_decide`, a kernel proof in `Risch/`, rule 3), irrelevant by proof irrelevance, so its type is
pinned instead. Not here: definitions of other trust bases (`primeSearchC`, `ordC`, `ordTestC`, `redGateC`,
`primeTestC`, `comapF`, `baseCheckC`, `aOfY`, `xASearch`, `fibFacNF`, `embOf`, `resDivCK`, `resDivC`, `prinOfC`,
`liftSuppC`, `precNC`, `aeltOfBK`, `logBlocksC0`, `residueFreeC`, `divBCK`, `redSuppC`, `redAll`, `genusMC`, `SC`,
`AlgReal`, `nfParams`, `degOnePrimeNF`, …), and the internal `onesOf` (no pinned statement or body names it). -/
section C6c5Body
open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField Polynomial
open Risch.GC.K (DegOnePrime DegOnePrimeSystem degOnePrimeNF)
open Risch.GC.C5c.OverK (redCurveK redDivK)
open Risch.GC.C5c (Kbar genusC)
open Risch.GC.C6c.Ord Risch.GC.C6c.Srch
open Risch.GC.C6c Risch.GC.C6c.D5
open scoped Differential Risch

-- H5 `piQi` (the signed draft v2's body, d5 v2 line 161)
example : @_root_.Risch.GC.C6c.D5.piQi = ((CompPoly.CPolynomial.X ^ 2 + 1 : PQ)) := rfl

-- H5b `Qi` (the signed draft v2's body, d5 v2 line 167)
example : @_root_.Risch.GC.C6c.D5.Qi = ((nfParams piQi piQi_deg) : CompPoly.Extension.ExtensionParams ℚ) := rfl

-- H5c `Qi_irr` (a `Prop`-valued instance: its type, d5 v2 line 170)
example : type_of% @_root_.Risch.GC.C6c.D5.Qi_irr = Fact (Irreducible Qi.poly) := rfl

-- D1 `ordAtC` (the signed draft v2's body, d5 v2 line 194; `primeSearchC_spec` qualified: `Adr65Check` has C5's)
example : @_root_.Risch.GC.C6c.D5.ordAtC = fun {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K']
    [DecidableEq K'] [CharZero K'] {W : Type} [Inhabited W] (D' : DegOnePrimeSystem K') (ι : K →+* K')
    (S : IrrCertSystem K W) (C : Curve K) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CM.mapC ι C).toPolyK)]
    {B Bi Bs : OrderBasis K} {mc mci mcs : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true)
    (s : Risch.GC.K.WSuppK K W) (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (xA yA : K') (a : List K')
    (hbase : baseCheckC (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a = true) (m : Mults) =>
  ((if hBs : Risch.GC.checkMaxAt C.atInf Bs mcs = true then
    if hm : Risch.GC.K.checkMults s m = true then
      if hdeg : degWK s m = 0 then
        if hone : mc.one.length ≤ C.n then
          haveI : Fact (D'.find (primeSearchC D' 1 ι S C hA s hs hBs m hm hdeg hone xA yA a hbase) 1).p.Prime :=
            ⟨D'.prime _ 1⟩
          some (ordC (comapF ι (D'.find (primeSearchC D' 1 ι S C hA s hs hBs m hm hdeg hone xA yA a hbase) 1))
            C B mc Bi mci Bs mcs δ s m
            (gate_of_primeTestC D' 1 ι C B mc Bi mci Bs mcs δ s m xA yA a _
              (_root_.Risch.GC.C6c.Srch.primeSearchC_spec D' 1 ι S C hA s hs hBs m hm hdeg hone xA yA a hbase).1))
        else none
      else none
    else none
  else none) :
    Option ℕ) := rfl

-- D2 `rbFactorC1` (the signed draft v2's body, d5 v2 line 542)
set_option linter.unusedVariables false in
example : @_root_.Risch.GC.C6c.D5.rbFactorC1 = fun (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis)
    (mci : MaxCert) (δ : List ℤ) (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) (i : ℕ)
    (hi : i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length)
    (h2 : 2 ≤ ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree)
    [Fact (Irreducible (C6a.resFieldC inp.C B mc (remC inp B mc) i).poly)] =>
  ((haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_accept hA⟩
  let P := C6a.resFieldC inp.C B mc (remC inp B mc) i
  haveI : Fact (Irreducible (inp.C.baseChange (NF P)).toPolyK) := ⟨irreducible_bc_of_accept P hA⟩
  let CK := inp.C.baseChange (NF P)
  let BK : OrderBasis (NF P) := OrderBasis.bc B
  let mcK : MaxCert (NF P) := MaxCert.bc mc
  let BiK : OrderBasis (NF P) := OrderBasis.bc Bi
  match hr : C6a.resDivCK inp.C B mc (remC inp B mc) i with
  | none => .noOrder
  | some (m, s, mDs) =>
    let ds : List (ℕ × Mults) := mDs.map fun Δ => (scaleOf Δ, divMults (scaleOf Δ) Δ)
    if ds.any (fun gd => degWK s gd.2 != 0) then .notPrin
    else
      match hf : R2.finite inp.C.atInf with
      | none => .noOrder
      | some (Bs, mcs) =>
        let x := xASearch (P := P) inp.C hn hl hA
        let q := fibFacNF (P := P) inp.C (x : ℚ)
        if hfl : C6a.checkFlat q (C6a.flattenNF q) = true then
          haveI := (C6a.checkFlat_sound q (C6a.flattenNF q) hfl).1
          let ι := embOf q (C6a.flattenNF q) hfl
          haveI : Fact (Irreducible (CM.mapC ι CK).toPolyK) := ⟨irr_mapC_bc_of_accept P ι hA⟩
          let xA : NF (C6a.flatField (C6a.flattenNF q)) := ((x : ℕ) : NF _)
          let yA : NF (C6a.flatField (C6a.flattenNF q)) := NF.ofCPoly (C6a.flattenNF q).α
          let a := aOfY (CM.mapC ι CK) (CM.mapB ι BK) xA yA
          if hbase : baseCheckC (CM.mapC ι CK) (CM.mapB ι BK) (CM.mapMC ι mcK) δ xA yA a = true then
          let Nks := ds.map fun gd =>
            ordAtC (degOnePrimeNF (C6a.flatField (C6a.flattenNF q))) ι (C4.F P).toIrrCert CK
              (checkAccept_runK P hA) s (suppFacts_runK hA hn hl hd i hi h2 hr hf) xA yA a hbase gd.2
          if Nks.all Option.isSome then
            let N := (Nks.map (·.getD 1)).foldl Nat.lcm 1
            let s' := liftSuppC CK s
              ((ds.map fun gd => precNC CK BK BiK δ s (Risch.AlgC.M1.Mults.smul (N : ℤ) gd.2)).foldl max 0)
            let us := ds.map fun gd =>
              (prinOfC CK BK mcK BiK δ s' (Risch.AlgC.M1.Mults.smul (N : ℤ) gd.2)).map fun pc =>
                aeltOfBK inp.C.n BK pc.u (piPow (s'.fins.map (·.π)) pc.aexp)
            if us.all Option.isSome then .ok m N (ds.map (·.1)) (us.map (·.getD default)) else .notPrin
          else .noOrder
          else .noOrder
        else .noOrder) :
    RBOut) := rfl

-- D4a `rbAtC1` (the signed draft v2's body, d5 v2 line 589)
example : @_root_.Risch.GC.C6c.D5.rbAtC1 = fun (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis)
    (mci : MaxCert) (δ : List ℤ) (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) (i : ℕ) =>
  ((let Rs := C6a.resFactorsC inp.C B mc (remC inp B mc)
  if hi : i < Rs.length then
    if hc : 2 ≤ (Rs.getD i 0).natDegree ∧ checkIrrZ (Rs.getD i 0) (zcertOf (Rs.getD i 0)) = true then
      haveI := factResFieldC inp.C B mc (remC inp B mc) i hc.1 hc.2
      rbFactorC1 inp B mc Bi mci δ hA hn hl hd i hi hc.1
    else if (Rs.getD i 0).natDegree ≤ 1 then .ok 1 1 [] [] else .noOrder
  else .noOrder) :
    RBOut) := rfl

-- D4b `rbBranchC1` (the signed draft v2's body, d5 v2 line 601)
example : @_root_.Risch.GC.C6c.D5.rbBranchC1 = fun (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis)
    (mci : MaxCert) (δ : List ℤ) (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) =>
  ((let Rs := C6a.resFactorsC inp.C B mc (remC inp B mc)
  match psiOf C4.F Rs with
  | none => .refused .outOfScope
  | some cs =>
    let outs := (List.range Rs.length).map (rbAtC1 inp B mc Bi mci δ hA hn hl hd)
    if outs.any RBOut.isNoOrder then .refused .outOfScope
    else if outs.any RBOut.isNotPrin then .notElementary
    else
      let lb := logBlocksC0 Rs cs (outs.map RBOut.mOf) (outs.map RBOut.NOf) (outs.map RBOut.gsOf)
        (outs.map RBOut.usOf)
      match residueFreeC (M1.remIn inp (bReduce (M4.P8.remBlocksP inp lb))) B mc δ with
      | .integral a => .integral ⟨a.v, a.blocks ++ lb⟩
      | .notElementary => .notElementary
      | .refused why => .refused why) :
    AlgResult2 inp) := rfl

-- D3 `ratBranchC1` (the signed draft v2's body, d5 v2 line 622)
example : @_root_.Risch.GC.C6c.D5.ratBranchC1 = fun (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis)
    (mci : MaxCert) (δ : List ℤ) (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) =>
  ((haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_accept hA⟩
  match C4.resDivC inp.C B mc (remC inp B mc) with
  | none => .refused .outOfScope
  | some (m, s, Δ) =>
    let g := scaleOf Δ
    let m₁ := divMults g Δ
    if degWK s m₁ != 0 then .notElementary
    else
      match R2.finite inp.C.atInf with
      | none => .refused .outOfScope
      | some (Bs, mcs) =>
        if hcs : Risch.GC.K.checkSuppK C4.S inp.C B mc Bs mcs s = true then
          let x := xASearch (P := Qi) inp.C hn hl hA
          let q := fibFacNF (P := Qi) inp.C (x : ℚ)
          if hfl : C6a.checkFlat q (C6a.flattenNF q) = true then
            haveI := (C6a.checkFlat_sound q (C6a.flattenNF q) hfl).1
            let ι := (embOf q (C6a.flattenNF q) hfl).comp (algebraMap ℚ (NF Qi))
            haveI : Fact (Irreducible (CM.mapC ι inp.C).toPolyK) := ⟨irr_mapC_of_accept ι hA⟩
            let xA : NF (C6a.flatField (C6a.flattenNF q)) := ((x : ℕ) : NF _)
            let yA : NF (C6a.flatField (C6a.flattenNF q)) := NF.ofCPoly (C6a.flattenNF q).α
            let a := aOfY (CM.mapC ι inp.C) (CM.mapB ι B) xA yA
            if hbase : baseCheckC (CM.mapC ι inp.C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a = true then
            match ordAtC (degOnePrimeNF (C6a.flatField (C6a.flattenNF q))) ι C4.S inp.C hA s
                (Risch.GC.K.checkSupp_facts inp.C hcs) xA yA a hbase m₁ with
            | none => .refused .outOfScope
            | some N =>
              let mN := Risch.AlgC.M1.Mults.smul (N : ℤ) m₁
              let s' := liftSuppC inp.C s (precNC inp.C B Bi δ s mN)
              match prinOfC inp.C B mc Bi δ s' mN with
              | none => .notElementary
              | some pc =>
                let bs : List (PQ × List (PQ × AElt)) :=
                  [(pX, [(pC ((g : ℚ) / ((m : ℚ) * N)), aeltOfB inp.C.n B ⟨pc.u, piPow (s'.fins.map (·.π)) pc.aexp⟩)])]
                match residueFreeC (M1.remIn inp (bReduce (M4.P8.remBlocksP inp bs))) B mc δ with
                | .integral a => .integral ⟨a.v, a.blocks ++ bs⟩
                | .notElementary => .notElementary
                | .refused why => .refused why
            else .refused .outOfScope
          else .refused .outOfScope
        else .refused .outOfScope) :
    AlgResult2 inp) := rfl

-- D5 `integrateMC1` (the signed draft v2's body, d5 v2 line 669)
set_option linter.unusedVariables false in
example : @_root_.Risch.GC.C6c.D5.integrateMC1 = fun (inp : AlgInput) =>
  ((if hv : inp.C.Valid = false then .refused .invalidCurve else
  if hd : inp.den = 0 then .refused .zeroDenominator else
  match R2.absIrrDecide inp.C with
  | .accept B mc Bi mci δ =>
    if hA : AC.checkAccept inp.C B mc Bi mci δ = true then
      if hn : 2 ≤ inp.C.n then
        if hl : inp.C.low.length = inp.C.n then
          if C5c.genusC δ != 0 then
            if C4.resZeroC inp.C B mc (remC inp B mc) then residueFreeC inp B mc δ
            else if C4.resRatC inp.C B mc (remC inp B mc) then ratBranchC1 inp B mc Bi mci δ hA hn hl
            else rbBranchC1 inp B mc Bi mci δ hA hn hl hd
          else .refused .outOfScope
        else .refused .outOfScope
      else .refused .outOfScope
    else .refused .outOfScope
  | _ => .refused .outOfScope) :
    AlgResult2 inp) := rfl

end C6c5Body

end Adr65Check
