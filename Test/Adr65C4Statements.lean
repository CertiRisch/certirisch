import Risch

/-!
# ADR 0065 C1's statements (draft, for sign-off), machine-checked against the repository

Each copy is the proposed text, proved by the repository lemma of the same name, plus
`type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as `Test/Adr25Statements.lean`). If a
repository statement drifts from its text, this file stops compiling. Negative control:
`scripts/test_adr65c4_statements.py`. Docstrings are not compared.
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

/-! ## ADR 0065 C4a (residues), pinned before C4a's gate (the lead, 2026-12-14)

C4-S1, S2 as v2 (`hVm`, §15.10), S3 finite and at infinity (§15.5), S4 and S5 as v3 (`hVm`; `hn`, `hl`; §15.11), S6 as
signed off (§15.11), and `hermC_V`, the C3 → C4 link the monic-`V` sign-off asks for. -/

section C4
open Polynomial Risch.GCInt Risch.GC.C2 Risch.GC.C3 Risch.GC.C4 IsDedekindDomain Risch.Hyp Risch.Hyp.Laurent

local notation "tp" => CPolynomial.toPoly

-- C4-S1 v2 (Trager p. 57; the `e_P` factor)
theorem readFin_root (C : Curve) [Fact (Irreducible C.toPolyK)] (B : OrderBasis) (mc : MaxCert)
    (hB : checkMax C B mc = true) (R : BElt) (hR : IsCoprime (CPolynomial.toPoly R.d)
      (Polynomial.derivative (CPolynomial.toPoly R.d))) (hVm : (CPolynomial.toPoly R.d).Monic) (π : PQ)
    (hπ : π ∈ (Risch.AlgC.factorQ R.d).map (·.1))
    (w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert))
    (hw : w ∈ (fibreC2 F S C B mc π).places) :
    ∃ v, readFinC C B R (ofK w) = some v ∧
      evalMod w.μ (resFinC C.n mc R) (nred w.μ (pC (1 / (w.e : ℚ)) * v)) = 0 := by
  exact _root_.Risch.GC.C4.readFin_root C B mc hB R hR hVm π hπ w hw

example : type_of% @readFin_root = type_of% @_root_.Risch.GC.C4.readFin_root := rfl
#same_binders readFin_root _root_.Risch.GC.C4.readFin_root

-- C4-S2 v2 (the converse)
theorem root_readFin (C : Curve) [Fact (Irreducible C.toPolyK)] (B : OrderBasis) (mc : MaxCert)
    (hB : checkMax C B mc = true) (R : BElt) (hR : IsCoprime (CPolynomial.toPoly R.d)
      (Polynomial.derivative (CPolynomial.toPoly R.d))) (hVm : (CPolynomial.toPoly R.d).Monic)
    (z : AlgebraicClosure ℚ) (hz : Polynomial.aeval z (CPolynomial.toPoly (resFinC C.n mc R)) = 0) :
    ∃ π ∈ (Risch.AlgC.factorQ R.d).map (·.1), ∃ w ∈ (fibreC2 F S C B mc π).places, ∃ v,
      readFinC C B R (ofK w) = some v ∧
      ∃ σ : AdjoinRoot (CPolynomial.toPoly w.μ) →+* AlgebraicClosure ℚ,
        σ (AdjoinRoot.mk _ (CPolynomial.toPoly (nred w.μ (pC (1 / (w.e : ℚ)) * v)))) = z := by
  exact _root_.Risch.GC.C4.root_readFin C B mc hB R hR hVm z hz

example : type_of% @root_readFin = type_of% @_root_.Risch.GC.C4.root_readFin := rfl
#same_binders root_readFin _root_.Risch.GC.C4.root_readFin

-- C4-S3 (the reading is the residue), finite
theorem readFin_eq_res (C : Curve) [Fact (Irreducible C.toPolyK)] (B : OrderBasis) (mc : MaxCert)
    (hB : checkMax C B mc = true) (R : BElt) (hR : IsCoprime (CPolynomial.toPoly R.d)
      (Polynomial.derivative (CPolynomial.toPoly R.d))) (π : PQ) (hπ : π ∈ (Risch.AlgC.factorQ R.d).map (·.1))
    (w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert))
    (hw : w ∈ (fibreC2 F S C B mc π).places) [Fact (Irreducible (CPolynomial.toPoly w.μ))] (v : PQ)
    (hv : readFinC C B R (ofK w) = some v)
    (ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ)))
    (hε : Risch.GC.K.IsExpansion C w (RingEquiv.refl _) ε) :
    (ε (BElt.val C B R) * HahnSeries.ofPowerSeries ℤ _
      (PowerSeries.C (AdjoinRoot.mk _ (CPolynomial.toPoly (pC (w.e : ℚ) * w.c))) * PowerSeries.X ^ (w.e - 1))).coeff (-1) =
      AdjoinRoot.mk _ (CPolynomial.toPoly v) := by
  exact _root_.Risch.GC.C4.readFin_eq_res C B mc hB R hR π hπ w hw v hv ε hε

example : type_of% @readFin_eq_res = type_of% @_root_.Risch.GC.C4.readFin_eq_res := rfl
#same_binders readFin_eq_res _root_.Risch.GC.C4.readFin_eq_res

-- C4-S3 at infinity
theorem readInf_eq_res (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible C.atInf.toPolyK)]
    (B : OrderBasis) (mc : MaxCert) (hB : checkMax C B mc = true) (Bi : OrderBasis) (mci : MaxCert)
    (hBi : checkMax C.atInf Bi mci = true) (hn : 0 < C.n) (R : BElt) (hd : R.d ≠ 0)
    (w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert))
    (hw : w ∈ (fibreC2 F S C.atInf Bi mci pX).places) [Fact (Irreducible (CPolynomial.toPoly w.μ))] (v : PQ)
    (hv : readInfC C B R (ofK w) = some v)
    (ε : FF C.atInf →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ)))
    (hε : Risch.GC.K.IsExpansion C.atInf w (RingEquiv.refl _) ε) :
    res (ε (phiInf C (vecL B C R.c / algebraMap (Polynomial ℚ) (FF C) (CPolynomial.toPoly R.d))) *
      ld (HahnSeries.single (w.e : ℤ) (ev w.μ w.c))⁻¹) = AdjoinRoot.mk _ (CPolynomial.toPoly v) := by
  exact _root_.Risch.GC.C4.readInf_eq_res C B mc hB Bi mci hBi hn R hd w hw v hv ε hε

example : type_of% @readInf_eq_res = type_of% @_root_.Risch.GC.C4.readInf_eq_res := rfl
#same_binders readInf_eq_res _root_.Risch.GC.C4.readInf_eq_res

variable {C : Curve} [hC : Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}

-- the C3 → C4 link: `hermC`'s `V` is monic and squarefree
theorem hermC_V (hB : checkMax C B mc = true) (g : BElt) (hg : g.d ≠ 0) :
    (tp (hermC C B g).r.d).Monic ∧
      IsCoprime (tp (hermC C B g).r.d) (derivative (tp (hermC C B g).r.d)) := by
  exact _root_.Risch.GC.C4.hermC_V hB g hg

example : type_of% @hermC_V = type_of% @_root_.Risch.GC.C4.hermC_V := rfl
#same_binders hermC_V _root_.Risch.GC.C4.hermC_V

-- C4-S4 v3
theorem resZeroC_iff (hB : checkMax C B mc = true) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (R : BElt)
    (hR : IsCoprime (tp R.d) (derivative (tp R.d))) (hVm : (tp R.d).Monic) :
    resZeroC C B mc R = true ↔
      (∀ π ∈ (Risch.AlgC.factorQ R.d).map (·.1), ∀ w ∈ (fibreC2 F S C B mc π).places,
        readFinC C B R (ofK w) = some 0) ∧
      ∃ Bi mci, Risch.GC.R2.finite C.atInf = some (Bi, mci) ∧
        ∀ w ∈ (fibreC2 F S C.atInf Bi mci pX).places, readInfC C B R (ofK w) = some 0 := by
  exact _root_.Risch.GC.C4.resZeroC_iff hB hn hl R hR hVm

example : type_of% @resZeroC_iff = type_of% @_root_.Risch.GC.C4.resZeroC_iff := rfl
#same_binders resZeroC_iff _root_.Risch.GC.C4.resZeroC_iff

-- C4-S5 v3
theorem resRatC_iff (hB : checkMax C B mc = true) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (R : BElt)
    (hR : IsCoprime (tp R.d) (derivative (tp R.d))) (hVm : (tp R.d).Monic) :
    resRatC C B mc R = true ↔
      (∀ π ∈ (Risch.AlgC.factorQ R.d).map (·.1), ∀ w ∈ (fibreC2 F S C B mc π).places,
        ∃ q : ℚ, readFinC C B R (ofK w) = some (pC q)) ∧
      ∃ Bi mci, Risch.GC.R2.finite C.atInf = some (Bi, mci) ∧
        ∀ w ∈ (fibreC2 F S C.atInf Bi mci pX).places, ∃ q : ℚ, readInfC C B R (ofK w) = some (pC q) := by
  exact _root_.Risch.GC.C4.resRatC_iff hB hn hl R hR hVm

example : type_of% @resRatC_iff = type_of% @_root_.Risch.GC.C4.resRatC_iff := rfl
#same_binders resRatC_iff _root_.Risch.GC.C4.resRatC_iff

-- C4-S6 (the residue divisor, algebraic)
theorem resDivC_spec (hB : checkMax C B mc = true) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (R : BElt)
    (hR : IsCoprime (tp R.d) (Polynomial.derivative (tp R.d))) (hVm : (tp R.d).Monic)
    (hrat : resRatC C B mc R = true) :
    ∃ m s mD Bi mci, resDivC C B mc R = some (m, s, mD) ∧ Risch.GC.R2.finite C.atInf = some (Bi, mci) ∧
      s.fins = (Risch.AlgC.factorQ R.d).map (fun qe => fibreC2 F S C B mc qe.1) ∧
      s.inf = fibreC2 F S C.atInf Bi mci pX ∧
      1 ≤ m ∧ Risch.GC.K.checkSuppK S C B mc Bi mci s = true ∧ Risch.GC.K.checkMults s mD = true ∧
      (∀ k (hk : k < s.fins.length) i (hi : i < s.fins[k].places.length) (v : HeightOneSpectrum (Risch.GC.K.OC C)),
        Risch.GC.K.PlaceIs C s.fins[k].places[i] v.asIdeal →
          ∃ q : ℚ, readFinC C B R (ofK s.fins[k].places[i]) = some (pC q) ∧
            (Risch.GC.K.wdivFun C s mD (.inl v) : ℚ) = m * q) ∧
      (∀ i (hi : i < s.inf.places.length) (w : Risch.GC.K.InfPlace C),
        Risch.GC.K.PlaceIs C.atInf s.inf.places[i] w.1.asIdeal →
          ∃ q : ℚ, readInfC C B R (ofK s.inf.places[i]) = some (pC q) ∧
            (Risch.GC.K.wdivFun C s mD (.inr w) : ℚ) = m * q) ∧
      (∀ v : HeightOneSpectrum (Risch.GC.K.OC C),
        algebraMap (Polynomial ℚ) (Risch.GC.K.OC C) (tp R.d) ∈ v.asIdeal →
          ∃ k, ∃ hk : k < s.fins.length, ∃ i, ∃ hi : i < s.fins[k].places.length,
            Risch.GC.K.PlaceIs C s.fins[k].places[i] v.asIdeal) := by
  exact _root_.Risch.GC.C4.resDivC_spec hB hn hl R hR hVm hrat

example : type_of% @resDivC_spec = type_of% @_root_.Risch.GC.C4.resDivC_spec := rfl
#same_binders resDivC_spec _root_.Risch.GC.C4.resDivC_spec

-- `hBs_of_run` (new, §28.27 (A), signed off with the two-pair amendment, lead 2026-12-19): the run discharges
-- C6c-4b's `hBs` (the support pair's `checkMaxAt`)
theorem hBs_of_run (hB : checkMax C B mc = true) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (g : BElt)
    (hg : g.d ≠ 0) (hrat : resRatC C B mc (hermC C B g).r = true) :
    ∃ Bs mcs, Risch.GC.R2.finite C.atInf = some (Bs, mcs) ∧ checkMaxAt C.atInf Bs mcs = true := by
  exact _root_.Risch.GC.C4.hBs_of_run hB hn hl g hg hrat

example : type_of% @hBs_of_run = type_of% @_root_.Risch.GC.C4.hBs_of_run := rfl
#same_binders hBs_of_run _root_.Risch.GC.C4.hBs_of_run

end C4

/-! ## ADR 0065 C4b (the residue-free path), pinned before C4b's gate (the lead, 2026-12-14)

C4b-S1, S2, S3 as signed off (§16.4, §16.9). -/

section C4b
open Polynomial Risch.GCInt Risch.GC.C3 Risch.GC.C4b
open scoped Differential Risch

/-- GI-D6's local instance (ADR 0032): `FF C` carries the extension of `d/dx`. -/
local instance instFactMonicPinB (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

variable {C : Curve} [hC : Fact (Irreducible C.toPolyK)] {B : OrderBasis}

-- C4b-S1 (soundness)
theorem sysC_sound {mc : MaxCert} {δ : List ℤ} (hB : checkMax C B mc = true) (g : BElt) (hg : g.d ≠ 0)
    (cs : List ℚ) (h : (sysC C.n (derivC C B) (hermC C B g).r δ).1 = .sol cs) :
    (algPartC C B (sysC C.n (derivC C B) (hermC C B g).r δ).2 cs)′ = BElt.val C B (hermC C B g).r := by
  exact _root_.Risch.GC.C4b.sysC_sound hB g hg cs h

example : type_of% @sysC_sound = type_of% @_root_.Risch.GC.C4b.sysC_sound := rfl
#same_binders sysC_sound _root_.Risch.GC.C4b.sysC_sound

-- C4b-S2 (the bound; Trager's Lemmas [2] and [3], thesis pp. 46–49)
theorem algPart_of_deriv {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (hn : 2 ≤ C.n)
    (hl : C.low.length = C.n) (g : BElt) (hg : g.d ≠ 0) (w : FF C) (hw : w′ = BElt.val C B (hermC C B g).r) :
    ∃ cs : List ℚ, cs.length = (unkC C.n (kC C.n (hermC C B g).r δ) δ).length ∧
      w = algPartC C B (unkC C.n (kC C.n (hermC C B g).r δ) δ) cs := by
  exact _root_.Risch.GC.C4b.algPart_of_deriv hA hn hl g hg w hw

example : type_of% @algPart_of_deriv = type_of% @_root_.Risch.GC.C4b.algPart_of_deriv := rfl
#same_binders algPart_of_deriv _root_.Risch.GC.C4b.algPart_of_deriv

-- C4b-S3 (the decision)
theorem sysC_iff {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (hn : 2 ≤ C.n)
    (hl : C.low.length = C.n) (g : BElt) (hg : g.d ≠ 0) :
    (∃ cs, (sysC C.n (derivC C B) (hermC C B g).r δ).1 = .sol cs) ↔
      ∃ w : FF C, w′ = BElt.val C B (hermC C B g).r := by
  exact _root_.Risch.GC.C4b.sysC_iff hA hn hl g hg

example : type_of% @sysC_iff = type_of% @_root_.Risch.GC.C4b.sysC_iff := rfl
#same_binders sysC_iff _root_.Risch.GC.C4b.sysC_iff

end C4b

/-! ## ADR 0065 C5a (good reduction and the prime search), pinned before C5a's gate

C5a-S1, S2, S3 as signed off (§17.5, §17.9), verbatim from the frozen draft (`draft-v1-frozen/Draft.lean`, sha256
`2b2c475b…`). -/

section C5a
open Risch.GC.C5

-- C5a-S1 (good reduction: absolutely irreducible, and the reduced basis is the normalization)
theorem goodRedC_sound (q : ℕ) [Fact q.Prime] (C : Curve ℚ) (B : OrderBasis ℚ) (mc : MaxCert ℚ) (Bi : OrderBasis ℚ)
    (mci : MaxCert ℚ) (δ : List ℤ) (h : goodRedC q C B mc Bi mci δ = true) :
    ∃ C' B' mc', redC q C = some C' ∧ redB q B = some B' ∧ redMC q mc = some mc' ∧
      Irreducible (C'.toPoly.map (Polynomial.mapRingHom (algebraMap (ZMod q) (AlgebraicClosure (ZMod q))))) ∧
      B'.spanR C' = (integralClosure (Polynomial (ZMod q)) (FF C')).toSubmodule := by
  exact _root_.Risch.GC.C5.goodRedC_sound q C B mc Bi mci δ h

example : type_of% @goodRedC_sound = type_of% @_root_.Risch.GC.C5.goodRedC_sound := rfl
#same_binders goodRedC_sound _root_.Risch.GC.C5.goodRedC_sound

-- C5a-S2 (G1, the reduction case: reduction is good outside `badBound`)
theorem goodRedC_of_not_dvd (C : Curve ℚ) (B : OrderBasis ℚ) (mc : MaxCert ℚ) (Bi : OrderBasis ℚ) (mci : MaxCert ℚ)
    (δ : List ℤ) (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (q : ℕ) [Fact q.Prime]
    (hq : ¬ q ∣ badBound C B mc Bi mci) : goodRedC q C B mc Bi mci δ = true := by
  exact _root_.Risch.GC.C5.goodRedC_of_not_dvd C B mc Bi mci δ hA q hq

example : type_of% @goodRedC_of_not_dvd = type_of% @_root_.Risch.GC.C5.goodRedC_of_not_dvd := rfl
#same_binders goodRedC_of_not_dvd _root_.Risch.GC.C5.goodRedC_of_not_dvd

-- C5a-S3 (the prime search is total and sound)
theorem primeSearchC_spec (C : Curve ℚ) (B : OrderBasis ℚ) (mc : MaxCert ℚ) (Bi : OrderBasis ℚ) (mci : MaxCert ℚ)
    (δ : List ℤ) (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) :
    ∃ q, primeSearchC C B mc Bi mci δ = some q ∧ ∃ hq : q.Prime, q ≠ 2 ∧
      (haveI : Fact q.Prime := ⟨hq⟩; goodRedC q C B mc Bi mci δ = true) := by
  exact _root_.Risch.GC.C5.primeSearchC_spec C B mc Bi mci δ hA

example : type_of% @primeSearchC_spec = type_of% @_root_.Risch.GC.C5.primeSearchC_spec := rfl
#same_binders primeSearchC_spec _root_.Risch.GC.C5.primeSearchC_spec

end C5a

end Adr65Check
