import Risch

/-!
# ADR 0065 C1's statements (draft, for sign-off), machine-checked against the repository

Each copy is the proposed text, proved by the repository lemma of the same name, plus
`type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as `Test/Adr25Statements.lean`). If a
repository statement drifts from its text, this file stops compiling. Negative control:
`scripts/test_adr65c6c4_statements.py`. Docstrings are not compared.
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

/-! C6c-4's statements (S1–S4, S8–S10; S5–S7 moved to C6c-4b, §28.24), the signed draft's text (frozen-v1
`e75550d4…`, §28.24), with the draft's section variables. -/
section C6c4
open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Polynomial
open Risch.GC.K (DegOnePrime DegOnePrimeSystem pIntK leftInvPK sgetK)
open Risch.GC.C5b.OverK (discBK checkPtAK checkTubeK checkSepK trMK taylorCK thetaAK)
open Risch.GC.C5c (genusC)
open Risch.GC.C6a (checkYA genericA taylorCKc)
open Risch.GC.C6c.Ord Risch.NumField Risch.GC.C6c.Srch
local notation "tp" => CPolynomial.toPoly

section Comap
variable {K K' : Type} [Field K] [Field K']

-- C6c-4-S8 (the signed draft's text, frozen-v1 `e75550d4…`)
theorem comapF_realizes (ι : K →+* K') (R : DegOnePrime K') [Fact R.p.Prime] (σ : K' →+* ℚ_[R.p])
    (h : R.Realizes σ) : (comapF ι R).Realizes (σ.comp ι) := by
  exact _root_.Risch.GC.C6c.Srch.comapF_realizes ι R σ h

example : type_of% @comapF_realizes = type_of% @_root_.Risch.GC.C6c.Srch.comapF_realizes := rfl
#same_binders comapF_realizes _root_.Risch.GC.C6c.Srch.comapF_realizes

end Comap

section Search
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {K' : Type} [Field K'] [DecidableEq K'] [CharZero K'] {W : Type} [Inhabited W]

-- C6c-4-S1 (amended, §28.27 (A): the two-pair draft's text, d2p frozen-v1)
theorem primeTestAt_sound (ι : K →+* K') (R' : DegOnePrime K') [Fact R'.p.Prime] (σ' : K' →+* ℚ_[R'.p])
    (hR : R'.Realizes σ') (C : Curve K) [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K}
    {Bs : OrderBasis K} {mcs : MaxCert K}
    {δ : List ℤ} (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) [Fact (Irreducible (CM.mapC ι C).toPolyK)]
    (s : Risch.GC.K.WSuppK K W) (m : Mults) (xA yA : K') (a : List K')
    (hbase : baseCheckC (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a = true)
    (h : primeTestAt ι R' C B mc Bi mci Bs mcs δ s m xA yA a = true) :
    R'.p ≠ 2 ∧
      Risch.GC.C6.goodRedCK R' (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) (CM.mapB ι Bi) (CM.mapMC ι mci) δ
        = true ∧
      redGateC (comapF ι R') C B mc Bi mci Bs mcs δ s m = true ∧ (comapF ι R').Realizes (σ'.comp ι) ∧
      checkPtAK C.n (CM.mapMC ι mc) xA a = true ∧ pIntK R' xA = true ∧ (∀ i, pIntK R' (a.getD i 0) = true) ∧
      (discBK C.n (CM.mapMC ι mc)).eval xA ≠ 0 ∧
      checkTubeK R' C.n (CM.mapMC ι mc) xA a (epsC R' C.n (CM.mapMC ι mc) xA a) = true ∧
      checkSepK R' C.n (CM.mapMC ι mc) xA a (epsC R' C.n (CM.mapMC ι mc) xA a)
        (thetaC R' C.n (epsC R' C.n (CM.mapMC ι mc) xA a)) (etaC C.n (epsC R' C.n (CM.mapMC ι mc) xA a)) = true ∧
      leftInvPK R' (leftInvC R' (genusC δ) (taylorCKc (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) xA yA δ
        (genusC δ))) (taylorCK C.n (CM.mapMC ι mc) xA a δ (genusC δ)) (genusC δ) = true := by
  exact _root_.Risch.GC.C6c.Srch.primeTestAt_sound ι R' σ' hR C hA s m xA yA a hbase h

example : type_of% @primeTestAt_sound = type_of% @_root_.Risch.GC.C6c.Srch.primeTestAt_sound := rfl
#same_binders primeTestAt_sound _root_.Risch.GC.C6c.Srch.primeTestAt_sound

end Search

section Complete
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (R : DegOnePrime K) [Fact R.p.Prime]

-- C6c-4-S2 (the signed draft's text, frozen-v1 `e75550d4…`)
theorem epsC_tube {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) (C : Curve K) {B Bi : OrderBasis K}
    {mc mci : MaxCert K} {δ : List ℤ} (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true)
    (hgood : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true) (xA : K) (a : List K)
    (hPA : checkPtAK C.n mc xA a = true) (hxA : pIntK R xA = true) (ha : ∀ i, pIntK R (a.getD i 0) = true)
    (hD : R.res ((discBK C.n mc).eval xA) ≠ 0) :
    checkTubeK R C.n mc xA a (epsC R C.n mc xA a) = true := by
  exact _root_.Risch.GC.C6c.Srch.epsC_tube R hR C hA hgood xA a hPA hxA ha hD

example : type_of% @epsC_tube = type_of% @_root_.Risch.GC.C6c.Srch.epsC_tube := rfl
#same_binders epsC_tube _root_.Risch.GC.C6c.Srch.epsC_tube

-- C6c-4-S3 (the signed draft's text, frozen-v1 `e75550d4…`)
theorem sepC_of_tube {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) (C : Curve K) {B Bi : OrderBasis K}
    {mc mci : MaxCert K} {δ : List ℤ} (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true)
    (hgood : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true) (xA : K) (a : List K)
    (hPA : checkPtAK C.n mc xA a = true) (hxA : pIntK R xA = true) (ha : ∀ i, pIntK R (a.getD i 0) = true)
    (ε : List (ZMod R.p)) (hε : checkTubeK R C.n mc xA a ε = true) :
    checkSepK R C.n mc xA a ε (thetaC R C.n ε) (etaC C.n ε) = true := by
  exact _root_.Risch.GC.C6c.Srch.sepC_of_tube R hR C hA hgood xA a hPA hxA ha ε hε

example : type_of% @sepC_of_tube = type_of% @_root_.Risch.GC.C6c.Srch.sepC_of_tube := rfl
#same_binders sepC_of_tube _root_.Risch.GC.C6c.Srch.sepC_of_tube

-- C6c-4-S4 (the signed draft's text, frozen-v1 `e75550d4…`)
theorem leftInvC_spec {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) (g : ℕ) (M : List (List K)) (hlen : M.length = g)
    (hrow : ∀ r ∈ M, r.length = g) (hint : ∀ r ∈ M, ∀ q ∈ r, pIntK R q = true)
    (hdet : R.res (Risch.GC.K.detK M) ≠ 0) :
    leftInvPK R (leftInvC R g M) M g = true := by
  exact _root_.Risch.GC.C6c.Srch.leftInvC_spec R hR g M hlen hrow hint hdet

example : type_of% @leftInvC_spec = type_of% @_root_.Risch.GC.C6c.Srch.leftInvC_spec := rfl
#same_binders leftInvC_spec _root_.Risch.GC.C6c.Srch.leftInvC_spec

end Complete

section BaseNF
variable {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)]

-- C6c-4-S9 (the signed draft's text, frozen-v1 `e75550d4…`)
theorem exists_baseOKNF (C : Curve) [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    {B Bi : OrderBasis} {mc mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true) :
    ∃ x : ℕ, baseOKNF (P := P) C B mc δ x = true := by
  exact _root_.Risch.GC.C6c.Srch.exists_baseOKNF (P := P) C hn hl hA

example : type_of% @exists_baseOKNF = type_of% @_root_.Risch.GC.C6c.Srch.exists_baseOKNF := rfl
#same_binders exists_baseOKNF _root_.Risch.GC.C6c.Srch.exists_baseOKNF

-- C6c-4-S10 (the signed draft's text, frozen-v1 `e75550d4…`)
theorem xASearch_spec (C : Curve) [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    {B Bi : OrderBasis} {mc mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true) :
    baseOKNF (P := P) C B mc δ (xASearch (P := P) C hn hl hA) = true ∧
      Risch.GC.C6a.checkFlat (fibFacNF (P := P) C (xASearch (P := P) C hn hl hA))
        (Risch.GC.C6a.flattenNF (fibFacNF (P := P) C (xASearch (P := P) C hn hl hA))) = true ∧
      ∀ x < xASearch (P := P) C hn hl hA, baseOKNF (P := P) C B mc δ x = false := by
  exact _root_.Risch.GC.C6c.Srch.xASearch_spec (P := P) C hn hl hA

example : type_of% @xASearch_spec = type_of% @_root_.Risch.GC.C6c.Srch.xASearch_spec := rfl
#same_binders xASearch_spec _root_.Risch.GC.C6c.Srch.xASearch_spec

end BaseNF

end C6c4

/-! C6c-4's definitions, as body pins (`rfl` against verbatim copies; the body-pinning rule, §18.17): every C6c-4
definition the seven pinned statements name or unfold to (D1 `comapF`, `comapSys`; D2–D4 `liftZ`, `trRed`, `epsC`,
`thetaC`, `etaC`, `redMat`, `leftInvC`; D5 `baseCheckC`, `witTestAt`, `primeTestAt`, `primeTestC`; D7 `fibreNF`,
`fibFacNF`, `embOf`, `aOfY`, `curveNF`, `baseOKNF`, `xASearch`), and the C6c-3 definitions they reach through
`redGateC` (`RabW`, `irrZp`, `facZp`, `redP0`, `intP`, `redPlaceAt`, `redFibre`, `intPlace`, `intSuppC`,
`redSuppC`, `redAll`, `redGateC`). Not here: C6c-3's `ordTestC` (no C6c-4 statement reaches it; C6c-3's own
package pins it), and definitions of other trust bases (`goodRedCK`, `checkTubeK`, `checkSuppK`, `degWK`, …). -/
section C6c4Body
open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Polynomial Risch.GC.C6c
open Risch.GC.K (DegOnePrime DegOnePrimeSystem pIntK leftInvPK sgetK)
open Risch.GC.C5b.OverK (discBK checkPtAK checkTubeK checkSepK trMK taylorCK thetaAK)
open Risch.GC.C5c (genusC)
open Risch.GC.C6a (checkYA genericA taylorCKc)
open Risch.GC.C6c.Ord Risch.NumField Risch.GC.C6c.Srch
local notation "tp" => CPolynomial.toPoly

-- C6c-3's definitions reached through `redGateC`
example : Risch.GC.C6c.Ord.RabW = List (List ℤ × List ℤ) := rfl

example : @_root_.Risch.GC.C6c.Ord.irrZp = fun (p : ℕ) [Fact p.Prime] =>
  (({ check g w := g.leadingCoeff == 1 && decide (1 ≤ g.natDegree) && rabinCheck p g g.natDegree w
      produce g := Risch.AlgC.rabinWit p g
      sound g w h := by
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        obtain ⟨⟨hlc, hd⟩, hr⟩ := h
        have hm : (tp g).Monic := by rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly, hlc]
        exact Risch.NumField.irreducible_of_rabinCheck p g hm hd w hr
      complete g hlc hirr := by
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        refine ⟨⟨hlc, ?_⟩, Risch.AlgC.rabinWit_complete p g hlc hirr⟩
        rw [CPolynomial.natDegree_toPoly]
        exact Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hirr) }) :
    IrrCertSystem (ZMod p) RabW) := rfl

example : @_root_.Risch.GC.C6c.Ord.facZp = fun (p : ℕ) [Fact p.Prime] (g : Poly (ZMod p)) =>
  ((if g.natDegree = 0 then [] else Risch.AlgC.berlekamp p (CPolynomial.C g.leadingCoeff⁻¹ * g)) :
    List (Poly (ZMod p))) := rfl

example : @_root_.Risch.GC.C6c.Ord.redP0 = fun {K : Type} [Field K] (R : DegOnePrime K) [Fact R.p.Prime]
    (a : Poly K) =>
  (((Risch.GC.C6.redPK R a).getD 0) : Poly (ZMod R.p)) := rfl

example : @_root_.Risch.GC.C6c.Ord.intP = fun {K : Type} [Field K] (R : DegOnePrime K) [Fact R.p.Prime]
    (a : Poly K) =>
  (((Risch.GC.C6.redPK R a).isSome) : Bool) := rfl

example : @_root_.Risch.GC.C6c.Ord.redPlaceAt = fun {K : Type} [Field K] {W : Type} (R : DegOnePrime K)
    [Fact R.p.Prime] (w : Risch.GC.K.PlaceWK K W) (μk πj : Poly (ZMod R.p)) =>
  (({ πIrr := Risch.AlgC.rabinWit R.p πj
      μ := μk
      μIrr := Risch.AlgC.rabinWit R.p μk
      α := redP0 R w.α
      e := w.e
      c := redP0 R w.c
      cinv := redP0 R w.cinv
      ys := w.ys.map (redP0 R)
      M := w.M
      z0 := redP0 R w.z0
      dinv := redP0 R w.dinv
      unif := w.unif.map (redP0 R)
      resgen := w.resgen.map (redP0 R) }) : Risch.GC.K.PlaceWK (ZMod R.p) RabW) := rfl

example : @_root_.Risch.GC.C6c.Ord.redFibre = fun {K : Type} [Field K] {W : Type} [Inhabited W]
    (R : DegOnePrime K) [Fact R.p.Prime] (n : ℕ) (mc0 : MaxCert (ZMod R.p)) (fw : Risch.GC.K.FibreWK K W)
    (ms : List ℤ) (πj : Poly (ZMod R.p)) =>
  ((let pl : List (ℕ × Poly (ZMod R.p) × ℤ) := ((fw.places.zip ms).zipIdx).flatMap fun pr =>
    ((facZp R.p (redP0 R pr.1.1.μ)).filter fun μk =>
      nred μk (sevalQ μk 1 πj [redP0 R pr.1.1.α]).head! == 0).map fun μk => (pr.2, μk, pr.1.2)
  let places := pl.map fun a => redPlaceAt R (fw.places.getD a.1 default) a.2.1 πj
  let sep := (Risch.GC.K.fibrePairs pl.length).map fun ab =>
    let A := pl.getD ab.1 (0, 0, 0)
    let Bq := pl.getD ab.2 (0, 0, 0)
    if A.1 = Bq.1 then polyAtCoords n mc0 A.2.1 ((fw.places.getD A.1 default).resgen.map (redP0 R))
    else (fw.sep.getD ((Risch.GC.K.fibrePairs fw.places.length).idxOf (A.1, Bq.1)) []).map (redP0 R)
  (⟨πj, places, sep⟩, pl.map (·.2.2))) : Risch.GC.K.FibreWK (ZMod R.p) RabW × List ℤ) := rfl

example : @_root_.Risch.GC.C6c.Ord.intPlace = fun {K : Type} [Field K] {W : Type} (R : DegOnePrime K)
    [Fact R.p.Prime] (w : Risch.GC.K.PlaceWK K W) =>
  ((([w.μ, w.α, w.c, w.cinv, w.z0, w.dinv] ++ w.ys ++ w.unif ++ w.resgen).all (intP R)) : Bool) := rfl

example : @_root_.Risch.GC.C6c.Ord.intSuppC = fun {K : Type} [Field K] {W : Type} (R : DegOnePrime K)
    [Fact R.p.Prime] (s : Risch.GC.K.WSuppK K W) =>
  (((s.fins ++ [s.inf]).all fun fw => intP R fw.π && fw.places.all (intPlace R) && fw.sep.all (·.all (intP R))) :
    Bool) := rfl

example : @_root_.Risch.GC.C6c.Ord.redSuppC = fun {K : Type} [Field K] {W : Type} [Inhabited W]
    (R : DegOnePrime K) [Fact R.p.Prime] (n : ℕ) (mc0 mci0 : MaxCert (ZMod R.p)) (s : Risch.GC.K.WSuppK K W)
    (m : Mults) =>
  ((let fs := (s.fins.zip m.fin).flatMap fun fm =>
    (facZp R.p (redP0 R fm.1.π)).map fun πj => redFibre R n mc0 fm.1 fm.2 πj
  let fi := redFibre R n mci0 s.inf m.inf pXK
  (⟨fs.map Prod.fst, fi.1⟩, ⟨fs.map Prod.snd, fi.2⟩)) : Risch.GC.K.WSuppK (ZMod R.p) RabW × Mults) := rfl

-- `redAll`, `redGateC` (amended, §28.27 (A): the two-pair draft's text, d2p frozen-v1)
example : @_root_.Risch.GC.C6c.Ord.redAll = fun {K : Type} [Field K] (R : DegOnePrime K) [Fact R.p.Prime]
    (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (Bs : OrderBasis K) (mcs : MaxCert K) =>
  ((do
    pure (← Risch.GC.C6.redCK R C, ← Risch.GC.C6.redBK R B, ← Risch.GC.C6.redMCK R mc, ← Risch.GC.C6.redBK R Bi,
      ← Risch.GC.C6.redMCK R mci, ← Risch.GC.C6.redBK R Bs, ← Risch.GC.C6.redMCK R mcs)) :
    Option (Curve (ZMod R.p) × OrderBasis (ZMod R.p) × MaxCert (ZMod R.p) × OrderBasis (ZMod R.p) ×
      MaxCert (ZMod R.p) × OrderBasis (ZMod R.p) × MaxCert (ZMod R.p))) := rfl

example : @_root_.Risch.GC.C6c.Ord.redGateC = fun {K : Type} [Field K] {W : Type} [Inhabited W]
    (R : DegOnePrime K) [Fact R.p.Prime] (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K)
    (mci : MaxCert K) (Bs : OrderBasis K) (mcs : MaxCert K) (δ : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults) =>
  ((R.p != 2 && C.n % R.p != 0 && Risch.GC.C6.goodRedCK R C B mc Bi mci δ && intSuppC R s &&
  match redAll R C B mc Bi mci Bs mcs with
  | some (C0, B0, mc0, Bi0, mci0, Bs0, mcs0) =>
    let sm := redSuppC R C0.n mc0 mcs0 s m
    decide (mc0.one.length ≤ C0.n) && Risch.GC.K.checkSuppK (irrZp R.p) C0 B0 mc0 Bs0 mcs0 sm.1 &&
      Risch.GC.K.checkMults sm.1 sm.2 && degWK sm.1 sm.2 == 0
  | none => false) : Bool) := rfl

-- C6c-4's definitions
example : @_root_.Risch.GC.C6c.Srch.comapF = fun {K K' : Type} (f : K → K') (R : DegOnePrime K') =>
  ((⟨R.p, fun a => R.isInt (f a), fun a => R.res (f a)⟩) : DegOnePrime K) := rfl

example : @_root_.Risch.GC.C6c.Srch.comapSys = fun {K K' : Type} [Field K] [Field K'] (ι : K →+* K')
    (D : DegOnePrimeSystem K') =>
  (({ find B n := comapF ι (D.find B n)
      prime := D.prime
      gt := D.gt
      cong := D.cong
      realizes B n := by
        have : Fact (D.find B n).p.Prime := ⟨D.prime B n⟩
        obtain ⟨σ, h⟩ := D.realizes B n
        exact ⟨σ.comp ι, _root_.Risch.GC.C6c.Srch.comapF_realizes ι _ σ h⟩
      cofinite n a ha := D.cofinite n (ι a) ((map_ne_zero ι).2 ha)
      least := D.least }) : DegOnePrimeSystem K) := rfl

example : @_root_.Risch.GC.C6c.Srch.liftZ = fun {K : Type} [Field K] (R : DegOnePrime K) (z : ZMod R.p) =>
  ((((z.val : ℕ) : K)) : K) := rfl

example : @_root_.Risch.GC.C6c.Srch.trRed = fun {K : Type} [Field K] [DecidableEq K] (R : DegOnePrime K) (n : ℕ)
    (mc : MaxCert K) (xA : K) =>
  ((fun i j => R.res ((mget (trMK mc n) i j).eval xA)) : Matrix (Fin n) (Fin n) (ZMod R.p)) := rfl

example : @_root_.Risch.GC.C6c.Srch.epsC = fun {K : Type} [Field K] [DecidableEq K] (R : DegOnePrime K)
    [Fact R.p.Prime] (n : ℕ) (mc : MaxCert K) (xA : K) (a : List K) =>
  ((match Risch.Linear.solve n n (trRed R n mc xA) (fun i => R.res (a.getD i 0)) with
  | .inl x => List.ofFn x
  | .inr _ => []) : List (ZMod R.p)) := rfl

example : @_root_.Risch.GC.C6c.Srch.thetaC = fun {K : Type} [Field K] [DecidableEq K] (R : DegOnePrime K)
    [Fact R.p.Prime] (n : ℕ) (ε : List (ZMod R.p)) =>
  (((List.range n).map fun i => CPolynomial.C (-(liftZ R (ε.getD i 0)))) : List (Poly K)) := rfl

example : @_root_.Risch.GC.C6c.Srch.etaC = fun {p : ℕ} (n : ℕ) (ε : List (ZMod p)) =>
  (((List.range n).map fun i => (if i = 0 then 1 else 0) - ε.getD i 0) : List (ZMod p)) := rfl

example : @_root_.Risch.GC.C6c.Srch.redMat = fun {K : Type} [Field K] (R : DegOnePrime K) (g : ℕ)
    (M : List (List K)) =>
  ((fun i j => R.res (sgetK (M.getD i []) j)) : Matrix (Fin g) (Fin g) (ZMod R.p)) := rfl

example : @_root_.Risch.GC.C6c.Srch.leftInvC = fun {K : Type} [Field K] (R : DegOnePrime K) [Fact R.p.Prime]
    (g : ℕ) (M : List (List K)) =>
  (((List.finRange g).map fun i =>
    match Risch.Linear.solve g g (redMat R g M).transpose (Pi.single i 1) with
    | .inl x => (List.ofFn x).map (liftZ R)
    | .inr _ => []) : List (List K)) := rfl

example : @_root_.Risch.GC.C6c.Srch.baseCheckC = fun {K : Type} [Field K] [DecidableEq K] (C : Curve K)
    (B : OrderBasis K) (mc : MaxCert K) (δ : List ℤ) (xA yA : K) (a : List K) =>
  ((checkPtAK C.n mc xA a && checkYA C B xA a yA && genericA C B mc xA yA &&
    Risch.GC.K.detK (taylorCKc C B mc xA yA δ (genusC δ)) != 0) : Bool) := rfl

example : @_root_.Risch.GC.C6c.Srch.witTestAt = fun {K : Type} [Field K] [DecidableEq K] (R : DegOnePrime K)
    [Fact R.p.Prime] (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (δ : List ℤ) (xA yA : K) (a : List K) =>
  ((let ε := epsC R C.n mc xA a
  let M := taylorCKc C B mc xA yA δ (genusC δ)
  pIntK R xA && a.all (pIntK R) && checkTubeK R C.n mc xA a ε &&
    checkSepK R C.n mc xA a ε (thetaC R C.n ε) (etaC C.n ε) &&
    leftInvPK R (leftInvC R (genusC δ) M) M (genusC δ)) : Bool) := rfl

example : @_root_.Risch.GC.C6c.Srch.primeTestAt = fun {K : Type} [Field K] [DecidableEq K] {K' : Type} [Field K']
    [DecidableEq K'] {W : Type} [Inhabited W] (ι : K →+* K') (R' : DegOnePrime K') [Fact R'.p.Prime] (C : Curve K)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (Bs : OrderBasis K) (mcs : MaxCert K)
    (δ : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults) (xA yA : K') (a : List K') =>
  ((R'.p != 2 &&
    Risch.GC.C6.goodRedCK R' (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) (CM.mapB ι Bi) (CM.mapMC ι mci) δ &&
    redGateC (comapF ι R') C B mc Bi mci Bs mcs δ s m &&
    witTestAt R' (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a) : Bool) := rfl

example : @_root_.Risch.GC.C6c.Srch.primeTestC = fun {K : Type} [Field K] [DecidableEq K] {K' : Type} [Field K']
    [DecidableEq K'] {W : Type} [Inhabited W] (D' : DegOnePrimeSystem K') (k : ℕ) (ι : K →+* K') (C : Curve K)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (Bs : OrderBasis K) (mcs : MaxCert K)
    (δ : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults) (xA yA : K') (a : List K') (b : ℕ) =>
  ((haveI : Fact (D'.find b k).p.Prime := ⟨D'.prime b k⟩
  primeTestAt ι (D'.find b k) C B mc Bi mci Bs mcs δ s m xA yA a) : Bool) := rfl

example : @_root_.Risch.GC.C6c.Srch.fibreNF = fun {P : CompPoly.Extension.ExtensionParams ℚ}
    [Fact (Irreducible P.poly)] (C : Curve) (x0 : ℚ) =>
  (((CPolynomial.X : Poly (NF P)) ^ C.n +
    ((List.range C.n).map fun i => CPolynomial.C (NF.ofRat ((lget C.low i).eval x0)) * CPolynomial.X ^ i).sum) :
    Poly (NF P)) := rfl

example : @_root_.Risch.GC.C6c.Srch.fibFacNF = fun {P : CompPoly.Extension.ExtensionParams ℚ}
    [Fact (Irreducible P.poly)] (C : Curve) (x0 : ℚ) =>
  ((((Risch.AlgC.F2.factorNF (fibreNF (P := P) C x0)).headD (CPolynomial.X, 1)).1) : Poly (NF P)) := rfl

example : @_root_.Risch.GC.C6c.Srch.embOf = fun {P : CompPoly.Extension.ExtensionParams ℚ}
    [Fact (Irreducible P.poly)] (q : Poly (NF P)) (f : Risch.GC.C6a.Flat) (h : Risch.GC.C6a.checkFlat q f = true) =>
  (({ toFun := Risch.GC.C6a.embNF (NF.ofCPoly f.β)
      map_one' := by
        obtain ⟨ι, hι, -⟩ := (Risch.GC.C6a.checkFlat_sound q f h).2
        rw [← hι, map_one]
      map_mul' x y := by
        obtain ⟨ι, hι, -⟩ := (Risch.GC.C6a.checkFlat_sound q f h).2
        rw [← hι, ← hι, ← hι, map_mul]
      map_zero' := by
        obtain ⟨ι, hι, -⟩ := (Risch.GC.C6a.checkFlat_sound q f h).2
        rw [← hι, map_zero]
      map_add' x y := by
        obtain ⟨ι, hι, -⟩ := (Risch.GC.C6a.checkFlat_sound q f h).2
        rw [← hι, ← hι, ← hι, map_add] }) : NF P →+* NF (Risch.GC.C6a.flatField f)) := rfl

example : @_root_.Risch.GC.C6c.Srch.aOfY = fun {K : Type} [Field K] [DecidableEq K] (C : Curve K) (B : OrderBasis K)
    (xA yA : K) =>
  (((List.range C.n).map fun i =>
    ((List.range C.n).map fun r => (lget (B.num.getD i []) r).eval xA * yA ^ r).sum / (lget B.den i).eval xA) :
    List K) := rfl

example : @_root_.Risch.GC.C6c.Srch.curveNF = fun {P : CompPoly.Extension.ExtensionParams ℚ}
    [Fact (Irreducible P.poly)] (C : Curve) =>
  ((CM.mapC (algebraMap ℚ (NF P)) C) : Curve (NF P)) := rfl

example : @_root_.Risch.GC.C6c.Srch.baseOKNF = fun {P : CompPoly.Extension.ExtensionParams ℚ}
    [Fact (Irreducible P.poly)] (C : Curve) (B : OrderBasis) (mc : MaxCert) (δ : List ℤ) (x : ℕ) =>
  ((let q := fibFacNF (P := P) C x
  let f := Risch.GC.C6a.flattenNF q
  if h : Risch.GC.C6a.checkFlat q f = true then
    haveI := (Risch.GC.C6a.checkFlat_sound q f h).1
    let ι := embOf q f h
    let CK := CM.mapC ι (curveNF (P := P) C)
    let BK := CM.mapB ι (CM.mapB (algebraMap ℚ (NF P)) B)
    let mcK := CM.mapMC ι (CM.mapMC (algebraMap ℚ (NF P)) mc)
    let yA : NF (Risch.GC.C6a.flatField f) := NF.ofCPoly f.α
    baseCheckC CK BK mcK δ (x : NF (Risch.GC.C6a.flatField f)) yA (aOfY CK BK (x : NF _) yA)
  else false) : Bool) := rfl

example : @_root_.Risch.GC.C6c.Srch.xASearch = fun {P : CompPoly.Extension.ExtensionParams ℚ}
    [Fact (Irreducible P.poly)] (C : Curve) [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n)
    (hl : C.low.length = C.n) {B Bi : OrderBasis} {mc mci : MaxCert} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) =>
  ((Nat.find (_root_.Risch.GC.C6c.Srch.exists_baseOKNF (P := P) C hn hl hA)) : ℕ) := rfl

end C6c4Body

/-! C6c-3's statements (S1–S9; S10, S11, S11c moved to C6c-3b and S12 to C6c-4b, §28.23), the signed draft's text
(frozen-v1 `b1673d6c…`), with the draft's section variables. -/
section C6c3
open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Polynomial Risch.GC.C6c
open Risch.GC.K (DegOnePrime DegOnePrimeSystem)
open Risch.GC.C5c.OverK (redCurveK redDivK)
open Risch.GC.C5c (Kbar)
open Risch.GC.C6c.Ord

section Red
variable {K : Type} [Field K] [DecidableEq K] {W : Type} [Inhabited W]
variable (R : DegOnePrime K) [Fact R.p.Prime]

-- C6c-3-S1 (the signed draft's text, frozen-v1 `b1673d6c…`)
theorem redInst (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (δ : List ℤ) (C0 : Curve (ZMod R.p)) (hC0 : Risch.GC.C6.redCK R C = some C0)
    (hgood : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true) (hpn : C.n % R.p ≠ 0) :
    Irreducible C0.toPolyK ∧ Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0) ∧
      Irreducible (redCurveK R C).toPolyK ∧ Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C)) := by
  exact _root_.Risch.GC.C6c.Ord.redInst R C B mc Bi mci δ C0 hC0 hgood hpn

example : type_of% @redInst = type_of% @_root_.Risch.GC.C6c.Ord.redInst := rfl
#same_binders redInst _root_.Risch.GC.C6c.Ord.redInst

-- C6c-3-S5 (amended, §28.27 (A): the two-pair draft's text, d2p frozen-v1)
theorem exists_ordTestC (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (Bs : OrderBasis K) (mcs : MaxCert K) (δ : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults)
    (h : redGateC R C B mc Bi mci Bs mcs δ s m = true) :
    ∃ k, ordTestC R C B mc Bi mci Bs mcs δ s m (k + 1) = true := by
  exact _root_.Risch.GC.C6c.Ord.exists_ordTestC R C B mc Bi mci Bs mcs δ s m h

example : type_of% @exists_ordTestC = type_of% @_root_.Risch.GC.C6c.Ord.exists_ordTestC := rfl
#same_binders exists_ordTestC _root_.Risch.GC.C6c.Ord.exists_ordTestC

-- C6c-3-S6 (amended, §28.27 (A): the two-pair draft's text, d2p frozen-v1)
theorem ordC_spec (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (Bs : OrderBasis K) (mcs : MaxCert K) (δ : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults)
    (h : redGateC R C B mc Bi mci Bs mcs δ s m = true) :
    1 ≤ ordC R C B mc Bi mci Bs mcs δ s m h ∧
      ordTestC R C B mc Bi mci Bs mcs δ s m (ordC R C B mc Bi mci Bs mcs δ s m h) = true ∧
      ∀ N, 1 ≤ N → N < ordC R C B mc Bi mci Bs mcs δ s m h → ordTestC R C B mc Bi mci Bs mcs δ s m N = false := by
  exact _root_.Risch.GC.C6c.Ord.ordC_spec R C B mc Bi mci Bs mcs δ s m h

example : type_of% @ordC_spec = type_of% @_root_.Risch.GC.C6c.Ord.ordC_spec := rfl
#same_binders ordC_spec _root_.Risch.GC.C6c.Ord.ordC_spec

end Red

section Finite
variable {F : Type} [Field F] [DecidableEq F] [Finite F] [PerfectField F] (C : Curve F)
  [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc F) (FF C)]

-- C6c-3-S2 (the signed draft's text, frozen-v1 `b1673d6c…`)
theorem finite_effective (d : ℤ) :
    {E : Risch.GC.K.Divisor C | 0 ≤ E ∧ Risch.GC.C5c.Divisor.deg C E = d}.Finite := by
  exact _root_.Risch.GC.C6c.Ord.finite_effective C d

example : type_of% @finite_effective = type_of% @_root_.Risch.GC.C6c.Ord.finite_effective := rfl
#same_binders finite_effective _root_.Risch.GC.C6c.Ord.finite_effective

-- C6c-3-S3 (the signed draft's text, frozen-v1 `b1673d6c…`)
theorem torsion_of_finite {B Bi : OrderBasis F} {mc mci : MaxCert F} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) (D : Risch.GC.K.Divisor C)
    (hD : Risch.GC.C5c.Divisor.deg C D = 0) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • D) 0 φ := by
  exact _root_.Risch.GC.C6c.Ord.torsion_of_finite C hA D hD

example : type_of% @torsion_of_finite = type_of% @_root_.Risch.GC.C6c.Ord.torsion_of_finite := rfl
#same_binders torsion_of_finite _root_.Risch.GC.C6c.Ord.torsion_of_finite

end Finite

section Exact
variable {K : Type} [Field K] [DecidableEq K] {W : Type} [Inhabited W]
variable (R : DegOnePrime K) [Fact R.p.Prime]

-- C6c-3-S4 (amended, §28.27 (A): the two-pair draft's text, d2p frozen-v1)
theorem ordTestC_complete (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (Bs : OrderBasis K) (mcs : MaxCert K) (δ : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults)
    (h : redGateC R C B mc Bi mci Bs mcs δ s m = true)
    {C0 : Curve (ZMod R.p)} {B0 Bi0 Bs0 : OrderBasis (ZMod R.p)} {mc0 mci0 mcs0 : MaxCert (ZMod R.p)}
    (hred : redAll R C B mc Bi mci Bs mcs = some (C0, B0, mc0, Bi0, mci0, Bs0, mcs0))
    [Fact (Irreducible C0.toPolyK)] [Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0)]
    (D0 : Risch.GC.K.Divisor C0)
    (hD0 : ⇑D0 = Risch.GC.K.wdivFun C0 (redSuppC R C0.n mc0 mcs0 s m).1 (redSuppC R C0.n mc0 mcs0 s m).2)
    (N : ℕ) (hN : 1 ≤ N) (hpr : ∃ φ : FF C0, Risch.GC.K.PrincipalRel C0 (N • D0) 0 φ) :
    ordTestC R C B mc Bi mci Bs mcs δ s m N = true := by
  exact _root_.Risch.GC.C6c.Ord.ordTestC_complete R C B mc Bi mci Bs mcs δ s m h hred D0 hD0 N hN hpr

example : type_of% @ordTestC_complete = type_of% @_root_.Risch.GC.C6c.Ord.ordTestC_complete := rfl
#same_binders ordTestC_complete _root_.Risch.GC.C6c.Ord.ordTestC_complete

-- C6c-3-S7 (amended, §28.27 (A): the two-pair draft's text, d2p frozen-v1)
theorem ordTestC_sound (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (Bs : OrderBasis K) (mcs : MaxCert K) (δ : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults)
    (h : redGateC R C B mc Bi mci Bs mcs δ s m = true)
    {C0 : Curve (ZMod R.p)} {B0 Bi0 Bs0 : OrderBasis (ZMod R.p)} {mc0 mci0 mcs0 : MaxCert (ZMod R.p)}
    (hred : redAll R C B mc Bi mci Bs mcs = some (C0, B0, mc0, Bi0, mci0, Bs0, mcs0))
    [Fact (Irreducible C0.toPolyK)] [Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0)]
    (D0 : Risch.GC.K.Divisor C0)
    (hD0 : ⇑D0 = Risch.GC.K.wdivFun C0 (redSuppC R C0.n mc0 mcs0 s m).1 (redSuppC R C0.n mc0 mcs0 s m).2)
    (N : ℕ) (hT : ordTestC R C B mc Bi mci Bs mcs δ s m N = true) :
    ∃ φ : FF C0, Risch.GC.K.PrincipalRel C0 (N • D0) 0 φ := by
  exact _root_.Risch.GC.C6c.Ord.ordTestC_sound R C B mc Bi mci Bs mcs δ s m h hred D0 hD0 N hT

example : type_of% @ordTestC_sound = type_of% @_root_.Risch.GC.C6c.Ord.ordTestC_sound := rfl
#same_binders ordTestC_sound _root_.Risch.GC.C6c.Ord.ordTestC_sound

end Exact

section L9
variable {F F' : Type} [Field F] [DecidableEq F] [PerfectField F] [Field F'] [DecidableEq F'] [PerfectField F']

-- C6c-3-S8 (the signed draft's text, frozen-v1 `b1673d6c…`)
theorem principal_baseChange (C : Curve F) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc F) (FF C)]
    (C' : Curve F') [Fact (Irreducible C'.toPolyK)] [Algebra.IsSeparable (RatFunc F') (FF C')]
    (ιF : FF C →+* FF C') (D : Risch.GC.K.Divisor C) (E : Risch.GC.K.Divisor C')
    (hpull : ∀ Q' : Risch.GC.K.Place C', ∃ Q : Risch.GC.K.Place C,
      (∀ z, Risch.GC.K.Place.val C' Q' (ιF z) = Risch.GC.K.Place.val C Q z) ∧ E Q' = D Q)
    (N : ℕ) (φ : FF C) (h : Risch.GC.K.PrincipalRel C (N • D) 0 φ) :
    Risch.GC.K.PrincipalRel C' (N • E) 0 (ιF φ) := by
  exact _root_.Risch.GC.C6c.Ord.principal_baseChange C C' ιF D E hpull N φ h

example : type_of% @principal_baseChange = type_of% @_root_.Risch.GC.C6c.Ord.principal_baseChange := rfl
#same_binders principal_baseChange _root_.Risch.GC.C6c.Ord.principal_baseChange

-- C6c-3-S9 (the signed draft's text, frozen-v1 `b1673d6c…`)
theorem exists_ffRed (p : ℕ) [Fact p.Prime] (C0 : Curve (ZMod p)) [Fact (Irreducible C0.toPolyK)]
    [Algebra.IsSeparable (RatFunc (ZMod p)) (FF C0)]
    [Fact (Irreducible (CM.mapC (algebraMap (ZMod p) (Kbar p)) C0).toPolyK)]
    [Algebra.IsSeparable (RatFunc (Kbar p)) (FF (CM.mapC (algebraMap (ZMod p) (Kbar p)) C0))] :
    ∃ ιF : FF C0 →+* FF (CM.mapC (algebraMap (ZMod p) (Kbar p)) C0),
      RelMap0 (algebraMap (ZMod p) (Kbar p)) C0 (CM.mapC (algebraMap (ZMod p) (Kbar p)) C0) ιF ∧
      ∀ Q' : Risch.GC.K.Place (CM.mapC (algebraMap (ZMod p) (Kbar p)) C0), ∃ Q : Risch.GC.K.Place C0,
        ∀ z, Risch.GC.K.Place.val _ Q' (ιF z) = Risch.GC.K.Place.val C0 Q z := by
  exact _root_.Risch.GC.C6c.Ord.exists_ffRed p C0

example : type_of% @exists_ffRed = type_of% @_root_.Risch.GC.C6c.Ord.exists_ffRed := rfl
#same_binders exists_ffRed _root_.Risch.GC.C6c.Ord.exists_ffRed

end L9

end C6c3

/-! C6c-3's definitions, as body pins (`rfl` against verbatim copies; the body-pinning rule, §18.17): the C6c-3
definitions the nine pinned statements name that C6c-4's package does not already pin (D3a `ordTestC`, D4 `ordC`,
D5 `RelMap0`; and `goodInfCK`, new with §28.27 (A)). C6c-4's package pins the rest (`RabW`, `irrZp`, `facZp`, `redP0`, `intP`, `redPlaceAt`, `redFibre`,
`intPlace`, `intSuppC`, `redSuppC`, `redAll`, `redGateC`). Not here: the unsigned helper `hred_of_ordTestC_of`, and
definitions of other trust bases (`prinOfC`, `liftSuppC`, `precNC`, `goodRedCK`, `redCK`, `wdivFun`, …). -/
section C6c3Body
open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Polynomial Risch.GC.C6c
open Risch.GC.K (DegOnePrime DegOnePrimeSystem)
open Risch.GC.C6c.Ord

example : @_root_.Risch.GC.C6c.Ord.ordTestC = fun {K : Type} [Field K] {W : Type} [Inhabited W]
    (R : DegOnePrime K) [Fact R.p.Prime] (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K)
    (mci : MaxCert K) (Bs : OrderBasis K) (mcs : MaxCert K) (δ : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults)
    (N : ℕ) =>
  ((match redAll R C B mc Bi mci Bs mcs with
  | some (C0, B0, mc0, Bi0, mci0, Bs0, mcs0) =>
    let sm := redSuppC R C0.n mc0 mcs0 s m
    let mN := Risch.AlgC.M1.Mults.smul (N : ℤ) sm.2
    (prinOfC C0 B0 mc0 Bi0 δ (liftSuppC C0 sm.1 (precNC C0 B0 Bi0 δ sm.1 mN)) mN).isSome
  | none => false) : Bool) := rfl

example : @_root_.Risch.GC.C6c.Ord.ordC = fun {K : Type} [Field K] [DecidableEq K] {W : Type} [Inhabited W]
    (R : DegOnePrime K) [Fact R.p.Prime] (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K)
    (mci : MaxCert K) (Bs : OrderBasis K) (mcs : MaxCert K) (δ : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults)
    (h : redGateC R C B mc Bi mci Bs mcs δ s m = true) =>
  ((Nat.find (_root_.Risch.GC.C6c.Ord.exists_ordTestC R C B mc Bi mci Bs mcs δ s m h) + 1) : ℕ) := rfl

-- `goodInfCK` (new, §28.27 (A): the two-pair draft's text, d2p frozen-v1)
example : @_root_.Risch.GC.C6c.Ord.goodInfCK = fun {K : Type} [Field K] (R : DegOnePrime K) [Fact R.p.Prime]
    (C : Curve K) (Bs : OrderBasis K) (mcs : MaxCert K) =>
  ((match Risch.GC.C6.redCK R C, Risch.GC.C6.redBK R Bs, Risch.GC.C6.redMCK R mcs with
  | some C0, some Bs0, some mcs0 => Risch.GC.checkMaxAt C0.atInf Bs0 mcs0
  | _, _, _ => false) : Bool) := rfl

example : @_root_.Risch.GC.C6c.Ord.RelMap0 = fun {F F' : Type} [Field F] [Field F'] (ι : F →+* F') (C : Curve F)
    (C' : Curve F') (ιF : FF C →+* FF C') =>
  ((ιF (xF C) = xF C' ∧ ιF (yF C) = yF C' ∧
    ∀ c : F, ιF (algebraMap F (FF C) c) = algebraMap F' (FF C') (ι c)) : Prop) := rfl

end C6c3Body


end Adr65Check
