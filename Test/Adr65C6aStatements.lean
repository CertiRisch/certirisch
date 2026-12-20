import Risch

/-!
# ADR 0065 C1's statements (draft, for sign-off), machine-checked against the repository

Each copy is the proposed text, proved by the repository lemma of the same name, plus
`type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as `Test/Adr25Statements.lean`). If a
repository statement drifts from its text, this file stops compiling. Negative control:
`scripts/test_adr65c6a_statements.py`. Docstrings are not compared.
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

section C6de
open Risch CompPoly Risch.GC Risch.GC.K Risch.GC.C5c Risch.GC.C5b.OverK Risch.GC.C5c.OverK IsDedekindDomain Polynomial
open Risch.GC.K (DegOnePrime DegOnePrimeSystem pIntK leftInvPK)
open Risch.AlgC.M2 (divBCK)

local notation "tp" => CPolynomial.toPoly

-- C6-7de-T1 (the signed draft's text, §25.8, `a64cde01…`)
theorem torsion_iff_red_C_ext {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K']
    [CharZero K'] (hK : Algebra.IsAlgebraic ℚ K) [FiniteDimensional ℚ K'] (ι : K →+* K')
    (C : Curve K) [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true)
    [Fact (Irreducible (CM.mapC ι C).toPolyK)]
    (R : DegOnePrime K') [Fact R.p.Prime] (σ : K' →+* ℚ_[R.p]) (hR : R.Realizes σ) (hp2 : R.p ≠ 2)
    (hgood : Risch.GC.C6.goodRedCK R (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) (CM.mapB ι Bi) (CM.mapMC ι mci) δ
      = true)
    [Fact (Irreducible (redCurveK R (CM.mapC ι C)).toPolyK)]
    [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R (CM.mapC ι C)))]
    (xA : K') (a : List K') (hPA : checkPtAK C.n (CM.mapMC ι mc) xA a = true) (hxA : pIntK R xA = true)
    (ha : ∀ i, pIntK R (a.getD i 0) = true)
    (hD : (discBK C.n (CM.mapMC ι mc)).eval xA ≠ 0)
    (vA : HeightOneSpectrum (Risch.GC.K.OC (CM.mapC ι C))) (hvA : IsPlaceAK (CM.mapC ι C) (CM.mapB ι B) vA xA a)
    (ε : List (ZMod R.p)) (hε : checkTubeK R C.n (CM.mapMC ι mc) xA a ε = true)
    (θ : List (Poly K')) (θO : Risch.GC.K.OC (CM.mapC ι C))
    (hθO : (θO : FF (CM.mapC ι C)) = ∑ i : Fin (CM.mapC ι C).n,
      algebraMap (Polynomial K') (FF (CM.mapC ι C)) (tp (lget θ i)) * (CM.mapB ι B).elemR (CM.mapC ι C) i)
    (η : List (ZMod R.p)) (hsep : checkSepK R C.n (CM.mapMC ι mc) xA a ε θ η = true)
    (Lg : List (List K'))
    (hLg : leftInvPK R Lg (taylorCK C.n (CM.mapMC ι mc) xA a δ (genusC δ)) (genusC δ) = true)
    (D : Risch.GC.K.Divisor C) (N : ℕ) (hN : 1 ≤ N)
    (hred : ∃ φ : FF (redCurveK R (CM.mapC ι C)),
      Risch.GC.K.PrincipalRel (redCurveK R (CM.mapC ι C))
        (N • redDivK R (CM.mapC ι C) (CM.mapB ι B) (CM.mapB ι Bi) (divBCK ι C (CM.mapC ι C) D)) 0 φ) :
    (∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • D) 0 φ) ↔
      ∃ k : ℕ, 1 ≤ k ∧ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (k • D) 0 φ := by
  exact _root_.Risch.GC.C5c.OverK.torsion_iff_red_C_ext hK ι C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε hε θ θO hθO η hsep Lg hLg D N hN hred

example : type_of% @torsion_iff_red_C_ext = type_of% @_root_.Risch.GC.C5c.OverK.torsion_iff_red_C_ext := rfl
#same_binders torsion_iff_red_C_ext _root_.Risch.GC.C5c.OverK.torsion_iff_red_C_ext

-- C6-7de-E1 (the signed draft's text, §25.8, `a64cde01…`)
theorem exists_nonWeierCK {K : Type} [Field K] [DecidableEq K] [CharZero K]
    (C : Curve K) [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ} (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) :
    ∃ Rp : K[X], Rp ≠ 0 ∧ ∀ {K' : Type} [Field K'] [DecidableEq K'] [CharZero K'] (ι : K →+* K') (x₀ : K)
      (a : List K'), Rp.eval x₀ ≠ 0 → checkPtAK C.n (CM.mapMC ι mc) (ι x₀) a = true →
        (discBK C.n (CM.mapMC ι mc)).eval (ι x₀) ≠ 0 ∧
          Risch.GC.K.detK (taylorCK C.n (CM.mapMC ι mc) (ι x₀) a δ (genusC δ)) ≠ 0 := by
  exact _root_.Risch.GC.C5c.OverK.exists_nonWeierCK C hn hl hA

example : type_of% @exists_nonWeierCK = type_of% @_root_.Risch.GC.C5c.OverK.exists_nonWeierCK := rfl
#same_binders exists_nonWeierCK _root_.Risch.GC.C5c.OverK.exists_nonWeierCK

-- C6-7de-E2 (the signed draft's text, §25.8, `a64cde01…`)
theorem exists_basePointK {K : Type} [Field K] [DecidableEq K] [CharZero K]
    (C : Curve K) [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (x₀ : K) :
    ∃ (K' : Type) (_ : Field K') (_ : DecidableEq K') (_ : CharZero K') (ι : K →+* K'),
      (letI := ι.toAlgebra; Module.Finite K K') ∧
        ∃ a : List K', checkPtAK C.n (CM.mapMC ι mc) (ι x₀) a = true := by
  exact _root_.Risch.GC.C5c.OverK.exists_basePointK C hA x₀

example : type_of% @exists_basePointK = type_of% @_root_.Risch.GC.C5c.OverK.exists_basePointK := rfl
#same_binders exists_basePointK _root_.Risch.GC.C5c.OverK.exists_basePointK

-- C6-7de-E3 (the signed draft's text, §25.8, `a64cde01…`)
theorem exists_placeAK {K : Type} [Field K] [DecidableEq K] [CharZero K]
    (C : Curve K) [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (xA : K) (a : List K)
    (hPA : checkPtAK C.n mc xA a = true) :
    ∃ vA : HeightOneSpectrum (Risch.GC.K.OC C), IsPlaceAK C B vA xA a := by
  exact _root_.Risch.GC.C5c.OverK.exists_placeAK C hA xA a hPA

example : type_of% @exists_placeAK = type_of% @_root_.Risch.GC.C5c.OverK.exists_placeAK := rfl
#same_binders exists_placeAK _root_.Risch.GC.C5c.OverK.exists_placeAK

-- C6-7de-E4 (the signed draft's text, §25.8, `a64cde01…`)
theorem exists_leftInv_cofinite {K : Type} [Field K] [DecidableEq K] [CharZero K] (Dsys : DegOnePrimeSystem K)
    (m n : ℕ) (mc : MaxCert K) (xA : K) (a : List K) (δ : List ℤ) (hδ : δ.length = n)
    (hdet : Risch.GC.K.detK (taylorCK n mc xA a δ (genusC δ)) ≠ 0) :
    ∃ B₀ : ℕ, ∀ b, B₀ ≤ b → ∃ L, leftInvPK (Dsys.find b m) L (taylorCK n mc xA a δ (genusC δ)) (genusC δ) = true := by
  exact _root_.Risch.GC.C5c.OverK.exists_leftInv_cofinite Dsys m n mc xA a δ hδ hdet

example : type_of% @exists_leftInv_cofinite = type_of% @_root_.Risch.GC.C5c.OverK.exists_leftInv_cofinite := rfl
#same_binders exists_leftInv_cofinite _root_.Risch.GC.C5c.OverK.exists_leftInv_cofinite

-- C6-7de-E5′ (the signed draft's text, §25.8, `a64cde01…`)
theorem deg_divBCK {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K'] [CharZero K']
    (hK : Algebra.IsAlgebraic ℚ K) [FiniteDimensional ℚ K'] (ι : K →+* K')
    (C : Curve K) [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true)
    (C' : Curve K') [Fact (Irreducible C'.toPolyK)] (hC : C'.n = C.n ∧ C'.low = C.low.map (CPolynomial.mapRingHom ι))
    (D : Risch.GC.K.Divisor C) :
    Divisor.deg C' (divBCK ι C C' D) = Divisor.deg C D := by
  exact _root_.Risch.GC.C5c.OverK.deg_divBCK hK ι C hA C' hC D

example : type_of% @deg_divBCK = type_of% @_root_.Risch.GC.C5c.OverK.deg_divBCK := rfl
#same_binders deg_divBCK _root_.Risch.GC.C5c.OverK.deg_divBCK

end C6de

section C6a
open CompPoly Risch Risch.NumField Polynomial Risch.GC.C6a
local notation "tp" => CPolynomial.toPoly

variable {P : CompPoly.Extension.ExtensionParams ℚ}

-- C6a-1 soundness (the signed draft's text, §26.9, `64b5cfcf…`)
theorem checkFlat_sound [Fact (Irreducible P.poly)] (q : Poly (NF P)) (f : Flat) (h : checkFlat q f = true) :
    Fact (Irreducible (flatField f).poly) ∧
      ∃ ι : NF P →+* NF (flatField f), (∀ x, ι x = embNF (NF.ofCPoly f.β) x) ∧
        ι NF.gen = NF.ofCPoly f.β ∧ ((tp q).map ι).eval (NF.ofCPoly f.α) = 0 := by
  exact _root_.Risch.GC.C6a.checkFlat_sound q f h

example : type_of% @checkFlat_sound = type_of% @_root_.Risch.GC.C6a.checkFlat_sound := rfl
#same_binders checkFlat_sound _root_.Risch.GC.C6a.checkFlat_sound

-- C6a-1 completeness (D-C6a-3) (the signed draft's text, §26.9, `64b5cfcf…`)
theorem checkFlat_flattenNF [Fact (Irreducible P.poly)] (q : Poly (NF P)) (hm : q.leadingCoeff = 1)
    (hirr : Irreducible (tp q)) : checkFlat q (flattenNF q) = true := by
  exact _root_.Risch.GC.C6a.checkFlat_flattenNF q hm hirr

example : type_of% @checkFlat_flattenNF = type_of% @_root_.Risch.GC.C6a.checkFlat_flattenNF := rfl
#same_binders checkFlat_flattenNF _root_.Risch.GC.C6a.checkFlat_flattenNF

end C6a

section C6aT
open CompPoly Risch Risch.NumField Polynomial Risch.GC.C6a
open Risch.GC.C5b.OverK Risch.GC.C5c.OverK Risch.AlgC.M4.P2 Risch.G5.K Risch.GC.K
open Risch.GC.C5b (holoIdxC)
local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

-- C6a-2 (the signed draft's text, §26.9, `64b5cfcf…`)
theorem yA_eq_of_check {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K}
    {δ : List ℤ} (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (xA : K) (a : List K)
    (hPA : checkPtAK C.n mc xA a = true) (yA' : K) (hy : checkYA C B xA a yA' = true)
    (hg : genericA C B mc xA yA' = true) : yA' = yA hA xA a hPA := by
  exact _root_.Risch.GC.C6a.yA_eq_of_check hA xA a hPA yA' hy hg

example : type_of% @yA_eq_of_check = type_of% @_root_.Risch.GC.C6a.yA_eq_of_check := rfl
#same_binders yA_eq_of_check _root_.Risch.GC.C6a.yA_eq_of_check

-- C6a-2 (C6-8) (the signed draft's text, §26.9, `64b5cfcf…`)
theorem taylorCKc_eq {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K}
    {δ : List ℤ} (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (xA : K) (a : List K)
    (hPA : checkPtAK C.n mc xA a = true) (yA' : K) (hy : checkYA C B xA a yA' = true)
    (hg : genericA C B mc xA yA' = true) (d : ℕ) :
    taylorCKc C B mc xA yA' δ d = taylorCK C.n mc xA a δ d := by
  exact _root_.Risch.GC.C6a.taylorCKc_eq hA xA a hPA yA' hy hg d

example : type_of% @taylorCKc_eq = type_of% @_root_.Risch.GC.C6a.taylorCKc_eq := rfl
#same_binders taylorCKc_eq _root_.Risch.GC.C6a.taylorCKc_eq

-- C6a-2 (the signed draft's text, §26.9, `64b5cfcf…`)
theorem genericA_of_nonWeier {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K}
    {mc mci : MaxCert K} {δ : List ℤ} (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) :
    ∃ Rg : K[X], Rg ≠ 0 ∧ ∀ (xA : K) (a : List K) (hPA : checkPtAK C.n mc xA a = true), Rg.eval xA ≠ 0 →
      genericA C B mc xA (yA hA xA a hPA) = true ∧ checkYA C B xA a (yA hA xA a hPA) = true := by
  exact _root_.Risch.GC.C6a.genericA_of_nonWeier hA

example : type_of% @genericA_of_nonWeier = type_of% @_root_.Risch.GC.C6a.genericA_of_nonWeier := rfl
#same_binders genericA_of_nonWeier _root_.Risch.GC.C6a.genericA_of_nonWeier

end C6aT

/-! C6a's definitions, as body pins (`rfl` against verbatim copies; the body-pinning rule, §18.17): the ten C6a
definitions the five pinned theorems name or unfold to (`evalQ`, `embNF`, `mapNF`, `flatField`, `checkFlat`,
`flattenNF`, `madjK`, `checkYA`, `genericA`, `taylorCKc`), and the K-level class C definitions their statements name
(`trMK`, `discBK`, `checkPtAK`, `atAK`, `branchCK`, `taylorCK`, `yA`). -/
section C6aBody
open CompPoly Risch Risch.NumField Polynomial Risch.GC.C6a
open Risch.GC.C5b.OverK Risch.GC.C5c.OverK Risch.AlgC.M4.P2 Risch.G5.K Risch.GC.K Risch.GC
open Risch.GC.C5b (holoIdxC TabAlg)
local notation "tp" => CPolynomial.toPoly

example : @_root_.Risch.GC.C6a.evalQ = fun  {Q : CompPoly.Extension.ExtensionParams ℚ} (p : PQ) (β : NF Q) =>
  ((((List.range (p.natDegree + 1)).map fun i => NF.ofRat (p.coeff i) * β ^ i).sum) : NF Q) := rfl

example : @_root_.Risch.GC.C6a.embNF = fun {P : CompPoly.Extension.ExtensionParams ℚ} {Q : CompPoly.Extension.ExtensionParams ℚ} (β : NF Q) (x : NF P) =>
  ((evalQ x.toCPoly β) : NF Q) := rfl

example : @_root_.Risch.GC.C6a.mapNF = fun {P : CompPoly.Extension.ExtensionParams ℚ} {Q : CompPoly.Extension.ExtensionParams ℚ} (β : NF Q) (q : Poly (NF P)) =>
  ((((List.range (q.natDegree + 1)).map fun k => CPolynomial.C (embNF β (q.coeff k)) * (CPolynomial.X : Poly (NF Q)) ^ k).sum) : Poly (NF Q)) := rfl

example : @_root_.Risch.GC.C6a.flatField = fun  (f : Flat) =>
  ((if h : 2 ≤ f.M.natDegree then nfParams f.M h else nfParams (pX ^ 2 + 1) Risch.AlgC.M2.two_le_natDegree_sq_add_one) : CompPoly.Extension.ExtensionParams ℚ) := rfl

example : @_root_.Risch.GC.C6a.checkFlat = fun {P : CompPoly.Extension.ExtensionParams ℚ} (q : Poly (NF P)) (f : Flat) =>
  ((decide (2 ≤ f.M.natDegree) && f.M.leadingCoeff == 1 && checkIrrZ f.M (Risch.AlgC.zcertOf f.M) &&
    evalQ (modulusC P) (NF.ofCPoly f.β : NF (flatField f)) == 0 &&
    (mapNF (NF.ofCPoly f.β : NF (flatField f)) q).eval (NF.ofCPoly f.α) == 0) : Bool) := rfl

example : @_root_.Risch.GC.C6a.flattenNF = fun {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)] (q : Poly (NF P)) =>
  ((let s : ℕ := Risch.AlgC.F2.findShift q (Risch.AlgC.F2.shiftBound q)
  let M := Risch.AlgC.F2.normQ (Risch.AlgC.F2.shiftNF (s : ℚ) q)
  if hM : 2 ≤ M.natDegree ∧ checkIrrZ M (Risch.AlgC.zcertOf M) = true then
    haveI : Fact (Irreducible (nfParams M hM.1).poly) := fact_irreducible_of_checkIrrZ M hM.1 _ hM.2
    let γ : NF (nfParams M hM.1) := NF.gen
    let liftW : PQ → Poly (NF (nfParams M hM.1)) := fun p =>
      ((List.range (p.natDegree + 1)).map fun i => CPolynomial.C (NF.ofRat (p.coeff i) : NF (nfParams M hM.1)) * (CPolynomial.X : Poly (NF (nfParams M hM.1))) ^ i).sum
    let lin : Poly (NF (nfParams M hM.1)) := CPolynomial.C γ - CPolynomial.C (NF.ofRat (s : ℚ) : NF (nfParams M hM.1)) * (CPolynomial.X : Poly (NF (nfParams M hM.1)))
    let qW := ((List.range (q.natDegree + 1)).map fun k => liftW (q.coeff k).toCPoly * lin ^ k).sum
    let g := (CPolynomial.normXgcd (liftW (modulusC P)) qW).1
    let β : NF (nfParams M hM.1) := -(g.coeff 0) / g.coeff 1
    ⟨M, β.toCPoly, (γ - NF.ofRat (s : ℚ) * β).toCPoly⟩
  else ⟨M, 0, 0⟩) : Flat) := rfl

example : @_root_.Risch.GC.C6a.madjK = fun {K : Type} [Field K] [DecidableEq K] (A : Mat K) (n i j : ℕ) =>
  (((if (i + j) % 2 = 0 then (1 : Poly K) else -1) * detAux (mget A) ((List.range n).erase j) ((List.range n).erase i)) : Poly K) := rfl

example : @_root_.Risch.GC.C6a.checkYA = fun {K : Type} [Field K] [DecidableEq K] (C : Curve K) (B : OrderBasis K) (xA : K) (a : List K) (yA : K) =>
  (((Risch.AlgC.M4.P2.evalK (csC C) xA yA == 0) &&
  (List.range C.n).all fun i =>
    (lget B.den i).eval xA * a.getD i 0 ==
      ((List.range C.n).map fun r => (lget (B.num.getD i []) r).eval xA * yA ^ r).sum) : Bool) := rfl

example : @_root_.Risch.GC.C6a.genericA = fun {K : Type} [Field K] [DecidableEq K] (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (xA yA : K) =>
  (((List.range C.n).all (fun j => (lget B.den j).eval xA != 0) && (discBK C.n mc).eval xA != 0 &&
    sgetK (sBivK 1 (csD (csC C)) (xsK xA) [yA]) 0 != 0) : Bool) := rfl

example : @_root_.Risch.GC.C6a.taylorCKc = fun {K : Type} [Field K] [DecidableEq K] (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (xA yA : K) (δ : List ℤ) (d : ℕ) =>
  ((let n := C.n
  let xs := xsK xA
  let fy := sgetK (sBivK 1 (csD (csC C)) xs [yA]) 0
  let Y := branchK d (csC C) xA yA fy
  let W : ℕ → List K := fun j =>
    sMulK d ((List.range n).foldl (fun acc r =>
        sAddK d acc (sMulK d (sPolyK d (lget (B.num.getD j []) r) xs) (sPowK d Y r))) (sConstK d 0))
      (sInvK d (sPolyK d (lget B.den j) xs))
  let Dinv := sInvK d (sPolyK d (discBK n mc) xs)
  (holoIdxC n δ).map fun ia => (List.range d).map fun k =>
    sgetK (sMulK d (sMulK d (sPowK d xs ia.2)
      ((List.range n).foldl (fun acc j => sAddK d acc (sMulK d (sPolyK d (madjK (trMK mc n) n ia.1 j) xs) (W j)))
        (sConstK d 0))) Dinv) k) : List (List K)) := rfl

example : @_root_.Risch.GC.C5b.OverK.trMK = fun {K : Type} [Field K] [DecidableEq K] (c : MaxCert K) (n : ℕ) =>
  ((List.map (fun i => List.map (fun j => (List.map (fun k => m3 c i j k *
    lget (List.map (fun k => (List.map (fun j => m3 c k j j) (List.range n)).sum) (List.range n)) k)
      (List.range n)).sum) (List.range n)) (List.range n)) : Mat K) := rfl

example : @_root_.Risch.GC.C5b.OverK.discBK = fun {K : Type} [Field K] [DecidableEq K] (n : ℕ) (mc : MaxCert K) =>
  ((mdet (trMK mc n) n) : Poly K) := rfl

example : @_root_.Risch.GC.C5b.OverK.checkPtAK = fun {K : Type} [Field K] [DecidableEq K] (n : ℕ) (mc : MaxCert K) (xA : K) (a : List K) =>
  ((a.length == n && a.getD 0 0 == 1 &&
  (List.range n).all fun i => (List.range n).all fun j =>
    a.getD i 0 * a.getD j 0 == ((List.range n).map fun k => (m3 mc i j k).eval xA * a.getD k 0).sum) : Bool) := rfl

example : @_root_.Risch.GC.C5b.OverK.atAK = fun {K : Type} [Field K] (xA : K) (c : Polynomial K) =>
  ((c.eval₂ PowerSeries.C (PowerSeries.C xA + PowerSeries.X)) : PowerSeries K) := rfl

open Classical in
example : @_root_.Risch.GC.C5b.OverK.branchCK = fun {K : Type} [Field K] (n : ℕ) (mc : MaxCert K) (xA : K) (a : List K) =>
  ((if h : ∃ W : Fin n → PowerSeries K, (∀ i, PowerSeries.constantCoeff (W i) = a.getD i 0) ∧
      (∀ h0 : 0 < n, W ⟨0, h0⟩ = 1) ∧
      ∀ i j : Fin n, W i * W j = ∑ k : Fin n, atAK xA (tp (m3 mc i j k)) * W k then h.choose else 0) : Fin n → PowerSeries K) := rfl

example : @_root_.Risch.GC.C5b.OverK.taylorCK = fun {K : Type} [Field K] [DecidableEq K] (n : ℕ) (mc : MaxCert K) (xA : K) (a : List K) (δ : List ℤ) (d : ℕ) =>
  (((holoIdxC n δ).map fun ia => (List.range d).map fun k =>
    PowerSeries.coeff k ((PowerSeries.C xA + PowerSeries.X) ^ ia.2 *
      (∑ j : Fin n, if h : ia.1 < n then atAK xA ((Risch.GC.K.toMat (trMK mc n) n).adjugate ⟨ia.1, h⟩ j) *
        branchCK n mc xA a j else 0) * (atAK xA (tp (discBK n mc)))⁻¹)) : List (List K)) := rfl

example : @_root_.Risch.GC.C5c.OverK.yA = fun {K : Type} [Field K] [DecidableEq K] [CharZero K] {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true) (xA : K) (a : List K)
    (hPA : checkPtAK C.n mc xA a = true) =>
  ((chiA hA xA a hPA ⟨yF C, yF_mem_OC⟩) : K) := rfl

end C6aBody

section C6a3
open Polynomial CompPoly Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P6 Risch.AlgC.M4.P8
open IsDedekindDomain Risch.NumField Risch.GC.C6a Risch

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
  {W₀ : Type} [Inhabited W₀]

-- C6a-3 (the signed draft's text, §27.9, `4f4df082…`)
theorem mapC_rat (C : Curve) : CM.mapC (Rat.castHom K) C = C.baseChange K := by
  exact _root_.Risch.GC.C6a.mapC_rat C

example : type_of% @mapC_rat = type_of% @_root_.Risch.GC.C6a.mapC_rat := rfl
#same_binders mapC_rat _root_.Risch.GC.C6a.mapC_rat

-- C6a-3 (the signed draft's text, §27.9, `4f4df082…`)
theorem mapB_rat (B : OrderBasis) : CM.mapB (Rat.castHom K) B = OrderBasis.bc (K := K) B := by
  exact _root_.Risch.GC.C6a.mapB_rat B

example : type_of% @mapB_rat = type_of% @_root_.Risch.GC.C6a.mapB_rat := rfl
#same_binders mapB_rat _root_.Risch.GC.C6a.mapB_rat

-- C6a-3 (the signed draft's text, §27.9, `4f4df082…`)
theorem mapMC_rat (mc : MaxCert) : CM.mapMC (Rat.castHom K) mc = MaxCert.bc (K := K) mc := by
  exact _root_.Risch.GC.C6a.mapMC_rat mc

example : type_of% @mapMC_rat = type_of% @_root_.Risch.GC.C6a.mapMC_rat := rfl
#same_binders mapMC_rat _root_.Risch.GC.C6a.mapMC_rat

-- C6a-3 (the signed draft's text, §27.9, `4f4df082…`)
theorem basisFacts_bcC (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    {B Bi : OrderBasis} {mc mci : MaxCert} (hB : checkMax C B mc = true)
    (hBi : checkMaxAt C.atInf Bi mci = true) :
    Risch.GC.K.BasisFacts (C.baseChange K) (OrderBasis.bc B) (MaxCert.bc mc) ∧
      Risch.GC.K.BasisFacts (C.baseChange K).atInf (OrderBasis.bc Bi) (MaxCert.bc mci) := by
  exact _root_.Risch.GC.C6a.basisFacts_bcC C hB hBi

example : type_of% @basisFacts_bcC = type_of% @_root_.Risch.GC.C6a.basisFacts_bcC := rfl
#same_binders basisFacts_bcC _root_.Risch.GC.C6a.basisFacts_bcC

-- C6a-3 (the signed draft's text, §27.9, `4f4df082…`)
theorem span_bcC (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    {B : OrderBasis} {mc : MaxCert} (hB : checkMax C B mc = true) :
    (OrderBasis.bc (K := K) B).span (C.baseChange K) =
      (integralClosure (Polynomial K) (FF (C.baseChange K))).toSubmodule := by
  exact _root_.Risch.GC.C6a.span_bcC C hB

example : type_of% @span_bcC = type_of% @_root_.Risch.GC.C6a.span_bcC := rfl
#same_binders span_bcC _root_.Risch.GC.C6a.span_bcC

-- C6a-3 (the signed draft's text, §27.9, `4f4df082…`)
theorem place_complete_C (hK : Algebra.IsAlgebraic ℚ K) (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W)
    (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (B : OrderBasis) (mc : MaxCert) (hmax : Risch.GC.K.BasisFacts C B mc)
    (hsp : B.span C = (integralClosure (Polynomial ℚ) (FF C)).toSubmodule)
    (hmaxK : Risch.GC.K.BasisFacts (C.baseChange K) (OrderBasis.bc B) (MaxCert.bc mc))
    (hspK : (OrderBasis.bc (K := K) B).span (C.baseChange K) =
      (integralClosure (Polynomial K) (FF (C.baseChange K))).toSubmodule) :
    CompleteBC S₀ S C B := by
  exact _root_.Risch.GC.C6a.place_complete_C hK S₀ S C B mc hmax hsp hmaxK hspK

example : type_of% @place_complete_C = type_of% @_root_.Risch.GC.C6a.place_complete_C := rfl
#same_binders place_complete_C _root_.Risch.GC.C6a.place_complete_C

-- C6a-3 (the signed draft's text, §27.9, `4f4df082…`)
theorem place_distinct_C (hK : Algebra.IsAlgebraic ℚ K) (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W)
    (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (B : OrderBasis) (mc : MaxCert) (hmax : Risch.GC.K.BasisFacts C B mc)
    (hsp : B.span C = (integralClosure (Polynomial ℚ) (FF C)).toSubmodule)
    (hmaxK : Risch.GC.K.BasisFacts (C.baseChange K) (OrderBasis.bc B) (MaxCert.bc mc))
    (hspK : (OrderBasis.bc (K := K) B).span (C.baseChange K) =
      (integralClosure (Polynomial K) (FF (C.baseChange K))).toSubmodule) :
    DistinctBC S₀ S C B := by
  exact _root_.Risch.GC.C6a.place_distinct_C hK S₀ S C B mc hmax hsp hmaxK hspK

example : type_of% @place_distinct_C = type_of% @_root_.Risch.GC.C6a.place_distinct_C := rfl
#same_binders place_distinct_C _root_.Risch.GC.C6a.place_distinct_C

-- C6a-3 (the signed draft's text, §27.9, `4f4df082…`)
theorem b2_local_gen (hK : Algebra.IsAlgebraic ℚ K) (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W)
    (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (B : OrderBasis) (mc : MaxCert) (hmax : Risch.GC.K.BasisFacts C B mc)
    (hmaxK : Risch.GC.K.BasisFacts (C.baseChange K) (OrderBasis.bc B) (MaxCert.bc mc))
    (hc : CompleteBC S₀ S C B) (hd : DistinctBC S₀ S C B)
    (hspK : (OrderBasis.bc (K := K) B).span (C.baseChange K) =
      (integralClosure (Polynomial K) (FF (C.baseChange K))).toSubmodule)
    (π : PQ) (w : Risch.GC.K.PlaceWK ℚ W₀) (hw : Risch.GC.K.checkPlaceK S₀ C B π w = true)
    (P : HeightOneSpectrum (Risch.GC.OC C)) (hP : Risch.GC.K.PlaceIs C w P.asIdeal)
    (μs : List (Poly K)) (hprod : CPolynomial.toPoly (mapP w.μ) = (μs.map CPolynomial.toPoly).prod)
    (hcop : ∀ a ∈ μs, ∀ b ∈ μs, a ≠ b → IsCoprime (CPolynomial.toPoly a) (CPolynomial.toPoly b))
    (πj : Poly K → Poly K)
    (hμk : ∀ μk ∈ μs, μk.leadingCoeff = 1) (hμkirr : ∀ μk ∈ μs, Irreducible (CPolynomial.toPoly μk))
    (hπj : ∀ μk ∈ μs, (πj μk).leadingCoeff = 1)
    (hπjirr : ∀ μk ∈ μs, Irreducible (CPolynomial.toPoly (πj μk)))
    (hroot : ∀ μk ∈ μs, nred μk (sevalQ μk 1 (πj μk) [mapP w.α]).head! = 0) :
    (∀ μk ∈ μs, ∃ Qh : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K)),
        LiesOver C K (.inl Qh) (.inl P) 1 ∧
        ∀ Q' : Ideal (Risch.GC.K.OC (C.baseChange K)),
          Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (πj μk)) Q' ↔ Q' = Qh.asIdeal) ∧
    (∀ (Q' : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))) (e : ℕ),
        LiesOver C K (.inl Q') (.inl P) e →
        ∃ μk ∈ μs, Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (πj μk)) Q'.asIdeal) ∧
    (∀ μk ∈ μs, ∀ μk' ∈ μs, ∀ Q' : Ideal (Risch.GC.K.OC (C.baseChange K)),
        Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (πj μk)) Q' →
        Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk' (πj μk')) Q' → μk = μk') := by
  exact _root_.Risch.GC.C6a.b2_local_gen hK S₀ S C B mc hmax hmaxK hc hd hspK π w hw P hP μs hprod hcop πj hμk hμkirr hπj hπjirr hroot

example : type_of% @b2_local_gen = type_of% @_root_.Risch.GC.C6a.b2_local_gen := rfl
#same_binders b2_local_gen _root_.Risch.GC.C6a.b2_local_gen

-- C6a-3 (the signed draft's text, §27.9, `4f4df082…`)
theorem b2_local_w_gen (hK : Algebra.IsAlgebraic ℚ K) (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W)
    (Fs : FactorSystem K)
    (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (B : OrderBasis) (mc : MaxCert) (hmax : Risch.GC.K.BasisFacts C B mc)
    (hmaxK : Risch.GC.K.BasisFacts (C.baseChange K) (OrderBasis.bc B) (MaxCert.bc mc))
    (hc : CompleteBC S₀ S C B) (hd : DistinctBC S₀ S C B)
    (hspK : (OrderBasis.bc (K := K) B).span (C.baseChange K) =
      (integralClosure (Polynomial K) (FF (C.baseChange K))).toSubmodule)
    (π : PQ) (w : Risch.GC.K.PlaceWK ℚ W₀) (hw : Risch.GC.K.checkPlaceK S₀ C B π w = true)
    (P : HeightOneSpectrum (Risch.GC.OC C)) (hP : Risch.GC.K.PlaceIs C w P.asIdeal) :
    (∀ μk ∈ b2_facs Fs (mapP w.μ), ∃ Qh : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K)),
        LiesOver C K (.inl Qh) (.inl P) 1 ∧
        ∀ Q' : Ideal (Risch.GC.K.OC (C.baseChange K)),
          Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (b2_piOf Fs π w.α μk)) Q' ↔
            Q' = Qh.asIdeal) ∧
    (∀ (Q' : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))) (e : ℕ),
        LiesOver C K (.inl Q') (.inl P) e →
        ∃ μk ∈ b2_facs Fs (mapP w.μ), Risch.GC.K.PlaceIs (C.baseChange K)
          (PlaceWK.bcAt S w μk (b2_piOf Fs π w.α μk)) Q'.asIdeal) ∧
    (∀ μk ∈ b2_facs Fs (mapP w.μ), ∀ μk' ∈ b2_facs Fs (mapP w.μ),
        ∀ Q' : Ideal (Risch.GC.K.OC (C.baseChange K)),
        Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (b2_piOf Fs π w.α μk)) Q' →
        Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk' (b2_piOf Fs π w.α μk')) Q' →
          μk = μk') := by
  exact _root_.Risch.GC.C6a.b2_local_w_gen hK S₀ S Fs C B mc hmax hmaxK hc hd hspK π w hw P hP

example : type_of% @b2_local_w_gen = type_of% @_root_.Risch.GC.C6a.b2_local_w_gen := rfl
#same_binders b2_local_w_gen _root_.Risch.GC.C6a.b2_local_w_gen

-- C6a-3 (the signed draft's text, §27.9, `4f4df082…`)
theorem b2_fibre_ok_gen (hK : Algebra.IsAlgebraic ℚ K) (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W)
    (Fs : FactorSystem K)
    (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (hn : 2 ≤ C.n) (B : OrderBasis) (mc : MaxCert) (hB0 : Risch.GC.K.BasisFacts C B mc)
    (hBK : Risch.GC.K.BasisFacts (C.baseChange K) (OrderBasis.bc B) (MaxCert.bc mc))
    (hc : CompleteBC S₀ S C B) (hd : DistinctBC S₀ S C B)
    (hspK : (OrderBasis.bc (K := K) B).span (C.baseChange K) =
      (integralClosure (Polynomial K) (FF (C.baseChange K))).toSubmodule)
    (fw : Risch.GC.K.FibreWK ℚ W₀) (ms : List ℤ) (hlen : ms.length = fw.places.length)
    (hfw : Risch.GC.K.checkFibreK S₀ C B fw = true)
    (πj : Poly K) (hπj : πj ∈ b2_facs Fs (mapP fw.π)) :
    ∃ sep, Risch.GC.K.checkFibreK S (C.baseChange K) (OrderBasis.bc B)
      ⟨πj, (b2_H S Fs (fw, ms) πj).map Prod.fst, sep⟩ = true := by
  exact _root_.Risch.GC.C6a.b2_fibre_ok_gen hK S₀ S Fs C hn B mc hB0 hBK hc hd hspK fw ms hlen hfw πj hπj

example : type_of% @b2_fibre_ok_gen = type_of% @_root_.Risch.GC.C6a.b2_fibre_ok_gen := rfl
#same_binders b2_fibre_ok_gen _root_.Risch.GC.C6a.b2_fibre_ok_gen

-- C6a-3 (the signed draft's text, §27.9, `4f4df082…`)
theorem sepFK_fibre_ok_gen (hK : Algebra.IsAlgebraic ℚ K) (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W)
    (Fs : FactorSystem K) (C : Curve) [Fact (Irreducible C.toPolyK)]
    [Fact (Irreducible (C.baseChange K).toPolyK)]
    (hn : 2 ≤ C.n) (B : OrderBasis) (mc : MaxCert) (hB0 : Risch.GC.K.BasisFacts C B mc)
    (hBK : Risch.GC.K.BasisFacts (C.baseChange K) (OrderBasis.bc B) (MaxCert.bc mc))
    (hc : CompleteBC S₀ S C B) (hd : DistinctBC S₀ S C B)
    (hspK : (OrderBasis.bc (K := K) B).span (C.baseChange K) =
      (integralClosure (Polynomial K) (FF (C.baseChange K))).toSubmodule)
    (z : Risch.GC.K.FibreWK ℚ W₀ × List ℤ) (hlen : z.2.length = z.1.places.length)
    (hfw : Risch.GC.K.checkFibreK S₀ C B z.1 = true)
    (πj : Poly K) (hπj : πj ∈ b2_facs Fs (mapP z.1.π)) :
    Risch.GC.K.checkFibreK S (C.baseChange K) (OrderBasis.bc B)
      ⟨πj, (b2_H S Fs z πj).map Prod.fst, sepFK Fs C.n (MaxCert.bc mc) z πj⟩ = true := by
  exact _root_.Risch.GC.C6a.sepFK_fibre_ok_gen hK S₀ S Fs C hn B mc hB0 hBK hc hd hspK z hlen hfw πj hπj

example : type_of% @sepFK_fibre_ok_gen = type_of% @_root_.Risch.GC.C6a.sepFK_fibre_ok_gen := rfl
#same_binders sepFK_fibre_ok_gen _root_.Risch.GC.C6a.sepFK_fibre_ok_gen

-- C6a-3 (the signed draft's text, §27.9, `4f4df082…`)
theorem suppFacts_bcSupp (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ)
    [Fact (Irreducible P.poly)] (S₀ : IrrCertSystem ℚ W₀) (C : Curve) [Fact (Irreducible C.toPolyK)]
    [Fact (Irreducible (C.baseChange (NF P)).toPolyK)] (hn : 2 ≤ C.n) {B Bi : OrderBasis} {mc mci : MaxCert}
    (hB : checkMax C B mc = true) (hBi : checkMaxAt C.atInf Bi mci = true)
    (s : Risch.GC.K.WSuppK ℚ W₀) (hs : Risch.GC.K.SuppFacts S₀ C B mc Bi mci s) :
    Risch.GC.K.SuppFacts (F P).toIrrCert (C.baseChange (NF P)) (OrderBasis.bc B) (MaxCert.bc mc)
      (OrderBasis.bc Bi) (MaxCert.bc mci) (bcSupp F P C mc mci s) := by
  exact _root_.Risch.GC.C6a.suppFacts_bcSupp F P S₀ C hn hB hBi s hs

example : type_of% @suppFacts_bcSupp = type_of% @_root_.Risch.GC.C6a.suppFacts_bcSupp := rfl
#same_binders suppFacts_bcSupp _root_.Risch.GC.C6a.suppFacts_bcSupp

-- C6a-3 (the signed draft's text, §27.9, `4f4df082…`)
theorem listed_bcSupp (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ)
    [Fact (Irreducible P.poly)] (S₀ : IrrCertSystem ℚ W₀) (C : Curve) [Fact (Irreducible C.toPolyK)]
    [Fact (Irreducible (C.baseChange (NF P)).toPolyK)] (hn : 2 ≤ C.n) {B Bi : OrderBasis} {mc mci : MaxCert}
    (hB : checkMax C B mc = true) (hBi : checkMaxAt C.atInf Bi mci = true)
    (s : Risch.GC.K.WSuppK ℚ W₀) (hs : Risch.GC.K.SuppFacts S₀ C B mc Bi mci s) (g : PQ)
    (hcov : ∀ v : HeightOneSpectrum (Risch.GC.OC C),
      algebraMap (Polynomial ℚ) (Risch.GC.OC C) (CPolynomial.toPoly g) ∈ v.asIdeal →
        ∃ fw ∈ s.fins, ∃ w ∈ fw.places, Risch.GC.K.PlaceIs C w v.asIdeal)
    (Q' : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange (NF P))))
    (hQ' : algebraMap (Polynomial (NF P)) (Risch.GC.K.OC (C.baseChange (NF P)))
      ((CPolynomial.toPoly g).map (algebraMap ℚ (NF P))) ∈ Q'.asIdeal) :
    ∃ fK ∈ (bcSupp F P C mc mci s).fins, ∃ wK ∈ fK.places,
      Risch.GC.K.PlaceIs (C.baseChange (NF P)) wK Q'.asIdeal := by
  exact _root_.Risch.GC.C6a.listed_bcSupp F P S₀ C hn hB hBi s hs g hcov Q' hQ'

example : type_of% @listed_bcSupp = type_of% @_root_.Risch.GC.C6a.listed_bcSupp := rfl
#same_binders listed_bcSupp _root_.Risch.GC.C6a.listed_bcSupp

end C6a3

/-! C6a-3's definitions, as body pins (the body-pinning rule, §18.17). -/
section C6a3Body
open Polynomial CompPoly Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P6 Risch.AlgC.M4.P8
open IsDedekindDomain Risch.NumField Risch.GC.C6a Risch

example : @_root_.Risch.GC.C6a.CompleteBC = fun {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} {W₀ : Type} (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W) (C : Curve) [Fact (Irreducible C.toPolyK)]
    [Fact (Irreducible (C.baseChange K).toPolyK)] (B : OrderBasis) =>
  ((∀ (π : PQ) (w : Risch.GC.K.PlaceWK ℚ W₀), Risch.GC.K.checkPlaceK S₀ C B π w = true →
    ∀ (P : HeightOneSpectrum (Risch.GC.OC C)), Risch.GC.K.PlaceIs C w P.asIdeal →
    ∀ (μs : List (Poly K)), CPolynomial.toPoly (mapP w.μ) = (μs.map CPolynomial.toPoly).prod →
    ∀ (πj : Poly K → Poly K),
      (∀ μk ∈ μs, μk.leadingCoeff = 1) → (∀ μk ∈ μs, Irreducible (CPolynomial.toPoly μk)) →
      (∀ μk ∈ μs, (πj μk).leadingCoeff = 1) → (∀ μk ∈ μs, Irreducible (CPolynomial.toPoly (πj μk))) →
      (∀ μk ∈ μs, nred μk (sevalQ μk 1 (πj μk) [mapP w.α]).head! = 0) →
    ∀ (Q : Poly K → HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))),
      (∀ μk ∈ μs, Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (πj μk)) (Q μk).asIdeal) →
    ∀ (Q' : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))) (e : ℕ),
      LiesOver C K (.inl Q') (.inl P) e → ∃ μk ∈ μs, Q' = Q μk) : Prop) := rfl

example : @_root_.Risch.GC.C6a.DistinctBC = fun {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} {W₀ : Type} (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W) (C : Curve) [Fact (Irreducible C.toPolyK)]
    [Fact (Irreducible (C.baseChange K).toPolyK)] (B : OrderBasis) =>
  ((∀ (π : PQ) (w : Risch.GC.K.PlaceWK ℚ W₀), Risch.GC.K.checkPlaceK S₀ C B π w = true →
    ∀ (P : HeightOneSpectrum (Risch.GC.OC C)), Risch.GC.K.PlaceIs C w P.asIdeal →
    ∀ (μs : List (Poly K)), CPolynomial.toPoly (mapP w.μ) = (μs.map CPolynomial.toPoly).prod →
      (∀ a ∈ μs, ∀ b ∈ μs, a ≠ b → IsCoprime (CPolynomial.toPoly a) (CPolynomial.toPoly b)) →
    ∀ (πj : Poly K → Poly K),
      (∀ μk ∈ μs, μk.leadingCoeff = 1) → (∀ μk ∈ μs, Irreducible (CPolynomial.toPoly μk)) →
      (∀ μk ∈ μs, (πj μk).leadingCoeff = 1) → (∀ μk ∈ μs, Irreducible (CPolynomial.toPoly (πj μk))) →
      (∀ μk ∈ μs, nred μk (sevalQ μk 1 (πj μk) [mapP w.α]).head! = 0) →
    ∀ (Q : Poly K → HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))),
      (∀ μk ∈ μs, Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (πj μk)) (Q μk).asIdeal) →
    ∀ {μk μk' : Poly K}, μk ∈ μs → μk' ∈ μs → μk ≠ μk' → Q μk ≠ Q μk') : Prop) := rfl

example : @_root_.Risch.GC.C6a.bcSupp = fun {W₀ : Type} [Inhabited W₀] (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    (C : Curve) (mc mci : MaxCert) (s : Risch.GC.K.WSuppK ℚ W₀) =>
  ((let Fs := F P
  let S : IrrCertSystem (NF P) Unit := Fs.toIrrCert
  let n := C.n
  let m0 := zeroOnK s
  let πI := (b2_facs Fs (mapP s.inf.π)).headD pXK
  ⟨(b2_G S Fs (sepFK Fs n (MaxCert.bc mc)) (s.fins.zip m0.fin)).map Prod.fst,
    ⟨πI, (b2_H S Fs (s.inf, m0.inf) πI).map Prod.fst, sepFK Fs n (MaxCert.bc mci) (s.inf, m0.inf) πI⟩⟩) : Risch.GC.K.WSuppK (NF P) Unit) := rfl

end C6a3Body

section C6a4
open Polynomial CompPoly Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.GC.C2 Risch.GC.C4 Risch.NumField
open IsDedekindDomain Risch.Hyp.Laurent Risch.GCInt Risch.GC.C6a Risch
local notation "tp" => CPolynomial.toPoly

-- C6a-4 (the signed draft's text, §27.11, `a29b966b…`)
theorem readFin_bcAt (C : Curve) [Fact (Irreducible C.toPolyK)] (B : OrderBasis) (mc : MaxCert)
    (hB : checkMax C B mc = true) (R : BElt) (hR : IsCoprime (tp R.d) (Polynomial.derivative (tp R.d)))
    (π : PQ) (hπ : π ∈ (factorQ R.d).map (·.1))
    (w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert))
    (hw : w ∈ (fibreC2 F S C B mc π).places) (v : PQ) (hv : readFinC C B R (ofK w) = some v)
    (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    [Fact (Irreducible (C.baseChange (NF P)).toPolyK)]
    (μk : Poly (NF P)) (hμk : μk ∈ b2_facs (F P) (mapP w.μ))
    (ε : FF (C.baseChange (NF P)) →+* LaurentSeries (AdjoinRoot (tp μk)))
    (hε : Risch.GC.K.IsExpansion (C.baseChange (NF P))
      (PlaceWK.bcAt (F P).toIrrCert w μk (b2_piOf (F P) π w.α μk)) (RingEquiv.refl _) ε) :
    (ε (bcMap (NF P) C (BElt.val C B R)) * HahnSeries.ofPowerSeries ℤ _
      (PowerSeries.C (AdjoinRoot.mk _ (tp (mapP (pC (w.e : ℚ) * w.c)))) * PowerSeries.X ^ (w.e - 1))).coeff (-1) =
      AdjoinRoot.mk _ (tp (mapP v)) := by
  exact _root_.Risch.GC.C6a.readFin_bcAt C B mc hB R hR π hπ w hw v hv P μk hμk ε hε

example : type_of% @readFin_bcAt = type_of% @_root_.Risch.GC.C6a.readFin_bcAt := rfl
#same_binders readFin_bcAt _root_.Risch.GC.C6a.readFin_bcAt

-- C6a-4 (the signed draft's text, §27.11, `a29b966b…`)
theorem readInf_bcAt (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible C.atInf.toPolyK)]
    (B : OrderBasis) (mc : MaxCert) (hB : checkMax C B mc = true) (Bi : OrderBasis) (mci : MaxCert)
    (hBi : checkMax C.atInf Bi mci = true) (hn : 0 < C.n) (R : BElt) (hd : R.d ≠ 0)
    (w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert))
    (hw : w ∈ (fibreC2 F S C.atInf Bi mci pX).places) (v : PQ) (hv : readInfC C B R (ofK w) = some v)
    (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    [Fact (Irreducible (C.atInf.baseChange (NF P)).toPolyK)]
    (μk : Poly (NF P)) (hμk : μk ∈ b2_facs (F P) (mapP w.μ)) [Fact (Irreducible (tp μk))]
    (ε : FF (C.atInf.baseChange (NF P)) →+* LaurentSeries (AdjoinRoot (tp μk)))
    (hε : Risch.GC.K.IsExpansion (C.atInf.baseChange (NF P))
      (PlaceWK.bcAt (F P).toIrrCert w μk (b2_piOf (F P) pX w.α μk)) (RingEquiv.refl _) ε) :
    res (ε (bcMap (NF P) C.atInf (phiInf C (vecL B C R.c / algebraMap (Polynomial ℚ) (FF C) (tp R.d)))) *
      ld (HahnSeries.single (w.e : ℤ) (Risch.GC.K.ev μk (mapP w.c)))⁻¹) = AdjoinRoot.mk _ (tp (mapP v)) := by
  exact _root_.Risch.GC.C6a.readInf_bcAt C B mc hB Bi mci hBi hn R hd w hw v hv P μk hμk ε hε

example : type_of% @readInf_bcAt = type_of% @_root_.Risch.GC.C6a.readInf_bcAt := rfl
#same_binders readInf_bcAt _root_.Risch.GC.C6a.readInf_bcAt

-- C6a-4 (the signed draft's text, §27.11, `a29b966b…`)
theorem resDivCK_spec (C : Curve) [Fact (Irreducible C.toPolyK)] (B : OrderBasis) (mc : MaxCert)
    (hB : checkMax C B mc = true) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (R : BElt)
    (hR : IsCoprime (tp R.d) (Polynomial.derivative (tp R.d))) (hVm : (tp R.d).Monic) (i : ℕ)
    (hi : i < (resFactorsC C B mc R).length) (h2 : 2 ≤ ((resFactorsC C B mc R).getD i 0).natDegree)
    [Fact (Irreducible (resFieldC C B mc R i).poly)]
    [Fact (Irreducible (C.baseChange (NF (resFieldC C B mc R i))).toPolyK)] :
    ∃ m s mDs Bi mci, resDivCK C B mc R i = some (m, s, mDs) ∧ Risch.GC.R2.finite C.atInf = some (Bi, mci) ∧
      1 ≤ m ∧
      Risch.GC.K.SuppFacts (F (resFieldC C B mc R i)).toIrrCert (C.baseChange (NF (resFieldC C B mc R i)))
        (OrderBasis.bc B) (MaxCert.bc mc) (OrderBasis.bc Bi) (MaxCert.bc mci) s ∧
      mDs.length = ((resFactorsC C B mc R).getD i 0).natDegree ∧
      (∀ k < mDs.length, Risch.GC.K.checkMults s (mDs.getD k default) = true) ∧
      (∀ (π : PQ) (w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert)),
        π ∈ (factorQ R.d).map (·.1) → w ∈ (fibreC2 F S C B mc π).places →
        ∀ μk ∈ b2_facs (F (resFieldC C B mc R i)) (mapP w.μ),
        ∀ v : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange (NF (resFieldC C B mc R i)))),
          Risch.GC.K.PlaceIs (C.baseChange (NF (resFieldC C B mc R i)))
            (PlaceWK.bcAt (F (resFieldC C B mc R i)).toIrrCert w μk
              (b2_piOf (F (resFieldC C B mc R i)) π w.α μk)) v.asIdeal →
          ∃ r : PQ, readFinC C B R (ofK w) = some r ∧ ∀ k < mDs.length,
            ((Risch.GC.K.wdivFun (C.baseChange (NF (resFieldC C B mc R i))) s (mDs.getD k default) (.inl v) : ℤ) : ℚ)
              = (m : ℚ) * crdK (resFieldC C B mc R i)
                (trK μk (nred μk (mapP r)) / (μk.natDegree : NF (resFieldC C B mc R i))) k) ∧
      (∀ v : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange (NF (resFieldC C B mc R i)))),
        algebraMap (Polynomial (NF (resFieldC C B mc R i))) (Risch.GC.K.OC (C.baseChange (NF (resFieldC C B mc R i))))
            ((tp R.d).map (algebraMap ℚ (NF (resFieldC C B mc R i)))) ∈ v.asIdeal →
          ∃ fK ∈ s.fins, ∃ wK ∈ fK.places,
            Risch.GC.K.PlaceIs (C.baseChange (NF (resFieldC C B mc R i))) wK v.asIdeal) := by
  exact _root_.Risch.GC.C6a.resDivCK_spec C B mc hB hn hl R hR hVm i hi h2

example : type_of% @resDivCK_spec = type_of% @_root_.Risch.GC.C6a.resDivCK_spec := rfl
#same_binders resDivCK_spec _root_.Risch.GC.C6a.resDivCK_spec

end C6a4

/-! C6a-4's definitions and the C4 definitions its statements and bodies name, as body pins (§18.17). -/
section C6a4Body
open Polynomial CompPoly Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.GC.C2 Risch.GC.C4 Risch.NumField
open IsDedekindDomain Risch.Hyp.Laurent Risch.GCInt Risch.GC.C6a Risch
local notation "tp" => CPolynomial.toPoly

example : @_root_.Risch.GC.C6a.resPolyC = fun  (C : Curve) (B : OrderBasis) (mc : MaxCert) (R : BElt) =>
  (((resInfC C B R).map (resFinC C.n mc R * ·)) : Option PQ) := rfl

example : @_root_.Risch.GC.C6a.resFactorsC = fun  (C : Curve) (B : OrderBasis) (mc : MaxCert) (R : BElt) =>
  ((match resPolyC C B mc R with
  | some p => (factorQ p).map fun fe => CPolynomial.C (fe.1.leadingCoeff)⁻¹ * fe.1
  | none => []) : List PQ) := rfl

example : @_root_.Risch.GC.C6a.resFieldC = fun  (C : Curve) (B : OrderBasis) (mc : MaxCert) (R : BElt) (i : ℕ) =>
  ((if h : 2 ≤ ((resFactorsC C B mc R).getD i 0).natDegree then nfParams ((resFactorsC C B mc R).getD i 0) h
  else nfParams (pX ^ 2 + 1) two_le_natDegree_sq_add_one) : CompPoly.Extension.ExtensionParams ℚ) := rfl

example : @_root_.Risch.GC.C6a.avgFinC = fun  {K : Type} [Field K] [DecidableEq K] [CharZero K] [Inhabited K] (Fs : FactorSystem K) (C : Curve) (B : OrderBasis)
    (R : BElt) (z : Risch.GC.K.FibreWK ℚ (IrrCert × Option Risch.NumField.ZCert)) (πj : Poly K) =>
  (((z.places.mapM fun w => readFinC C B R (ofK w)).map fun rs => M3.avgInfK Fs z rs πj) : Option (List K)) := rfl

example : @_root_.Risch.GC.C6a.avgInfC = fun  {K : Type} [Field K] [DecidableEq K] [CharZero K] [Inhabited K] (Fs : FactorSystem K) (C : Curve) (B : OrderBasis)
    (R : BElt) (z : Risch.GC.K.FibreWK ℚ (IrrCert × Option Risch.NumField.ZCert)) (πj : Poly K) =>
  (((z.places.mapM fun w => readInfC C B R (ofK w)).map fun rs => M3.avgInfK Fs z rs πj) : Option (List K)) := rfl

example : @_root_.Risch.GC.C6a.resDivCK = fun  (C : Curve) (B : OrderBasis) (mc : MaxCert) (R : BElt) (i : ℕ)
    [Fact (Irreducible (resFieldC C B mc R i).poly)] =>
  ((do
  let P := resFieldC C B mc R i
  let Fs := F P
  let dR := ((resFactorsC C B mc R).getD i 0).natDegree
  let (_, mci) ← Risch.GC.R2.finite C.atInf
  let s' ← resSuppC C B mc R
  let s := Risch.GC.C6a.bcSupp F P C mc mci s'
  let πI := (b2_facs Fs (mapP s'.inf.π)).headD pXK
  let avg ← (s'.fins.mapM fun z => (b2_facs Fs (mapP z.π)).mapM fun πj => avgFinC Fs C B R z πj).map
    List.flatten
  let avgI ← avgInfC Fs C B R s'.inf πI
  let m := M1.denLcmL ((avg.flatten ++ avgI).flatMap fun a => (List.range dR).map (crdK P a))
  pure (m, s, (List.range dR).map fun k =>
    ⟨avg.map (·.map fun a => ((m : ℚ) * crdK P a k).num), avgI.map fun a => ((m : ℚ) * crdK P a k).num⟩)) : Option (ℕ × Risch.GC.K.WSuppK (NF (resFieldC C B mc R i)) Unit × List Mults)) := rfl

example : @_root_.Risch.GC.C4.resFinC = fun  (n : ℕ) (c : MaxCert) (r : BElt) =>
  ((let D := n * r.d.natDegree
  let p := CPolynomial.CLagrange.interpolate (Finset.range (D + 1)) (fun i : ℕ => (i : ℚ))
    (fun i => rFinC n c r (i : ℚ))
  pC (p.leadingCoeff)⁻¹ * p) : PQ) := rfl

example : @_root_.Risch.GC.C4.readFinC = fun  (C : Curve) (B : OrderBasis) (R : BElt) (w : PlaceW) =>
  ((let N := w.ys.length
  let Qd := R.d * denExcept B C.n C.n
  let T := w.e * Qd.natDegree + N + 1
  let num := (w.elemSeries C B T R.c).1
  let den := sevalQ w.μ T Qd (w.xs T)
  let o := sord w.μ T den
  let q := smul' w.μ T num (sinvT w.μ T (den.drop o))
  resFinAt C B R w q) : Option PQ) := rfl

example : @_root_.Risch.GC.C4.readInfC = fun  (C : Curve) (B : OrderBasis) (R : BElt) (w : PlaceW) =>
  ((let ic := infCoords C B (R.c.map fun c => [c]) R.d [0]
  let wl := Risch.GC.C6c.liftWN C.atInf (Risch.GC.K.PlaceW.toK w)
    (((w.e : ℤ) + w.e * ic.1 + 1 - w.ys.length).toNat)
  let w : PlaceW := { w with ys := wl.ys, M := wl.M, z0 := wl.z0 }
  let As := ic.2
  let N := w.ys.length
  let T := max (w.M + 1) (N + 1)
  let num := (w.elemSeries C.atInf (powB C.n) T (As.getD 0 [])).1
  let Qd := R.d * denExcept B C.n C.n
  let den := sevalQ w.μ T (recip Qd Qd.natDegree) (w.xs T)
  resInfAt C B R w (smul' w.μ T num (sinvT w.μ T den))) : Option PQ) := rfl

example : @_root_.Risch.GC.C4.resInfC = fun  (C : Curve) (B : OrderBasis) (R : BElt) =>
  ((match Risch.GC.R2.finite C.atInf with
  | none => none
  | some (Bi, mci) => do
    let ws := (fibreC2 F S C.atInf Bi mci pX).places.map ofK
    let zs ← ws.mapM fun w => (readInfC C B R w).map fun v => (w.μ, nred w.μ (pC (1 / (w.e : ℚ)) * v))
    let D := (zs.map fun p => p.1.natDegree).sum
    let p := CPolynomial.CLagrange.interpolate (Finset.range (D + 1)) (fun i : ℕ => (i : ℚ))
      (fun i => (zs.map fun p => normAt p.1 p.2 (i : ℚ)).prod)
    pure (pC (p.leadingCoeff)⁻¹ * p)) : Option PQ) := rfl

example : @_root_.Risch.GC.C4.resSuppC = fun  (C : Curve) (B : OrderBasis) (mc : MaxCert) (R : BElt) =>
  ((match Risch.GC.R2.finite C.atInf with
  | none => none
  | some (Bi, mci) => some ⟨(Risch.AlgC.factorQ R.d).map (fun qe => fibreC2 F S C B mc qe.1),
      fibreC2 F S C.atInf Bi mci pX⟩) : Option (Risch.GC.K.WSuppK ℚ (Risch.GC.IrrCert × Option Risch.NumField.ZCert))) := rfl

end C6a4Body

end Adr65Check
