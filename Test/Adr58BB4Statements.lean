import Risch.AlgC.M2.RB.LogBlocks
import Risch.AlgC.M2.RB.RemBlocks
import Risch.AlgC.M2.RB.Run2Eq

/-!
# ADR 0058 part B, stage B4: the signed statements, machine-checked

Stage B4's texts of ADR 0058 part B v3's Appendix A (signed off 2026-11-30): **M2-S17 as amended in §11i**
(the scales `gs`; signed off 2026-12-01) **with §11i's addition** (`hm`, `hN`; signed off 2026-12-01), M2-S18
`gVal_remBlocks`, M2-S13 `integrateM2_eq`, and M2-D2 `integrateM2` (signed body, `rfl`); **§11j** (signed off
2026-12-01): M2-D24a `polysNF`, M2-D24b `checkNF`, M2-D15d/D15e, M2-D2c `primeRBS` (bodies by `rfl`), M2-S23
restated, M2-S23a, M2-S22c, S22d, S22e (section `J`, with §11j's `open Risch.GC.K`). M2-S22a
`exists_primeOKRBA`, which B4's run uses, is pinned by B5's file with its proof. Each theorem copy is proved by the repository lemma of
the same name, with `type_of% copy = type_of% repo := rfl` and `#same_binders copy repo`. **`logBlocks`
(§11i's header), `remBlocks`, `resBranch2`**: the ADR leaves the body open ("S5's"), for sign-off with the
stage; their headers are pinned (`type_of%` `rfl`, `#same_binders`). Docstrings and the `noncomputable`
modifier are not compared. Negative control: `scripts/test_adr58bb4_statements.py`.
-/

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




set_option linter.unusedVariables false
set_option autoImplicit false

namespace Adr58BB4Statements

open Risch CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.NumField
open scoped Differential

def c_integrateM2 (inp : AlgInput) : AlgResult2 inp :=
  if h : superM1 inp.C = true then
    if inp.den = 0 then .refused .zeroDenominator
    else if isMonoZ (resPoly (upper (red inp))) then solveRest2 inp (red inp) []
    else resBranch2 inp (red inp) h
  else .refused .outOfScope
example : @c_integrateM2 = @Risch.AlgC.M2.integrateM2 := rfl

noncomputable def c_logBlocks (inp : AlgInput) (cs : List (List PQ)) (ms Ns : List ℕ) (gs : List (List ℕ)) (us : List (List AElt)) : List (PQ × List (PQ × AElt)) :=
  Risch.AlgC.M2.logBlocks inp cs ms Ns gs us
example : type_of% @Adr58BB4Statements.c_logBlocks = type_of% @Risch.AlgC.M2.logBlocks := rfl
#same_binders Adr58BB4Statements.c_logBlocks Risch.AlgC.M2.logBlocks

noncomputable def c_remBlocks (J : AlgInput) (blocks : List (PQ × List (PQ × AElt))) : BElt :=
  Risch.AlgC.M2.remBlocks J blocks
example : type_of% @Adr58BB4Statements.c_remBlocks = type_of% @Risch.AlgC.M2.remBlocks := rfl
#same_binders Adr58BB4Statements.c_remBlocks Risch.AlgC.M2.remBlocks

noncomputable def c_resBranch2 (inp : AlgInput) (J : AlgInput) (h : superM1 J.C = true) : AlgResult2 inp :=
  Risch.AlgC.M2.resBranch2 inp J h
example : type_of% @Adr58BB4Statements.c_resBranch2 = type_of% @Risch.AlgC.M2.resBranch2 := rfl
#same_binders Adr58BB4Statements.c_resBranch2 Risch.AlgC.M2.resBranch2

theorem logBlocks_res (F : FactorDeliverable) (inp : AlgInput) (hS : S2 inp) (hlen : inp.num.length ≤ inp.C.n) (cs : List (List PQ)) (hcs : checkPsi F (resFactors inp) cs = true) (hnl : ∃ R ∈ resFactors inp, 2 ≤ R.natDegree) (ms Ns : List ℕ) (gs : List (List ℕ)) (us : List (List AElt)) (hm : ∀ i, ms.getD i 1 ≠ 0) (hN : ∀ i, Ns.getD i 1 ≠ 0) (hu : ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (i : ℕ), i < (resFactors inp).length → 2 ≤ ((resFactors inp).getD i 0).natDegree → ∀ k < ((resFactors inp).getD i 0).natDegree, ∀ ρ ∈ rootsZ Ck ((resFactors inp).getD i 0), ∀ p : DPlace Ck L, ((gs.getD i []).getD k 1 : ℚ) * ((p.φ (R.eval ρ ((us.getD i []).getD k default))).order : ℚ) = (ms.getD i 1 : ℚ) * (Ns.getD i 1 : ℚ) * coordAt ((resFactors inp).getD i 0).natDegree ρ (avgOver ρ (p.res (R.gVal - g0Val R))) k) {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L) : p.res (R.gVal - g0Val R - ((logBlocks inp cs ms Ns gs us).map (blockVal R)).sum) = 0 :=
  _root_.Risch.AlgC.M2.logBlocks_res F inp hS hlen cs hcs hnl ms Ns gs us hm hN hu R p
example : type_of% @Adr58BB4Statements.logBlocks_res = type_of% @_root_.Risch.AlgC.M2.logBlocks_res := rfl
#same_binders Adr58BB4Statements.logBlocks_res Risch.AlgC.M2.logBlocks_res

theorem gVal_remBlocks {J : AlgInput} (hS : superM1 J.C = true) (hd : J.den ≠ 0) (hlen : J.num.length ≤ J.C.n) (bs : List (PQ × List (PQ × AElt))) {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal J Ck L) (hb : ∀ b ∈ bs, ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0) : (R.toRem (remBlocks J bs)).gVal =
      R.gVal - (bs.map (blockVal R)).sum - (g0Val R - (R.eval 0 (ratV2 J))′) :=
  _root_.Risch.AlgC.M2.gVal_remBlocks hS hd hlen bs R hb
example : type_of% @Adr58BB4Statements.gVal_remBlocks = type_of% @_root_.Risch.AlgC.M2.gVal_remBlocks := rfl
#same_binders Adr58BB4Statements.gVal_remBlocks Risch.AlgC.M2.gVal_remBlocks

theorem integrateM2_eq (inp : AlgInput) (h : S1 inp) : integrateM2 inp = toR2 (integrateA inp) :=
  _root_.Risch.AlgC.M2.integrateM2_eq inp h
example : type_of% @Adr58BB4Statements.integrateM2_eq = type_of% @_root_.Risch.AlgC.M2.integrateM2_eq := rfl
#same_binders Adr58BB4Statements.integrateM2_eq Risch.AlgC.M2.integrateM2_eq

section J

-- §11j (signed off 2026-12-01), read from the ADR's §11j block, with its `open`s
open Risch.GC.K

def c_polysNF {K : Type} [Field K] [DecidableEq K] {W : Type} (s : WSuppK K W) (f : Poly K) : List (Poly K) :=
  let Pp := piProdK s
  let bz := CPolynomial.normXgcd Pp (CPolynomial.derivative Pp) 0
  [Pp, bz.2.1, bz.2.2] ++ (s.fins.flatMap fun fw =>
    let bz' := CPolynomial.normXgcd fw.π f 0
    [fw.π, bz'.2.1, bz'.2.2] ++ fw.places.flatMap fun w => [w.μ, w.α, lget w.ys 0])
example : @c_polysNF = @Risch.AlgC.M2.polysNF := rfl

def c_checkNF {K : Type} [Field K] [DecidableEq K] {W : Type} (R : DegOnePrime K) (s : WSuppK K W) (f : Poly K) : Bool :=
  (polysNF s f).all (polyIntK R)
example : @c_checkNF = @Risch.AlgC.M2.checkNF := rfl

def c_primeOKRBS (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] {W : Type} (s : WSuppK (NF P) W) (fK : Poly (NF P)) (n : ℕ) (f : PQ) (gw : GoodW) (x₀ y₀ : ℚ) (p : ℕ) : Bool :=
  primeOKRB P n f gw x₀ y₀ p && checkNF (nfAt P p) s fK
example : @c_primeOKRBS = @Risch.AlgC.M2.primeOKRBS := rfl

def c_primeOKRBAS (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] {W : Type} (s : WSuppK (NF P) W) (fK : Poly (NF P)) (n : ℕ) (f : PQ) (gw : GoodW) (x₀ : ℤ) (p : ℕ) : Bool :=
  primeOKRBA P n f gw x₀ p && checkNF (nfAt P p) s fK
example : @c_primeOKRBAS = @Risch.AlgC.M2.primeOKRBAS := rfl

def c_primeRBS (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] {W : Type} (s : WSuppK (NF P) W) (fK : Poly (NF P)) (C : Curve) (h : superM1 C = true) (f : PQ) (hf : Risch.G5.superF C = some f) : ℕ :=
  match hA : basePt C with
  | some (x₀, y₀) =>
    primeRunRB (primeOKRBS P s fK C.n f (gwOf f) x₀ y₀) 0 (by
      obtain ⟨p, hBp, hp⟩ := exists_primeOKRBS P s fK C h f hf (gwOf f) (gwOf_bezout h hf) x₀ y₀ hA 0
      exact exists_offset hBp hp)
  | none =>
    let x₀ := x0A C f (exists_nonWeierA C h f hf)
    primeRunRB (primeOKRBAS P s fK C.n f (gwOf f) x₀) 0 (by
      obtain ⟨p, hBp, hp⟩ := exists_primeOKRBAS P s fK C h f hf (gwOf f) (gwOf_bezout h hf) x₀
        (nonWeierA_x0A h hf) 0
      exact exists_offset hBp hp)
example : @c_primeRBS = @Risch.AlgC.M2.primeRBS := rfl

theorem hint_sepRed_of_checkNF (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] {W : Type} [Inhabited W] (S : IrrCertSystem (NF P) W) (C : Curve (NF P)) [Fact (Irreducible C.toPolyK)] (C₀ : Curve) (hS : superM1 C₀ = true) (hC : C = C₀.baseChange (NF P)) (f : Poly (NF P)) (hf : Risch.GC.K.superF C = some f) (gw : Risch.GC.K.GoodWK (NF P)) (B : Risch.GC.OrderBasis (NF P)) (mc : Risch.GC.MaxCert (NF P)) (Bi : Risch.GC.OrderBasis (NF P)) (mci : Risch.GC.MaxCert (NF P)) (s : Risch.GC.K.WSuppK (NF P) W) (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (R : Risch.GC.K.DegOnePrime (NF P)) [Fact R.p.Prime] (σ : NF P →+* ℚ_[R.p]) (hR : R.Realizes σ) (hp5 : Risch.GC.K.goodRed5K R C.n f gw = true) (hck : checkNF R s f = true) : HintK R s ∧ SepRedK R σ s f :=
  _root_.Risch.AlgC.M2.hint_sepRed_of_checkNF P S C C₀ hS hC f hf gw B mc Bi mci s hs R σ hR hp5 hck
example : type_of% @Adr58BB4Statements.hint_sepRed_of_checkNF = type_of% @_root_.Risch.AlgC.M2.hint_sepRed_of_checkNF := rfl
#same_binders Adr58BB4Statements.hint_sepRed_of_checkNF Risch.AlgC.M2.hint_sepRed_of_checkNF

theorem checkNF_of_boundNF (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] {W : Type} (s : WSuppK (NF P) W) (f : Poly (NF P)) (p : ℕ) (hdeg : isDegOnePrime P 1 p = true) (hp : boundNF P s f < p) : checkNF (nfAt P p) s f = true :=
  _root_.Risch.AlgC.M2.checkNF_of_boundNF P s f p hdeg hp
example : type_of% @Adr58BB4Statements.checkNF_of_boundNF = type_of% @_root_.Risch.AlgC.M2.checkNF_of_boundNF := rfl
#same_binders Adr58BB4Statements.checkNF_of_boundNF Risch.AlgC.M2.checkNF_of_boundNF

theorem exists_primeOKRBS (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] {W : Type} (s : WSuppK (NF P) W) (fK : Poly (NF P)) (C : Curve) (h : superM1 C = true) (f : PQ) (hf : Risch.G5.superF C = some f) (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (x₀ y₀ : ℚ) (hA : basePt C = some (x₀, y₀)) (B : ℕ) : ∃ p, B < p ∧ primeOKRBS P s fK C.n f gw x₀ y₀ p = true :=
  _root_.Risch.AlgC.M2.exists_primeOKRBS P s fK C h f hf gw hgw x₀ y₀ hA B
example : type_of% @Adr58BB4Statements.exists_primeOKRBS = type_of% @_root_.Risch.AlgC.M2.exists_primeOKRBS := rfl
#same_binders Adr58BB4Statements.exists_primeOKRBS Risch.AlgC.M2.exists_primeOKRBS

theorem exists_primeOKRBAS (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] {W : Type} (s : WSuppK (NF P) W) (fK : Poly (NF P)) (C : Curve) (h : superM1 C = true) (f : PQ) (hf : Risch.G5.superF C = some f) (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (x₀ : ℤ) (hx : nonWeierA C.n f x₀ = true) (B : ℕ) : ∃ p, B < p ∧ primeOKRBAS P s fK C.n f gw x₀ p = true :=
  _root_.Risch.AlgC.M2.exists_primeOKRBAS P s fK C h f hf gw hgw x₀ hx B
example : type_of% @Adr58BB4Statements.exists_primeOKRBAS = type_of% @_root_.Risch.AlgC.M2.exists_primeOKRBAS := rfl
#same_binders Adr58BB4Statements.exists_primeOKRBAS Risch.AlgC.M2.exists_primeOKRBAS

theorem primeOfRBS_spec (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] {W : Type} (s : WSuppK (NF P) W) (fK : Poly (NF P)) (C : Curve) (h : superM1 C = true) (f : PQ) (hf : Risch.G5.superF C = some f) (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (x₀ y₀ : ℚ) (hA : basePt C = some (x₀, y₀)) (B fuel p : ℕ) (hp : primeOfRB (primeOKRBS P s fK C.n f gw x₀ y₀) B fuel = some p) : B < p ∧ p.Prime ∧ primeOKB C.n f gw x₀ y₀ p = true ∧ Risch.GC.K.isDegOnePrime P 1 p = true ∧
    checkNF (nfAt P p) s fK = true ∧
    ∀ [hpr : Fact p.Prime],
      letI : Fact (Risch.GC.K.nfAt P p).p.Prime := hpr
      ∃ σ : NF P →+* ℚ_[(Risch.GC.K.nfAt P p).p], (Risch.GC.K.nfAt P p).Realizes σ ∧
        Risch.GC.K.goodRed5K (Risch.GC.K.nfAt P p) C.n (CPolynomial.mapRingHom (Rat.castHom (NF P)) f)
          ⟨(CPolynomial.mapRingHom (Rat.castHom (NF P)) gw.s), (CPolynomial.mapRingHom (Rat.castHom (NF P)) gw.t)⟩ = true ∧
        Risch.GC.K.pIntK (Risch.GC.K.nfAt P p) (x₀ : NF P) = true ∧
        Risch.GC.K.pUnitK (Risch.GC.K.nfAt P p) (y₀ : NF P) = true ∧
        ∀ d, 1 ≤ d → d ≤ supGenus C.n f.natDegree →
          ∃ L, Risch.GC.K.leftInvPK (Risch.GC.K.nfAt P p) L
            (Risch.GC.K.taylorMK C.n (CPolynomial.mapRingHom (Rat.castHom (NF P)) f) (x₀ : NF P) (y₀ : NF P) d) d = true :=
  _root_.Risch.AlgC.M2.primeOfRBS_spec P s fK C h f hf gw hgw x₀ y₀ hA B fuel p hp
example : type_of% @Adr58BB4Statements.primeOfRBS_spec = type_of% @_root_.Risch.AlgC.M2.primeOfRBS_spec := rfl
#same_binders Adr58BB4Statements.primeOfRBS_spec Risch.AlgC.M2.primeOfRBS_spec

end J

end Adr58BB4Statements
