import Risch

/-!
# ADR 0065 C1's statements (draft, for sign-off), machine-checked against the repository

Each copy is the proposed text, proved by the repository lemma of the same name, plus
`type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as `Test/Adr25Statements.lean`). If a
repository statement drifts from its text, this file stops compiling. Negative control:
`scripts/test_adr65c6c_statements.py`. Docstrings are not compared.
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

/-! C6c-1+2's statements (S1–S3, S4–S5, S6b, S6–S11), the signed draft's text (frozen-v5, §28.9–§28.16). Not pinned:
S12a `integral_of_genus0_MC0_resZero` and S12 `integral_of_genus0_MC0` (the genus-0 corollary stays unpinned until its
hypotheses are discharged, §28.12, §28.16). -/
section C6c12
open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField Risch.GC.C6c
open scoped Differential Risch
local notation "tp" => CPolynomial.toPoly

local instance instFactMonicC6c12 (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

variable {K : Type} [Field K] [DecidableEq K] {W : Type} [Inhabited W]

-- C6c-1-S1 (the signed draft's text, frozen-v5 `8b65a3ae…`)
theorem gC_val (inp : AlgInput) [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis} {mc : MaxCert}
    (hB : checkMax inp.C B mc = true) :
    BElt.val inp.C B (gC inp B mc) = gF inp := by
  exact _root_.Risch.GC.C6c.gC_val inp hB

example : type_of% @gC_val = type_of% @_root_.Risch.GC.C6c.gC_val := rfl
#same_binders gC_val _root_.Risch.GC.C6c.gC_val

-- C6c-1-S2 (the signed draft's text, frozen-v5 `8b65a3ae…`)
theorem residueFreeC_deriv (inp : AlgInput) [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis} {mc : MaxCert}
    {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) (a : AlgAntider2) (h : residueFreeC inp B mc δ = .integral a) :
    a.blocks = [] ∧ rowAt0 a.v.den ≠ 0 ∧ (aeltVal0 inp.C a.v)′ = gF inp := by
  exact _root_.Risch.GC.C6c.residueFreeC_deriv inp hA hd a h

example : type_of% @residueFreeC_deriv = type_of% @_root_.Risch.GC.C6c.residueFreeC_deriv := rfl
#same_binders residueFreeC_deriv _root_.Risch.GC.C6c.residueFreeC_deriv

-- C6c-1-S3 (the signed draft's text, frozen-v5 `8b65a3ae…`)
theorem residueFreeC_complete (inp : AlgInput) [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis} {mc : MaxCert}
    {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hn : 2 ≤ inp.C.n) (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) :
    (∃ a, residueFreeC inp B mc δ = .integral a) ↔
      ∃ w : FF inp.C, w′ = BElt.val inp.C B (C3.hermC inp.C B (gC inp B mc)).r := by
  exact _root_.Risch.GC.C6c.residueFreeC_complete inp hA hn hl hd

example : type_of% @residueFreeC_complete = type_of% @_root_.Risch.GC.C6c.residueFreeC_complete := rfl
#same_binders residueFreeC_complete _root_.Risch.GC.C6c.residueFreeC_complete

-- C6c-2-S4 (the signed draft's text, as built in `Defs.lean`)
theorem prinOfC_check (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (δs : List ℤ)
    (s : Risch.GC.K.WSuppK K W) (m : Mults) (pc : PCert K) (h : prinOfC C B mc Bi δs s m = some pc) :
    Risch.GC.K.checkPrinRest C B mc s m (M2.zeroOnK s) pc = true := by
  exact _root_.Risch.GC.C6c.prinOfC_check C B mc Bi δs s m pc h

example : type_of% @prinOfC_check = type_of% @_root_.Risch.GC.C6c.prinOfC_check := rfl
#same_binders prinOfC_check _root_.Risch.GC.C6c.prinOfC_check

-- C6c-2-S5 (the signed draft's text, as built in `Defs.lean`)
theorem prinOfC_sound (S : IrrCertSystem K W) [PerfectField K] (C : Curve K) [Fact (Irreducible C.toPolyK)]
    [Algebra.IsSeparable (RatFunc K) (FF C)] (B : OrderBasis K) (mc : MaxCert K) (Bi Bs : OrderBasis K)
    (mcs : MaxCert K) (δs : List ℤ) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (m : Mults) (pc : PCert K)
    (h : prinOfC C B mc Bi δs s m = some pc) :
    ∃ D E : Risch.GC.K.Divisor C, ⇑D = Risch.GC.K.wdivFun C s m ∧ ⇑E = Risch.GC.K.wdivFun C s (M2.zeroOnK s) ∧
      Risch.GC.K.PrincipalRel C D E (Risch.GC.K.aElem C B s pc) := by
  exact _root_.Risch.GC.C6c.prinOfC_sound S C B mc Bi Bs mcs δs s hs m pc h

example : type_of% @prinOfC_sound = type_of% @_root_.Risch.GC.C6c.prinOfC_sound := rfl
#same_binders prinOfC_sound _root_.Risch.GC.C6c.prinOfC_sound

-- C6c-2-S6b (the signed draft's text, frozen-v5 `8b65a3ae…`)
theorem absIrrDecide_one_length (C : Curve K) {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K}
    {mci : MaxCert K} {δ : List ℤ} (h : R2.absIrrDecide C = .accept B mc Bi mci δ) : mc.one.length ≤ C.n := by
  exact _root_.Risch.GC.C6c.absIrrDecide_one_length C h

example : type_of% @absIrrDecide_one_length = type_of% @_root_.Risch.GC.C6c.absIrrDecide_one_length := rfl
#same_binders absIrrDecide_one_length _root_.Risch.GC.C6c.absIrrDecide_one_length

-- C6c-2-S6 (the signed draft's text, frozen-v5 `8b65a3ae…`)
theorem prinOfC_complete (S : IrrCertSystem K W) [PerfectField K] (C : Curve K) [Fact (Irreducible C.toPolyK)]
    [Algebra.IsSeparable (RatFunc K) (FF C)] {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K}
    {mci : MaxCert K} {δs : List ℤ} (hA : AC.checkAccept C B mc Bi mci δs = true)
    (hone : mc.one.length ≤ C.n) {Bs : OrderBasis K}
    {mcs : MaxCert K} (s : Risch.GC.K.WSuppK K W) (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (hp : precC C B Bi δs s m = true)
    (hpr : ∃ (E : Risch.GC.K.Divisor C) (a : FF C), ⇑E = Risch.GC.K.wdivFun C s m ∧
      Risch.GC.K.PrincipalRel C E 0 a) :
    (prinOfC C B mc Bi δs s m).isSome := by
  exact _root_.Risch.GC.C6c.prinOfC_complete S C hA hone s hs m hm hp hpr

example : type_of% @prinOfC_complete = type_of% @_root_.Risch.GC.C6c.prinOfC_complete := rfl
#same_binders prinOfC_complete _root_.Risch.GC.C6c.prinOfC_complete

-- C6c-2-S7 (the signed draft's text, frozen-v5 `8b65a3ae…`)
theorem liftSuppC_spec (S : IrrCertSystem K W) [PerfectField K] (C : Curve K) [Fact (Irreducible C.toPolyK)]
    [Algebra.IsSeparable (RatFunc K) (FF C)] {B : OrderBasis K} {mc : MaxCert K} {Bs : OrderBasis K}
    {mcs : MaxCert K} (s : Risch.GC.K.WSuppK K W) (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (N : ℕ) :
    Risch.GC.K.SuppFacts S C B mc Bs mcs (liftSuppC C s N) ∧
      (∀ m, Risch.GC.K.checkMults (liftSuppC C s N) m = Risch.GC.K.checkMults s m) ∧
      (∀ m, Risch.GC.K.wdivFun C (liftSuppC C s N) m = Risch.GC.K.wdivFun C s m) ∧
      (liftSuppC C s N).fins.map (·.π) = s.fins.map (·.π) ∧
      (∀ fw ∈ (liftSuppC C s N).fins, ∀ w ∈ fw.places, N ≤ w.ys.length) ∧
      ∀ w ∈ (liftSuppC C s N).inf.places, N ≤ w.ys.length := by
  exact _root_.Risch.GC.C6c.liftSuppC_spec S C s hs N

example : type_of% @liftSuppC_spec = type_of% @_root_.Risch.GC.C6c.liftSuppC_spec := rfl
#same_binders liftSuppC_spec _root_.Risch.GC.C6c.liftSuppC_spec

-- C6c-2-S8 (the signed draft's text, frozen-v5 `8b65a3ae…`)
theorem precC_liftSuppC (S : IrrCertSystem K W) [PerfectField K] (C : Curve K) [Fact (Irreducible C.toPolyK)]
    [Algebra.IsSeparable (RatFunc K) (FF C)] {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K}
    {mci : MaxCert K} {δs : List ℤ} (hA : AC.checkAccept C B mc Bi mci δs = true) {Bs : OrderBasis K}
    {mcs : MaxCert K} (s : Risch.GC.K.WSuppK K W) (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (N : ℕ) (hN : precNC C B Bi δs s m ≤ N) :
    precC C B Bi δs (liftSuppC C s N) m = true := by
  exact _root_.Risch.GC.C6c.precC_liftSuppC S C hA s hs m hm N hN

example : type_of% @precC_liftSuppC = type_of% @_root_.Risch.GC.C6c.precC_liftSuppC := rfl
#same_binders precC_liftSuppC _root_.Risch.GC.C6c.precC_liftSuppC

-- C6c-2-S9 (the signed draft's text, frozen-v5 `8b65a3ae…`)
theorem degWK_resDiv_eq_zero (C : Curve) [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}
    {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hD : R2.absIrrDecide C = .accept B mc Bi mci δ)
    (hA : AC.checkAccept C B mc Bi mci δ = true) (g : BElt)
    (hg : g.d ≠ 0) (hRT : ResThmC C Fact.out) :
    (C4.resRatC C B mc (C3.hermC C B g).r = true →
      ∀ m s Δ, C4.resDivC C B mc (C3.hermC C B g).r = some (m, s, Δ) → degWK s Δ = 0) ∧
      ∀ i, 2 ≤ ((C6a.resFactorsC C B mc (C3.hermC C B g).r).getD i 0).natDegree →
        ∀ [Fact (Irreducible (C6a.resFieldC C B mc (C3.hermC C B g).r i).poly)] m s mDs,
          C6a.resDivCK C B mc (C3.hermC C B g).r i = some (m, s, mDs) → ∀ Δ ∈ mDs, degWK s Δ = 0 := by
  exact _root_.Risch.GC.C6c.degWK_resDiv_eq_zero C hD hA g hg hRT

example : type_of% @degWK_resDiv_eq_zero = type_of% @_root_.Risch.GC.C6c.degWK_resDiv_eq_zero := rfl
#same_binders degWK_resDiv_eq_zero _root_.Risch.GC.C6c.degWK_resDiv_eq_zero

-- C6c-2-S10 (the signed draft's text, frozen-v5 `8b65a3ae…`)
theorem integrateMC0_holds (inp : AlgInput) (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (a : AlgAntider2)
    (h : integrateMC0 inp = .integral a) : (AlgResult2.integral a : AlgResult2 inp).Holds R := by
  exact _root_.Risch.GC.C6c.integrateMC0_holds inp Ck L R a h

example : type_of% @integrateMC0_holds = type_of% @_root_.Risch.GC.C6c.integrateMC0_holds := rfl
#same_binders integrateMC0_holds _root_.Risch.GC.C6c.integrateMC0_holds

-- C6c-2-S11 (the signed draft's text, frozen-v5 `8b65a3ae…`)
theorem integrateMC0_refused (inp : AlgInput) (why : AlgRefuse) (h : integrateMC0 inp = .refused why) :
    why.Meaning (fun inp => SC inp ∧ genusMC inp = 0) inp := by
  exact _root_.Risch.GC.C6c.integrateMC0_refused inp why h

example : type_of% @integrateMC0_refused = type_of% @_root_.Risch.GC.C6c.integrateMC0_refused := rfl
#same_binders integrateMC0_refused _root_.Risch.GC.C6c.integrateMC0_refused

end C6c12

/-! C6c-1+2's definitions, as body pins (the body-pinning rule, §18.17): every definition of
`Risch/GC/C6c/Defs.lean` that a pinned statement names or that `integrateMC0` unfolds to (`integrateMC0` as amended by
D-C6c12-8: the `checkAccept` test), with `liftWN` by its two equations. -/
section C6c12Body
open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField Risch.GC.C6c
open scoped Differential Risch
local notation "tp" => CPolynomial.toPoly

local instance instFactMonicC6c12B (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

example : @_root_.Risch.GC.C6c.SC = fun (inp : AlgInput) =>
  ((inp.Valid ∧ AbsIrr inp.C) : Prop) := rfl

example : @_root_.Risch.GC.C6c.yCoordsC = fun (n : ℕ) (B : OrderBasis) =>
  ((let e1 : List PQ := (List.range n).map fun l => if l = 1 then 1 else 0
  (List.range n).map fun k =>
    lget B.den k * mdet (M4.P3.colReplV (C3.nmT B n) n k e1) n / mdet (C3.nmT B n) n) : List PQ) := rfl

example : @_root_.Risch.GC.C6c.gC = fun (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) =>
  ((⟨C2.toB inp.C.n mc (yCoordsC inp.C.n B) (yreduce inp.C.n inp.C.low inp.num), inp.den⟩) : BElt) := rfl

example : @_root_.Risch.GC.C6c.gF = fun (inp : AlgInput) [Fact (Irreducible inp.C.toPolyK)] =>
  (((∑ i ∈ Finset.range inp.num.length,
      algebraMap (Polynomial ℚ) (FF inp.C) (tp (inp.num.getD i 0)) * yF inp.C ^ i) /
    algebraMap (Polynomial ℚ) (FF inp.C) (tp inp.den)) : FF inp.C) := rfl

example : @_root_.Risch.GC.C6c.antiCoordsC = fun (n : ℕ) (h : BElt) (us : List (ℕ × ℕ)) (cs : List ℚ) =>
  ((⟨(List.range n).map fun k => lget h.c k + h.d * ((List.range us.length).map fun t =>
      if (us.getD t (0, 0)).2 = k then pC (cs.getD t 0) * pX ^ (us.getD t (0, 0)).1 else 0).sum, h.d⟩) : BElt) := rfl

example : @_root_.Risch.GC.C6c.aeltOfB = fun (n : ℕ) (B : OrderBasis) (e : BElt) =>
  ((M1.bAElt n ⟨numPolyL B n e.c, e.d * denExcept B n n⟩) : AElt) := rfl

example : @_root_.Risch.GC.C6c.residueFreeC = fun (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) (δ : List ℤ) =>
  ((let hw := C3.hermC inp.C B (gC inp B mc)
  match C4b.sysC inp.C.n (C3.derivC inp.C B) hw.r δ with
  | (.sol cs, us) => .integral ⟨aeltOfB inp.C.n B (antiCoordsC inp.C.n hw.h us cs), []⟩
  | (.incons _, _) => .notElementary) : AlgResult2 inp) := rfl

example : @_root_.Risch.GC.C6c.rowAt0 = fun (a : List PQ) =>
  ((∑ j ∈ Finset.range a.length, Polynomial.C ((tp (a.getD j 0)).eval 0) * Polynomial.X ^ j) : Polynomial ℚ) := rfl

example : @_root_.Risch.GC.C6c.aeltVal0 = fun (C : Curve) [Fact (Irreducible C.toPolyK)] (e : AElt) =>
  (((∑ i ∈ Finset.range e.num.length, algebraMap (Polynomial ℚ) (FF C) (rowAt0 (e.num.getD i [])) * yF C ^ i) /
    algebraMap (Polynomial ℚ) (FF C) (rowAt0 e.den)) : FF C) := rfl

example : @_root_.Risch.GC.C6c.condFinC = fun {K : Type} [Field K] [DecidableEq K] {W : Type} (C : Curve K) (B : OrderBasis K) (δ : Poly K) (w : Risch.GC.K.PlaceWK K W) (m : ℤ) (u : List (Poly K)) =>
  ((let b := Risch.GC.K.finBand C B δ w (-m) u
  (List.range b.1.toNat).flatMap fun k => resCoords w.μ (lget b.2.1 k)) : List K) := rfl

example : @_root_.Risch.GC.C6c.condAllC = fun {K : Type} [Field K] [DecidableEq K] {W : Type} (C : Curve K) (B : OrderBasis K) (s : Risch.GC.K.WSuppK K W) (m : Mults) (δ : Poly K) (u : List (Poly K)) =>
  (((s.fins.zip m.fin).flatMap fun fd => (fd.1.places.zip fd.2).flatMap fun wd => condFinC C B δ wd.1 wd.2 u) : List K) := rfl

example : @_root_.Risch.GC.C6c.uStarC = fun {K : Type} [Field K] [DecidableEq K] (n M : ℕ) (δs : List ℤ) (u : List (Poly K)) =>
  (((List.range n).map fun j => recip (lget u j) (((M : ℤ) - δs.getD j 0).toNat)) : List (Poly K)) := rfl

example : @_root_.Risch.GC.C6c.condAtInfC = fun {K : Type} [Field K] [DecidableEq K] {W : Type} (D : Curve K) (Bi : OrderBasis K) (w : Risch.GC.K.PlaceWK K W) (lo : ℤ) (v : List (Poly K)) =>
  ((let T := max (w.M + 1) (w.ys.length + 1)
  let ns := w.elemSeries D Bi T v
  (List.range (((sord w.μ T ns.2 : ℕ) : ℤ) + lo).toNat).flatMap fun k => resCoords w.μ (lget ns.1 k)) : List K) := rfl

example : @_root_.Risch.GC.C6c.condInfC = fun {K : Type} [Field K] [DecidableEq K] {W : Type} (C : Curve K) (Bi : OrderBasis K) (δs : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults) (M dδ : ℕ) (u : List (Poly K)) =>
  (((s.inf.places.zip m.inf).flatMap fun wm =>
    condAtInfC C.atInf Bi wm.1 ((wm.1.e : ℤ) * ((M : ℤ) - dδ) + wm.2) (uStarC C.n M δs u)) : List K) := rfl

example : @_root_.Risch.GC.C6c.unkC = fun (n M : ℕ) (δs : List ℤ) =>
  (((List.range n).flatMap fun j => (List.range (((M : ℤ) - δs.getD j 0 + 1).toNat)).map fun l => (j, l)) : List (ℕ × ℕ)) := rfl

example : @_root_.Risch.GC.C6c.boundC = fun (dδ : ℕ) (m : Mults) =>
  ((((dδ : ℤ) - M4.P6.minInfP m).toNat) : ℕ) := rfl

example : @_root_.Risch.GC.C6c.invOfC = fun {K : Type} [Field K] [DecidableEq K] (C : Curve K) (mc : MaxCert K) (u : List (Poly K)) (δ δ' : Poly K) (us' : List (ℕ × ℕ)) =>
  ((let n := C.n
  let Ps : List (List (Poly K)) := us'.map fun c => prodCoords n mc u (M2.monoUK n c.1 c.2)
  let rhs := lscale (δ * δ') mc.one
  let D2 := max (Ps.foldl (fun a P => max a (M2.maxDegK P)) 0) (M2.maxDegK rhs)
  let rows := n * (D2 + 1)
  let A : Matrix (Fin rows) (Fin us'.length) K := fun r c =>
    (lget (Ps.getD c []) (r / (D2 + 1))).coeff (r % (D2 + 1))
  let b : Fin rows → K := fun r => (lget rhs (r / (D2 + 1))).coeff (r % (D2 + 1))
  match Risch.Linear.solveF rows us'.length A b with
  | .inr _ => none
  | .inl x => some (M2.combUK n us' fun c => if h : c < us'.length then x ⟨c, h⟩ else 0)) : Option (List (Poly K))) := rfl

example : @_root_.Risch.GC.C6c.prinOfC = fun {K : Type} [Field K] [DecidableEq K] {W : Type} (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (δs : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults) =>
  ((let n := C.n
  let ps := s.fins.map (·.π)
  let aexp := (s.fins.zip m.fin).map fun fd => M2.clearExpK fd.1 fd.2
  let aexp' := (s.fins.zip (M1.negM m).fin).map fun fd => M2.clearExpK fd.1 fd.2
  let δ := piPow ps aexp
  let δ' := piPow ps aexp'
  let M := boundC δ.natDegree m
  let us := unkC n M δs
  let col : ℕ × ℕ → List K := fun c =>
    condAllC C B s m δ (M2.monoUK n c.1 c.2) ++ condInfC C Bi δs s m M δ.natDegree (M2.monoUK n c.1 c.2)
  let rows := (col (0, 0)).length
  let cols : List (List K) := us.map col
  let A : Matrix (Fin rows) (Fin us.length) K := fun r c => (cols.getD c []).getD r 0
  match (Risch.Linear.kernelF rows us.length A).find? (fun v => decide (v ≠ 0)) with
  | none => none
  | some v =>
    let u := M2.combUK n us fun c => if h : c < us.length then v ⟨c, h⟩ else 0
    match invOfC C mc u δ δ' (unkC n (boundC δ'.natDegree (M1.negM m)) δs) with
    | none => none
    | some u' =>
      let pc : PCert K := ⟨u, aexp, u', aexp'⟩
      if Risch.GC.K.checkPrinRest C B mc s m (M2.zeroOnK s) pc then some pc else none) : Option (PCert K)) := rfl

example : @_root_.Risch.GC.C6c.kMaxC = fun {K : Type} [Field K] [DecidableEq K] (C : Curve K) (B : OrderBasis K) (δs : List ℤ) (M : ℕ) =>
  ((let n := C.n
  (List.range n).foldl (fun a i => max a ((List.range n).foldl (fun b j =>
    max b (((M : ℤ) - δs.getD j 0).toNat + (denExcept B n j).natDegree + (lget (B.num.getD j []) i).natDegree)) 0 +
      C.infExp * i)) 0) : ℕ) := rfl

example : @_root_.Risch.GC.C6c.precC = fun {K : Type} [Field K] [DecidableEq K] {W : Type} (C : Curve K) (B Bi : OrderBasis K) (δs : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults) =>
  ((let δ := piPow (s.fins.map (·.π)) ((s.fins.zip m.fin).map fun fd => M2.clearExpK fd.1 fd.2)
  let M := boundC δ.natDegree m
  let Q := δ * denExcept B C.n C.n
  ((s.fins.zip m.fin).all fun fd => (fd.1.places.zip fd.2).all fun wd =>
    (Risch.GC.K.finBand C B δ wd.1 (-wd.2) []).2.2 && (Risch.GC.K.finBand C B δ wd.1 0 []).2.2) &&
  (s.inf.places.zip m.inf).all fun wm =>
    let T := max (wm.1.M + 1) (wm.1.ys.length + 1)
    let o := sord wm.1.μ T (wm.1.elemSeries C.atInf Bi T []).2
    decide (o < T) &&
    decide ((o : ℤ) + wm.1.e * ((M : ℤ) - δ.natDegree) + wm.2 ≤ wm.1.ys.length) &&
    decide ((wm.1.e : ℤ) * ((kMaxC C B δs M : ℤ) - Q.natDegree) + wm.2 < wm.1.ys.length)) : Bool) := rfl

example : @_root_.Risch.GC.C6c.precNC = fun {K : Type} [Field K] [DecidableEq K] {W : Type} (C : Curve K) (B Bi : OrderBasis K) (δs : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults) =>
  ((let δ := piPow (s.fins.map (·.π)) ((s.fins.zip m.fin).map fun fd => M2.clearExpK fd.1 fd.2)
  let M := boundC δ.natDegree m
  let Q := δ * denExcept B C.n C.n
  let dA := denExcept B C.n C.n
  let dI := denExcept Bi C.n C.n
  let fin : List ℕ := (s.fins.zip m.fin).flatMap fun fd => (fd.1.places.zip fd.2).map fun wd =>
    ((((wd.1.e * (C2.vpi fd.1.π dA + C2.vpi fd.1.π δ) : ℕ) : ℤ) + max wd.2 0 + wd.1.e).toNat)
  let inf : List ℕ := (s.inf.places.zip m.inf).map fun wm =>
    max ((((wm.1.e * C2.vpi pXK dI : ℕ) : ℤ) + (wm.1.e : ℤ) * ((M : ℤ) - δ.natDegree) + wm.2 + 1).toNat)
      (((wm.1.e : ℤ) * ((kMaxC C B δs M : ℤ) - Q.natDegree) + wm.2 + 1).toNat)
  (fin ++ inf).foldl max 0) : ℕ) := rfl

example : @_root_.Risch.GC.C6c.liftW1 = fun {K : Type} [Field K] [DecidableEq K] {W : Type} (D : Curve K) (w : Risch.GC.K.PlaceWK K W) =>
  ((let w1 : Risch.GC.K.PlaceWK K W := { w with ys := w.ys ++ [w.z0], M := w.M + 1 }
  let G := w1.G D (w1.M + 2)
  { w1 with z0 := nred w.μ (-(lget (G.getD 0 []) w1.M) * w.dinv) }) : Risch.GC.K.PlaceWK K W) := rfl

example : @_root_.Risch.GC.C6c.liftSuppC = fun {K : Type} [Field K] [DecidableEq K] {W : Type} (C : Curve K) (s : Risch.GC.K.WSuppK K W) (N : ℕ) =>
  ((⟨s.fins.map fun fw => { fw with places := fw.places.map fun w => liftWN C w N },
    { s.inf with places := s.inf.places.map fun w => liftWN C.atInf w N }⟩) : Risch.GC.K.WSuppK K W) := rfl

example : @_root_.Risch.GC.C6c.aeltOfBK = fun {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)] (n : ℕ) (B : OrderBasis (NF P)) (u : List (Poly (NF P))) (δ : Poly (NF P)) =>
  ((aeltOfK (numPolyL B n u) (δ * denExcept B n n)) : AElt) := rfl

example : @_root_.Risch.GC.C6c.remC = fun (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) =>
  (((C3.hermC inp.C B (gC inp B mc)).r) : BElt) := rfl

example : @_root_.Risch.GC.C6c.rbFactorC0 = fun (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (δ : List ℤ) (i : ℕ) [Fact (Irreducible (C6a.resFieldC inp.C B mc (remC inp B mc) i).poly)] =>
  ((let P := C6a.resFieldC inp.C B mc (remC inp B mc) i
  let CK := inp.C.baseChange (NF P)
  let BK : OrderBasis (NF P) := OrderBasis.bc B
  let mcK : MaxCert (NF P) := MaxCert.bc mc
  let BiK : OrderBasis (NF P) := OrderBasis.bc Bi
  match C6a.resDivCK inp.C B mc (remC inp B mc) i with
  | none => .noOrder
  | some (m, s, mDs) =>
    let ds : List (ℕ × Mults) := mDs.map fun Δ => (scaleOf Δ, divMults (scaleOf Δ) Δ)
    if ds.any (fun gd => degWK s gd.2 != 0) then .notPrin
    else
      let s' := liftSuppC CK s ((ds.map fun gd => precNC CK BK BiK δ s gd.2).foldl max 0)
      let us := ds.map fun gd => (prinOfC CK BK mcK BiK δ s' gd.2).map fun pc =>
        aeltOfBK inp.C.n BK pc.u (piPow (s'.fins.map (·.π)) pc.aexp)
      if us.all Option.isSome then .ok m 1 (ds.map (·.1)) (us.map (·.getD default)) else .notPrin) : RBOut) := rfl

example : @_root_.Risch.GC.C6c.rbAtC0 = fun (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (δ : List ℤ) (i : ℕ) =>
  ((let Rs := C6a.resFactorsC inp.C B mc (remC inp B mc)
  if hc : 2 ≤ (Rs.getD i 0).natDegree ∧ checkIrrZ (Rs.getD i 0) (zcertOf (Rs.getD i 0)) = true then
    haveI := factResFieldC inp.C B mc (remC inp B mc) i hc.1 hc.2
    rbFactorC0 inp B mc Bi δ i
  else if (Rs.getD i 0).natDegree ≤ 1 then .ok 1 1 [] [] else .noOrder) : RBOut) := rfl

example : @_root_.Risch.GC.C6c.logBlocksC0 = fun (Rs : List PQ) (cs : List (List PQ)) (ms Ns : List ℕ) (gs : List (List ℕ)) (us : List (List AElt)) =>
  (((List.range Rs.length).filterMap fun i =>
    if 2 ≤ (Rs.getD i 0).natDegree then
      some (Rs.getD i 0, logEntries (Rs.getD i 0).natDegree (cs.getD i []) (ms.getD i 1) (Ns.getD i 1)
        (gs.getD i []) (us.getD i []))
    else none) : List (PQ × List (PQ × AElt))) := rfl

example : @_root_.Risch.GC.C6c.rbBranchC0 = fun (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (δ : List ℤ) =>
  ((let Rs := C6a.resFactorsC inp.C B mc (remC inp B mc)
  match psiOf C4.F Rs with
  | none => .refused .outOfScope
  | some cs =>
    let outs := (List.range Rs.length).map (rbAtC0 inp B mc Bi δ)
    if outs.any RBOut.isNoOrder then .refused .outOfScope
    else if outs.any RBOut.isNotPrin then .notElementary
    else
      let lb := logBlocksC0 Rs cs (outs.map RBOut.mOf) (outs.map RBOut.NOf) (outs.map RBOut.gsOf)
        (outs.map RBOut.usOf)
      match residueFreeC (M1.remIn inp (bReduce (M4.P8.remBlocksP inp lb))) B mc δ with
      | .integral a => .integral ⟨a.v, a.blocks ++ lb⟩
      | .notElementary => .notElementary
      | .refused why => .refused why) : AlgResult2 inp) := rfl

example : @_root_.Risch.GC.C6c.ratBranchC0 = fun (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (δ : List ℤ) =>
  ((match C4.resDivC inp.C B mc (remC inp B mc) with
  | none => .refused .outOfScope
  | some (m, s, Δ) =>
    let g := scaleOf Δ
    let m₁ := divMults g Δ
    if degWK s m₁ != 0 then .notElementary
    else
      let s' := liftSuppC inp.C s (precNC inp.C B Bi δ s m₁)
      match prinOfC inp.C B mc Bi δ s' m₁ with
      | none => .notElementary
      | some pc =>
        let bs : List (PQ × List (PQ × AElt)) :=
          [(pX, [(pC ((g : ℚ) / (m : ℚ)), aeltOfB inp.C.n B ⟨pc.u, piPow (s'.fins.map (·.π)) pc.aexp⟩)])]
        match residueFreeC (M1.remIn inp (bReduce (M4.P8.remBlocksP inp bs))) B mc δ with
        | .integral a => .integral ⟨a.v, a.blocks ++ bs⟩
        | .notElementary => .notElementary
        | .refused why => .refused why) : AlgResult2 inp) := rfl

example : @_root_.Risch.GC.C6c.genusMC = fun (inp : AlgInput) =>
  ((match R2.absIrrDecide inp.C with
  | .accept _ _ _ _ δ => C5c.genusC δ
  | _ => 0) : ℕ) := rfl

example : @_root_.Risch.GC.C6c.CG5C = fun (C : Curve) (hC : Irreducible C.toPolyK) =>
  ((haveI : Fact (Irreducible C.toPolyK) := ⟨hC⟩
  ∀ B mc Bi mci δ, R2.absIrrDecide C = .accept B mc Bi mci δ → ∀ g : BElt, g.d ≠ 0 →
    C4.resZeroC C B mc (C3.hermC C B g).r = true → ∃ w : FF C, w′ = BElt.val C B (C3.hermC C B g).r) : Prop) := rfl

example : @_root_.Risch.GC.C6c.ResThmC = fun (C : Curve) (hC : Irreducible C.toPolyK) =>
  ((haveI : Fact (Irreducible C.toPolyK) := ⟨hC⟩
  ∀ B mc Bi mci δ, R2.absIrrDecide C = .accept B mc Bi mci δ → ∀ g : BElt, g.d ≠ 0 →
    ∀ s, C4.resSuppC C B mc (C3.hermC C B g).r = some s →
    ∀ qs qi, s.fins.mapM (fun fw => fw.places.mapM fun w => C4.readFinC C B (C3.hermC C B g).r (C4.ofK w)) = some qs →
      s.inf.places.mapM (fun w => C4.readInfC C B (C3.hermC C B g).r (C4.ofK w)) = some qi →
      ((s.fins.zip qs).map fun fv => ((fv.1.places.zip fv.2).map fun wv => M2.trK wv.1.μ (nred wv.1.μ wv.2)).sum).sum +
        ((s.inf.places.zip qi).map fun wv => M2.trK wv.1.μ (nred wv.1.μ wv.2)).sum = 0) : Prop) := rfl

example : @_root_.Risch.GC.C6c.integrateMC0 = fun (inp : AlgInput) =>
  ((if inp.C.Valid = false then .refused .invalidCurve else
  if inp.den = 0 then .refused .zeroDenominator else
  match R2.absIrrDecide inp.C with
  | .accept B mc Bi mci δ =>
    if AC.checkAccept inp.C B mc Bi mci δ && C5c.genusC δ == 0 then
      if C4.resZeroC inp.C B mc (remC inp B mc) then residueFreeC inp B mc δ
      else if C4.resRatC inp.C B mc (remC inp B mc) then ratBranchC0 inp B mc Bi δ
      else rbBranchC0 inp B mc Bi δ
    else .refused .outOfScope
  | _ => .refused .outOfScope) : AlgResult2 inp) := rfl

-- `liftWN` (structural recursion) by its two equations, which determine it.
example {K : Type} [Field K] [DecidableEq K] {W : Type} (D : Curve K) (w : Risch.GC.K.PlaceWK K W) :
    liftWN D w 0 = w := rfl

example {K : Type} [Field K] [DecidableEq K] {W : Type} (D : Curve K) (w : Risch.GC.K.PlaceWK K W) (k : ℕ) :
    liftWN D w (k + 1) = liftWN D (liftW1 D w) k := rfl

end C6c12Body

/-! C6c-6's statements (S1–S3, S5–S13; S4 was dropped, §28.19), the signed draft's text (frozen-v3 `d7b1a519…`, §28.17–§28.21),
with the draft's section variables. -/
section C6c6
open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField Risch.GC.C6c
open scoped Differential Risch
local notation "tp" => CPolynomial.toPoly

local instance instFactMonicC6c6 (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

section Semantic
variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

-- C6c-6-S1 (the signed draft's text, frozen-v3 `d7b1a519…`)
theorem resDivC_res [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis} {mc : MaxCert}
    {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) (hrat : C4.resRatC inp.C B mc (remC inp B mc) = true) {m : ℕ}
    {s : Risch.GC.K.WSuppK ℚ (IrrCert × Option ZCert)} {Δ : Mults}
    (hs : C4.resDivC inp.C B mc (remC inp B mc) = some (m, s, Δ))
    (R : AlgReal inp Ck L) (p : DPlace Ck L) (Q : Risch.GC.K.Place inp.C) (e : ℕ) (hpQ : DOverC R p Q e) :
    (m : Ck) * p.res R.gVal = (e : Ck) * (Risch.GC.K.wdivFun inp.C s Δ Q : Ck) := by
  exact _root_.Risch.GC.C6c.resDivC_res hC hA hd hrat hs R p Q e hpQ

example : type_of% @resDivC_res = type_of% @_root_.Risch.GC.C6c.resDivC_res := rfl
#same_binders resDivC_res _root_.Risch.GC.C6c.resDivC_res

-- C6c-6-S2 (the signed draft's text, frozen-v3 `d7b1a519…`)
theorem resDivCK_res [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis} {mc : MaxCert}
    {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) (i : ℕ) (hi : i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length)
    (h2 : 2 ≤ ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree)
    [Fact (Irreducible (C6a.resFieldC inp.C B mc (remC inp B mc) i).poly)]
    [Fact (Irreducible (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))).toPolyK)] {m : ℕ}
    {s : Risch.GC.K.WSuppK (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)) Unit} {mDs : List Mults}
    (hs : C6a.resDivCK inp.C B mc (remC inp B mc) i = some (m, s, mDs)) (k : ℕ) (hk : k < mDs.length)
    (R : AlgReal inp Ck L) (τ : NF (C6a.resFieldC inp.C B mc (remC inp B mc) i) →+* Ck) (p : DPlace Ck L)
    (Q : Risch.GC.K.Place (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)))) (e : ℕ)
    (hpQ : DOverK (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)) R τ p Q e) :
    ∃ a : NF (C6a.resFieldC inp.C B mc (remC inp B mc) i), τ a = avgOver (τ NF.gen) (p.res R.gVal) ∧
      (m : ℚ) * crdK (C6a.resFieldC inp.C B mc (remC inp B mc) i) a k =
        (e : ℚ) * (Risch.GC.K.wdivFun (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) s
          (mDs.getD k default) Q : ℚ) := by
  exact _root_.Risch.GC.C6c.resDivCK_res hC hA hd i hi h2 hs k hk R τ p Q e hpQ

example : type_of% @resDivCK_res = type_of% @_root_.Risch.GC.C6c.resDivCK_res := rfl
#same_binders resDivCK_res _root_.Risch.GC.C6c.resDivCK_res

-- C6c-6-S3 (the signed draft's text, frozen-v3 `d7b1a519…`)
theorem residueFree_of_resZeroC [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) (hz : C4.resZeroC inp.C B mc (remC inp B mc) = true)
    (R : AlgReal inp Ck L) (p : DPlace Ck L) : p.res R.gVal = 0 := by
  exact _root_.Risch.GC.C6c.residueFree_of_resZeroC hC hA hd hz R p

example : type_of% @residueFree_of_resZeroC = type_of% @_root_.Risch.GC.C6c.residueFree_of_resZeroC := rfl
#same_binders residueFree_of_resZeroC _root_.Risch.GC.C6c.residueFree_of_resZeroC

-- C6c-6-S5 (the signed draft's text, frozen-v3 `d7b1a519…`)
theorem const_of_order_zeroC [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (R : AlgReal inp Ck L) (w : L) (hw : w ≠ 0) (hord : ∀ p : DPlace Ck L, (p.φ w).order = 0) : w′ = 0 := by
  exact _root_.Risch.GC.C6c.const_of_order_zeroC hC hA R w hw hord

example : type_of% @const_of_order_zeroC = type_of% @_root_.Risch.GC.C6c.const_of_order_zeroC := rfl
#same_binders const_of_order_zeroC _root_.Risch.GC.C6c.const_of_order_zeroC

-- C6c-6-S6 (the signed draft's text, frozen-v3 `d7b1a519…`)
theorem elementary_iff_of_residueFree_C [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (R : AlgReal inp Ck L) (h0 : ∀ p : DPlace Ck L, p.res R.gVal = 0) :
    HasElementaryIntegralAnyConstants L R.gVal ↔ ∃ v : L, v′ = R.gVal := by
  exact _root_.Risch.GC.C6c.elementary_iff_of_residueFree_C hC hA R h0

example : type_of% @elementary_iff_of_residueFree_C = type_of% @_root_.Risch.GC.C6c.elementary_iff_of_residueFree_C := rfl
#same_binders elementary_iff_of_residueFree_C _root_.Risch.GC.C6c.elementary_iff_of_residueFree_C

-- C6c-6-S7 (the signed draft's text, frozen-v3 `d7b1a519…`)
theorem antideriv_descentC [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) (R : AlgReal inp Ck L)
    (z : FF inp.C) (h : ∃ v : L, v′ = M1.embR R z) : ∃ w : FF inp.C, w′ = z := by
  exact _root_.Risch.GC.C6c.antideriv_descentC hC R z h

example : type_of% @antideriv_descentC = type_of% @_root_.Risch.GC.C6c.antideriv_descentC := rfl
#same_binders antideriv_descentC _root_.Risch.GC.C6c.antideriv_descentC

end Semantic

section Degree
variable {K : Type} [Field K] [DecidableEq K] [PerfectField K] {W : Type} [Inhabited W]

-- C6c-6-S8 (the signed draft's text, frozen-v3 `d7b1a519…`)
theorem deg_wdiv_eq_degWK (S : IrrCertSystem K W) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    [Algebra.IsSeparable (RatFunc K) (FF C)] {B : OrderBasis K} {mc : MaxCert K} {Bs : OrderBasis K}
    {mcs : MaxCert K} (s : Risch.GC.K.WSuppK K W) (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) :
    C5c.Divisor.deg C D = degWK s m := by
  exact _root_.Risch.GC.C6c.deg_wdiv_eq_degWK S C s hs m hm D hD

example : type_of% @deg_wdiv_eq_degWK = type_of% @_root_.Risch.GC.C6c.deg_wdiv_eq_degWK := rfl
#same_binders deg_wdiv_eq_degWK _root_.Risch.GC.C6c.deg_wdiv_eq_degWK

end Degree

section Torsion
variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

-- C6c-6-S9 (the signed draft's text, frozen-v3 `d7b1a519…`)
theorem torsion_of_elementary_CQ [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) (hrat : C4.resRatC inp.C B mc (remC inp B mc) = true) {m : ℕ}
    {s : Risch.GC.K.WSuppK ℚ (IrrCert × Option ZCert)} {Δ : Mults}
    (hs : C4.resDivC inp.C B mc (remC inp B mc) = some (m, s, Δ))
    (R : AlgReal inp Ck L) (hel : HasElementaryIntegralAnyConstants L R.gVal)
    (D : Risch.GC.K.Divisor inp.C) (hD : ⇑D = Risch.GC.K.wdivFun inp.C s Δ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ a, Risch.GC.K.PrincipalRel inp.C (N • D) 0 a := by
  exact _root_.Risch.GC.C6c.torsion_of_elementary_CQ hC hA hd hrat hs R hel D hD

example : type_of% @torsion_of_elementary_CQ = type_of% @_root_.Risch.GC.C6c.torsion_of_elementary_CQ := rfl
#same_binders torsion_of_elementary_CQ _root_.Risch.GC.C6c.torsion_of_elementary_CQ

-- C6c-6-S10 (the signed draft's text, frozen-v3 `d7b1a519…`)
theorem torsion_of_elementary_CK [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) (i : ℕ) (hi : i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length)
    (h2 : 2 ≤ ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree)
    [Fact (Irreducible (C6a.resFieldC inp.C B mc (remC inp B mc) i).poly)]
    [Fact (Irreducible (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))).toPolyK)] {m : ℕ}
    {s : Risch.GC.K.WSuppK (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)) Unit} {mDs : List Mults}
    (hs : C6a.resDivCK inp.C B mc (remC inp B mc) i = some (m, s, mDs)) (k : ℕ) (hk : k < mDs.length)
    (R : AlgReal inp Ck L) (hel : HasElementaryIntegralAnyConstants L R.gVal)
    (D : Risch.GC.K.Divisor (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))))
    (hD : ⇑D = Risch.GC.K.wdivFun (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) s
      (mDs.getD k default)) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ a, Risch.GC.K.PrincipalRel
      (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) (N • D) 0 a := by
  exact _root_.Risch.GC.C6c.torsion_of_elementary_CK hC hA hd i hi h2 hs k hk R hel D hD

example : type_of% @torsion_of_elementary_CK = type_of% @_root_.Risch.GC.C6c.torsion_of_elementary_CK := rfl
#same_binders torsion_of_elementary_CK _root_.Risch.GC.C6c.torsion_of_elementary_CK

-- C6c-6-S11 (the signed draft's text, frozen-v3 `d7b1a519…`)
theorem ratTail_residueFree [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) (hrat : C4.resRatC inp.C B mc (remC inp B mc) = true) {m : ℕ}
    {s : Risch.GC.K.WSuppK ℚ (IrrCert × Option ZCert)} {Δ : Mults}
    (hs : C4.resDivC inp.C B mc (remC inp B mc) = some (m, s, Δ))
    (hdeg : degWK s (divMults (scaleOf Δ) Δ) = 0) {pc : PCert ℚ}
    (hpc : prinOfC inp.C B mc Bi δ (liftSuppC inp.C s (precNC inp.C B Bi δ s (divMults (scaleOf Δ) Δ)))
      (divMults (scaleOf Δ) Δ) = some pc)
    (R : AlgReal inp Ck L) (p : DPlace Ck L) :
    p.res (R.gVal - (([(pX, [(pC ((scaleOf Δ : ℚ) / (m : ℚ)), aeltOfB inp.C.n B ⟨pc.u,
      piPow ((liftSuppC inp.C s (precNC inp.C B Bi δ s (divMults (scaleOf Δ) Δ))).fins.map (·.π)) pc.aexp⟩)])] :
        List (PQ × List (PQ × AElt))).map (blockVal R)).sum) = 0 := by
  exact _root_.Risch.GC.C6c.ratTail_residueFree hC hA hd hrat hs hdeg hpc R p

example : type_of% @ratTail_residueFree = type_of% @_root_.Risch.GC.C6c.ratTail_residueFree := rfl
#same_binders ratTail_residueFree _root_.Risch.GC.C6c.ratTail_residueFree

-- C6c-6-S12 (the signed draft's text, frozen-v3 `d7b1a519…`)
theorem rbTail_residueFree [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) {cs : List (List PQ)}
    (hnl : ∃ Ri ∈ C6a.resFactorsC inp.C B mc (remC inp B mc), 2 ≤ Ri.natDegree)
    (hcs : psiOf C4.F (C6a.resFactorsC inp.C B mc (remC inp B mc)) = some cs)
    (hout : ∀ i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length,
      (rbAtC0 inp B mc Bi δ i).isNoOrder = false ∧ (rbAtC0 inp B mc Bi δ i).isNotPrin = false)
    (R : AlgReal inp Ck L) (p : DPlace Ck L) :
    p.res (R.gVal - ((logBlocksC0 (C6a.resFactorsC inp.C B mc (remC inp B mc)) cs
      (((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map (rbAtC0 inp B mc Bi δ)).map RBOut.mOf)
      (((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map (rbAtC0 inp B mc Bi δ)).map RBOut.NOf)
      (((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map (rbAtC0 inp B mc Bi δ)).map RBOut.gsOf)
      (((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map (rbAtC0 inp B mc Bi δ)).map
        RBOut.usOf)).map (blockVal R)).sum) = 0 := by
  exact _root_.Risch.GC.C6c.rbTail_residueFree hC hA hd hnl hcs hout R p

example : type_of% @rbTail_residueFree = type_of% @_root_.Risch.GC.C6c.rbTail_residueFree := rfl
#same_binders rbTail_residueFree _root_.Risch.GC.C6c.rbTail_residueFree

end Torsion

-- C6c-6-S13 (the signed draft's text, frozen-v3 `d7b1a519…`)
theorem integrateMC0_sound (inp : AlgInput) (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) : (integrateMC0 inp).Holds R := by
  exact _root_.Risch.GC.C6c.integrateMC0_sound inp Ck L R

example : type_of% @integrateMC0_sound = type_of% @_root_.Risch.GC.C6c.integrateMC0_sound := rfl
#same_binders integrateMC0_sound _root_.Risch.GC.C6c.integrateMC0_sound

end C6c6

/-! C6c-6's new definition, as a body pin (the body-pinning rule, §18.17): D1 `DOverC`, the only definition the
pinned statements name that C6c-6 adds. -/
section C6c6Body
open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField Risch.GC.C6c
open scoped Differential Risch

example : @_root_.Risch.GC.C6c.DOverC = fun {inp : AlgInput} {Ck L : Type} [Field Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] [Fact (Irreducible inp.C.toPolyK)] (R : AlgReal inp Ck L) (p : DPlace Ck L)
    (P : Risch.GC.K.Place inp.C) (e : ℕ) =>
  ((1 ≤ e ∧ ∀ (a : FF inp.C) (j : ℤ), a ≠ 0 → Risch.GC.K.Place.val inp.C P a = WithZero.exp (-j) →
    (p.φ (M1.embR R a)).order = (e : ℤ) * j) : Prop) := rfl

end C6c6Body

end Adr65Check
