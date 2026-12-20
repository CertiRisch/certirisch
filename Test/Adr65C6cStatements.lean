import Risch

/-!
# ADR 0065 C1's statements (draft, for sign-off), machine-checked against the repository

Each copy is the proposed text, proved by the repository lemma of the same name, plus
`type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as `Test/Adr25Statements.lean`). If a
repository statement drifts from its text, this file stops compiling. Negative control:
`scripts/test_adr65_statements.py`. Docstrings are not compared.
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
