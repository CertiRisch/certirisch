import Risch.C7a.Run
import Risch.C7a.Reads
import Risch.C7a.NonVac
import Risch.C7a.Monic
import Risch.C7a.AC4

/-!
# ADR 0065 C7a's statements (§29.7 v2.1 and §29.8), machine-checked against the repository

Each signed theorem is restated verbatim from its frozen draft (`~/scratch/c7a/draft/frozen-v2.1/DraftC7a.lean`, sha256
`58570372…`; `~/scratch/c7a/draft/frozen-ac4/AC4Lemmas.lean`, sha256 `140a28a4…`), proved by the repository lemma of
the same name, plus `type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as `Test/Adr65Statements.lean`).
The copies live in `Risch.C7a.Pin`, so the names in their texts resolve to the library's definitions. Every signed
definition whose body is signed is body-pinned (`rfl` against a verbatim copy; recursive ones by their equations); the
untrusted bodies (`inpOf3`, `monicModel`, `prodR`) are not. If a repository text drifts, this file stops compiling.
Negative control: `scripts/test_adr65c7a_statements.py`. Docstrings are not compared.
-/

set_option linter.unusedVariables false
-- the copies are proved uniformly by `apply <repo lemma> <;> assumption`, which leaves no goal for some
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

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

open Polynomial CompPoly
open scoped Differential

namespace Risch.C7a.Pin

open Risch Risch.Build Risch.Route Risch.GC Risch.GCRoute Risch.AlgC Risch.AlgC.M2 Risch.G0

local notation "τ" => CompPoly.CPolynomial.toPoly

/-! ### v2.1 (§29.7, sha256 58570372…) -/

-- inpOf3: untrusted body (signed as such); its signature only
example : type_of% @_root_.Risch.C7a.inpOf3 = type_of% @_root_.Risch.C7a.inpOf3 := rfl

-- checkSrc3: body pin in the definitions section below

-- runC7a: body pin in the definitions section below

-- Reads: body pin in the definitions section below

-- bridge3
theorem bridge3 {L : Type} [Field L] [Differential L] (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    [Algebra C L] [CharZero L] (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1) (e : Expr)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (p : XYProblem) (hp : toXY e = some p) (inp : AlgInput) (hi : inpOf3 p = some inp)
    (hs : checkSrc3 p inp = true) :
    ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : AlgReal inp C K, ((R.gVal : K) : L) = e.eval S X ∧
        (HasElementaryIntegralAnyConstants L (e.eval S X) → HasElementaryIntegralAnyConstants K R.gVal) := by
  apply _root_.Risch.C7a.bridge3 <;> assumption

example : type_of% @bridge3 = type_of% @_root_.Risch.C7a.bridge3 := rfl
#same_binders bridge3 _root_.Risch.C7a.bridge3

-- reads_of_sound
theorem reads_of_sound {L : Type} [Field L] [Differential L] (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    [Algebra C L] [CharZero L] (e : Expr) (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (p : XYProblem) (hp : toXY e = some p) (inp : AlgInput) (hi : inpOf3 p = some inp)
    (hs : checkSrc3 p inp = true) (r : AlgResult2 inp)
    (hr : ∀ (Ck L' : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L'] [Differential L'] [Algebra Ck L']
      [CharZero L'] (R : AlgReal inp Ck L'), r.Holds R) :
    Reads C S X e r := by
  apply _root_.Risch.C7a.reads_of_sound <;> assumption

example : type_of% @reads_of_sound = type_of% @_root_.Risch.C7a.reads_of_sound := rfl
#same_binders reads_of_sound _root_.Risch.C7a.reads_of_sound

-- runC7a_reads
theorem runC7a_reads {L : Type} [Field L] [Differential L] (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    [Algebra C L] [CharZero L] (e : Expr) (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (p : XYProblem) (hp : toXY e = some p) (inp : AlgInput) (hi : inpOf3 p = some inp)
    (hs : checkSrc3 p inp = true) :
    Reads C S X e (runC7a inp) := by
  apply _root_.Risch.C7a.runC7a_reads <;> assumption

example : type_of% @runC7a_reads = type_of% @_root_.Risch.C7a.runC7a_reads := rfl
#same_binders runC7a_reads _root_.Risch.C7a.runC7a_reads

-- runC7a_sound
theorem runC7a_sound (inp : AlgInput) (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) : (runC7a inp).Holds R := by
  apply _root_.Risch.C7a.runC7a_sound <;> assumption

example : type_of% @runC7a_sound = type_of% @_root_.Risch.C7a.runC7a_sound := rfl
#same_binders runC7a_sound _root_.Risch.C7a.runC7a_sound

-- runC7a_germ
theorem runC7a_germ {z₀ : ℂ} {inp : AlgInput} {Y : Risch.Analytic.M z₀}
    (hY : Risch.Analytic.A8.CurveBranch z₀ inp Y) : Risch.Analytic.A8.GermHolds hY (runC7a inp) := by
  apply _root_.Risch.C7a.runC7a_germ <;> assumption

example : type_of% @runC7a_germ = type_of% @_root_.Risch.C7a.runC7a_germ := rfl
#same_binders runC7a_germ _root_.Risch.C7a.runC7a_germ

-- runC7a_refused
theorem runC7a_refused (inp : AlgInput) (why : AlgRefuse) (h : runC7a inp = .refused why) :
    why.Meaning (fun inp => Risch.GC.C6c.SC inp ∧ Risch.GC.C6c.genusMC inp = 0) inp := by
  apply _root_.Risch.C7a.runC7a_refused <;> assumption

example : type_of% @runC7a_refused = type_of% @_root_.Risch.C7a.runC7a_refused := rfl
#same_binders runC7a_refused _root_.Risch.C7a.runC7a_refused

-- e13: body pin in the definitions section below

-- nonvacuous13
theorem nonvacuous13 :
    ∃ (p : XYProblem) (inp : AlgInput), toXY e13 = some p ∧ inpOf3 p = some inp ∧ checkSrc3 p inp = true ∧
      ∃ (F : Type) (_ : Field F) (_ : Differential F) (_ : Algebra ℂ F) (_ : CharZero F) (S : ExpLog F) (X : F),
        (∀ c : ℂ, (algebraMap ℂ F c)′ = 0) ∧ (∀ y : F, y′ = 0 → y ∈ (algebraMap ℂ F).range) ∧ X′ = 1 ∧
        IntermediateField.adjoin ℂ (insert X {y | ∃ s ∈ e13.subterms, y = s.eval S X}) = ⊤ ∧ e13.Defined S X := by
  apply _root_.Risch.C7a.nonvacuous13 <;> assumption

example : type_of% @nonvacuous13 = type_of% @_root_.Risch.C7a.nonvacuous13 := rfl
#same_binders nonvacuous13 _root_.Risch.C7a.nonvacuous13

-- monicModel: untrusted body (signed as such); its signature only
example : type_of% @_root_.Risch.C7a.monicModel = type_of% @_root_.Risch.C7a.monicModel := rfl

-- monic_reads
theorem monic_reads (F : List PQ) (rNum : List PQ) (rDen : PQ) (inp : AlgInput) (a : PQ)
    (hm : monicModel F rNum rDen = some (inp, a)) {L : Type} [Field L] [Differential L] (C : Type) [Field C]
    [Algebra C L] [CharZero L] (x y : L) (hx : x′ = 1)
    (hF : ((List.range F.length).map fun i =>
      (CPolynomial.toPoly (F.getD i 0)).eval₂ (algebraMap ℚ L) x * y ^ i).sum = 0)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (hC : ∀ z : L, z′ = 0 → z ∈ (algebraMap C L).range)
    (hgen : IntermediateField.adjoin C {x, y} = ⊤) :
    ∃ R : AlgReal inp C L, R.x = x ∧ R.y = (CPolynomial.toPoly a).eval₂ (algebraMap ℚ L) x * y ∧
      R.gVal = ((List.range rNum.length).map fun i =>
        (CPolynomial.toPoly (rNum.getD i 0)).eval₂ (algebraMap ℚ L) x * y ^ i).sum /
        (CPolynomial.toPoly rDen).eval₂ (algebraMap ℚ L) x := by
  apply _root_.Risch.C7a.monic_reads <;> assumption

example : type_of% @monic_reads = type_of% @_root_.Risch.C7a.monic_reads := rfl
#same_binders monic_reads _root_.Risch.C7a.monic_reads


/-! ### §29.8 (sha256 140a28a4…) -/

-- curveOf_spec
theorem curveOf_spec (p : XYProblem) :
    curveOf p = ⟨p.n, (-curveT p) :: List.replicate (p.n - 1) 0⟩ ∧
      curveT p = p.a.1.num * p.a.1.den ^ (p.n - 1) := by
  apply _root_.Risch.C7a.curveOf_spec <;> assumption

example : type_of% @curveOf_spec = type_of% @_root_.Risch.C7a.curveOf_spec := rfl
#same_binders curveOf_spec _root_.Risch.C7a.curveOf_spec

-- curveOf_toPoly
theorem curveOf_toPoly (p : XYProblem) (hn : 1 ≤ p.n) :
    (curveOf p).toPoly = X ^ p.n - Polynomial.C (τ (curveT p)) := by
  apply _root_.Risch.C7a.curveOf_toPoly <;> assumption

example : type_of% @curveOf_toPoly = type_of% @_root_.Risch.C7a.curveOf_toPoly := rfl
#same_binders curveOf_toPoly _root_.Risch.C7a.curveOf_toPoly

-- pow_Qy_eq_T
theorem pow_Qy_eq_T {L : Type} [Field L] [CharZero L] (p : XYProblem) (hn : 1 ≤ p.n) (x y : L)
    (hQ : (τ p.a.1.den).eval₂ (algebraMap ℚ L) x ≠ 0)
    (hy : y ^ p.n = (τ p.a.1.num).eval₂ (algebraMap ℚ L) x / (τ p.a.1.den).eval₂ (algebraMap ℚ L) x) :
    ((τ p.a.1.den).eval₂ (algebraMap ℚ L) x * y) ^ p.n = (τ (curveT p)).eval₂ (algebraMap ℚ L) x := by
  apply _root_.Risch.C7a.pow_Qy_eq_T <;> assumption

example : type_of% @pow_Qy_eq_T = type_of% @_root_.Risch.C7a.pow_Qy_eq_T := rfl
#same_binders pow_Qy_eq_T _root_.Risch.C7a.pow_Qy_eq_T

-- checkSrc3_quot
theorem checkSrc3_quot {p : XYProblem} {inp : AlgInput} (hs : checkSrc3 p inp = true) :
    ∃ (Np Mp : List PQ) (q : (Polynomial ℚ)[X]),
      fracGC p.n (Frac.ofP (curveT p)) (Frac.ofP p.a.1.den) p.src.f = some (Np.map Frac.ofP, Mp.map Frac.ofP) ∧
      K.toPolyY inp.num * K.toPolyY Mp - Polynomial.C (τ inp.den) * K.toPolyY Np = q * (curveOf p).toPoly := by
  apply _root_.Risch.C7a.checkSrc3_quot <;> assumption

example : type_of% @checkSrc3_quot = type_of% @_root_.Risch.C7a.checkSrc3_quot := rfl
#same_binders checkSrc3_quot _root_.Risch.C7a.checkSrc3_quot

-- monicModel_spec
theorem monicModel_spec {F rNum : List PQ} {rDen : PQ} {inp : AlgInput} {a : PQ}
    (hm : monicModel F rNum rDen = some (inp, a)) :
    3 ≤ F.length ∧ a = F.getD (F.length - 1) 0 ∧ a ≠ 0 ∧ inp.C = ⟨F.length - 1, monicLow F a⟩ ∧
      inp.den ≠ 0 ∧ rDen ≠ 0 ∧
      inp.C.toPoly.comp (Polynomial.C (τ a) * X) = Polynomial.C (τ a ^ (F.length - 2)) * K.toPolyY F ∧
      (K.toPolyY (scaledNum rNum a)).comp (Polynomial.C (τ a) * X) =
        Polynomial.C (τ a ^ (rNum.length - 1)) * K.toPolyY rNum ∧
      ∃ q : (Polynomial ℚ)[X],
        Polynomial.C (τ (rDen * a ^ (rNum.length - 1))) * K.toPolyY inp.num -
          Polynomial.C (τ inp.den) * K.toPolyY (scaledNum rNum a) = q * inp.C.toPoly := by
  apply _root_.Risch.C7a.monicModel_spec <;> assumption

example : type_of% @monicModel_spec = type_of% @_root_.Risch.C7a.monicModel_spec := rfl
#same_binders monicModel_spec _root_.Risch.C7a.monicModel_spec

-- toXY_g0_root
theorem toXY_g0_root {L : Type} [Field L] [Differential L] [CharZero L] (e : Expr) (p : XYProblem)
    (hp : toXY e = some p) (hk : p.kind = .g0) (S : ExpLog L) (X : L) (hdef : e.Defined S X) :
    ∃ A : Expr, radicand e = some (some (A, p.n)) ∧ A ∈ e.subterms ∧
    ∃ (y : L) (θ : ℕ → L), y = S.E ((((p.n : ℚ)⁻¹ : ℚ) : L) * S.Lg (A.eval S X)) ∧
      ((∀ ev : Lvl 0 →+* L, ev (Lvl.x 0) = p.kind.uVal X θ → y ^ p.n = ev p.a) ∧ y ≠ 0 ∧
      (∀ (i : ℕ) (st : SrcStep), p.src.steps[i]? = some st →
        match st.kind with
        | .log => st.arg.eval X y θ ≠ 0 ∧ (θ i)′ = Differential.logDeriv (st.arg.eval X y θ)
        | .exp => θ i ≠ 0 ∧ (θ i)′ = (st.arg.eval X y θ)′ * θ i) ∧
      (∀ i, p.src.steps.length ≤ i → θ i = 0) ∧
      p.src.f.eval X y θ = e.eval S X ∧
      (∀ s ∈ e.subterms, s.eval S X ∈
        Subfield.closure (insert X (insert y (θ '' Set.Iio p.src.steps.length)))) ∧
      (insert y (θ '' Set.Iio p.src.steps.length) ⊆
        Subfield.closure (insert X {z | ∃ s ∈ e.subterms, z = s.eval S X}))) ∧
      XYDef X y θ p.src.f := by
  apply _root_.Risch.C7a.toXY_g0_root <;> assumption

example : type_of% @toXY_g0_root = type_of% @_root_.Risch.C7a.toXY_g0_root := rfl
#same_binders toXY_g0_root _root_.Risch.C7a.toXY_g0_root

-- lpow: pinned by its equations below

-- fracXY: pinned by its equations below

-- prodR: untrusted body (signed as such); its signature only
example : type_of% @_root_.Risch.C7a.prodR = type_of% @_root_.Risch.C7a.prodR := rfl

-- checkR: body pin in the definitions section below

-- rOfXY: body pin in the definitions section below

-- rOfXY_value
theorem rOfXY_value {F : List PQ} {r : XYExpr} {rNum : List PQ} {rDen : PQ} (h : rOfXY F r = some (rNum, rDen))
    {L : Type} [Field L] [CharZero L] (x y : L) (θ : ℕ → L)
    (hF : ((List.range F.length).map fun i => (τ (F.getD i 0)).eval₂ (algebraMap ℚ L) x * y ^ i).sum = 0)
    (hd : XYDef x y θ r) (hr : (τ rDen).eval₂ (algebraMap ℚ L) x ≠ 0) :
    r.eval x y θ = ((List.range rNum.length).map fun i =>
      (τ (rNum.getD i 0)).eval₂ (algebraMap ℚ L) x * y ^ i).sum / (τ rDen).eval₂ (algebraMap ℚ L) x := by
  apply _root_.Risch.C7a.rOfXY_value <;> assumption

example : type_of% @rOfXY_value = type_of% @_root_.Risch.C7a.rOfXY_value := rfl
#same_binders rOfXY_value _root_.Risch.C7a.rOfXY_value

/-! ### Definitions: body pins (`rfl` against verbatim copies; recursive ones by their equations) -/

-- checkSrc3 (C7a-D2)
example (p : XYProblem) (inp : AlgInput) : _root_.Risch.C7a.checkSrc3 p inp =
  (decide (inp.C.n = (curveOf p).n) && decide (inp.C.low = (curveOf p).low) &&
    checkSrcGC p ⟨inp.num, inp.den, 0, 0, 0, 0, 0, 0⟩) := rfl

-- runC7a (C7a-D3; since route R's switch (ADR 0065 §28.48 step 3) its last step is `integrateMCcQ`; from §29.15, the
-- lead's switch of 2026-12-20, `integrateMCc` (removed in ADR 0065 §28.59); before, `integrateMC0`)
example (inp : AlgInput) : _root_.Risch.C7a.runC7a inp =
  (match Risch.AlgC.M3.integrateM3 inp with
  | .refused _ =>
    match Risch.AlgC.M4.P8.integrateM4 inp with
    | .refused _ => Risch.AlgCK.integrateMCcQ inp
    | r => r
  | r => r) := rfl

-- Reads (C7a-D4), by its three equations
example {L : Type} [Field L] [Differential L] (C : Type) [Field C] [Algebra C L] [CharZero L]
    (S : ExpLog L) (X : L) (e : Expr) {inp : AlgInput} [IsAlgClosed C] [CharZero C] (a : AlgAntider2) :
    _root_.Risch.C7a.Reads C S X e (.integral a : AlgResult2 inp) =
    ((∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : AlgReal inp C K, ((R.gVal : K) : L) = e.eval S X) ∧
    ∀ (Ck L' : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L'] [Differential L'] [Algebra Ck L']
      [CharZero L'] (R : AlgReal inp Ck L'), (AlgResult2.integral a : AlgResult2 inp).Holds R) := rfl
example {L : Type} [Field L] [Differential L] (C : Type) [Field C] [Algebra C L] [CharZero L]
    (S : ExpLog L) (X : L) (e : Expr) {inp : AlgInput} [IsAlgClosed C] [CharZero C] :
    _root_.Risch.C7a.Reads C S X e (.notElementary : AlgResult2 inp) =
    ¬ HasElementaryIntegralAnyConstants L (e.eval S X) := rfl
example {L : Type} [Field L] [Differential L] (C : Type) [Field C] [Algebra C L] [CharZero L]
    (S : ExpLog L) (X : L) (e : Expr) {inp : AlgInput} [IsAlgClosed C] [CharZero C] (w : AlgRefuse) :
    _root_.Risch.C7a.Reads C S X e (.refused w : AlgResult2 inp) = True := rfl

-- e13 (§13's integrand)
example : _root_.Risch.C7a.e13 =
  .mul (.mul (.zpow .x 6) (.exp (.mul (.rat (1 / 3)) (.log (.add (.rat 1) (.neg (.zpow .x 3)))))))
    (.inv (.mul (.add (.rat 1) (.neg (.zpow .x 3))) (.add (.rat 1) (.zpow .x 3)))) := rfl

-- lpow (AC4), by its equations
example (u : List PQ) : _root_.Risch.C7a.lpow u 0 = [1] := rfl
example (u : List PQ) (k : ℕ) : _root_.Risch.C7a.lpow u (k + 1) = lmul (_root_.Risch.C7a.lpow u k) u := rfl

-- fracXY (AC4-D1), by its equations
example : _root_.Risch.C7a.fracXY .x = some ([CPolynomial.X], [1]) := rfl
example : _root_.Risch.C7a.fracXY .y = some ([0, 1], [1]) := rfl
example (i : ℕ) : _root_.Risch.C7a.fracXY (.gen i) = none := rfl
example (q : ℚ) : _root_.Risch.C7a.fracXY (.rat q) = some ([CPolynomial.C q], [1]) := rfl
example (a b : XYExpr) : _root_.Risch.C7a.fracXY (.add a b) = (do
    let (na, ma) ← _root_.Risch.C7a.fracXY a
    let (nb, mb) ← _root_.Risch.C7a.fracXY b
    pure (ladd (lmul na mb) (lmul nb ma), lmul ma mb)) := rfl
example (a : XYExpr) : _root_.Risch.C7a.fracXY (.neg a) = (do
    let (na, ma) ← _root_.Risch.C7a.fracXY a
    pure (lscale (-1) na, ma)) := rfl
example (a b : XYExpr) : _root_.Risch.C7a.fracXY (.mul a b) = (do
    let (na, ma) ← _root_.Risch.C7a.fracXY a
    let (nb, mb) ← _root_.Risch.C7a.fracXY b
    pure (lmul na nb, lmul ma mb)) := rfl
example (a : XYExpr) : _root_.Risch.C7a.fracXY (.inv a) = (do
    let (na, ma) ← _root_.Risch.C7a.fracXY a
    pure (ma, na)) := rfl
example (a : XYExpr) (k : ℕ) : _root_.Risch.C7a.fracXY (.pow a k) = (do
    let (na, ma) ← _root_.Risch.C7a.fracXY a
    pure (_root_.Risch.C7a.lpow na k, _root_.Risch.C7a.lpow ma k)) := rfl

-- checkR (AC4-D3)
example (F A B rNum : List PQ) (rDen : PQ) (q : List PQ) : _root_.Risch.C7a.checkR F A B rNum rDen q =
  (let lhs := ladd (lmul B rNum) (lscale (-rDen) A)
  let rhs := lmul q F
  rDen != 0 && leqN (max lhs.length rhs.length) lhs rhs) := by
  -- one unfolding, then a reducible comparison: a plain `rfl` on a perturbed body tries to decide `rDen != 0` on a
  -- free polynomial and runs out of heartbeats instead of failing at the comparison
  delta _root_.Risch.C7a.checkR; with_reducible rfl

-- rOfXY (AC4-D4)
example (F : List PQ) (r : XYExpr) : _root_.Risch.C7a.rOfXY F r = (do
  let (A, B) ← _root_.Risch.C7a.fracXY r
  let (rNum, rDen, q) ← _root_.Risch.C7a.prodR F A B
  if _root_.Risch.C7a.checkR F A B rNum rDen q then some (rNum, rDen) else none) := rfl

end Risch.C7a.Pin
