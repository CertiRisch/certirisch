import Risch.Build.Parse
import Risch.G0F.Exists
import Risch.G0F.Print
import Risch.G0F.Route

/-!
# ADR 0031 amendment R's signed-off statements, machine-checked against the repository

Amendment R of ADR 0031 (routing G0-F into the user-facing run; signed off by the lead 2026-11-16
as draft v3, Appendix A): the statements RF6-RF14 and RF8a, each restated verbatim (docstring and
statement, as signed off) and proved by the repository lemma of the same name in
`Risch/G0F/Route.lean`, plus `type_of% copy = type_of% repo := rfl` and `#same_binders copy repo`
(as ADRs 0024, 0028 and amendment R of ADR 0028). If a repository statement drifts from its
signed-off text, this file stops compiling. Docstrings are not compared.

The definitions RF1-RF5 and RF2b are pinned at the end (re-review N-2) by `rfl` examples on their
bodies: every `trF` case, `zp`, `nodeOf`, `toG0F`, the constructors of `Routed5`, `rootOverLog4`,
`routeExpr5`, both cases of `Routed5.Holds` (RF4's quantifier included) and of `Routed5.verdict`.

Negative control: `scripts/test_adr31R_statements.py`. Generated from Appendix A by
`~/scratch/adr31r/stmt/gen.py`; edit by hand only with a signed-off amendment.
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

namespace Risch.G0F.Route.Adr31RStatements

open Risch Risch.Build Risch.NLM Risch.G0F Risch.G0F.Route Risch.Route
open scoped Differential

/-- **RF8a (v2, review H-1: the allowlist).** Unless `routeExpr4`'s answer is a `rootOverLog`
report, the extended run is `routeExpr4`'s answer: an `undefined` report, `unknown` with its cited
questions, `invalidTower` and every verdict are kept. -/
theorem routeExpr5_base_of_not_rootOverLog (pr : Producers) (pr2 : Producers2) (prF : ProducerF)
    (e : Expr) (h : rootOverLog4 (routeExpr4 pr pr2 e) = false) :
    routeExpr5 pr pr2 prF e = .base (routeExpr4 pr pr2 e) :=
  by apply _root_.Risch.G0F.Route.routeExpr5_base_of_not_rootOverLog <;> assumption

example : type_of% @routeExpr5_base_of_not_rootOverLog = type_of% @_root_.Risch.G0F.Route.routeExpr5_base_of_not_rootOverLog := rfl
#same_binders routeExpr5_base_of_not_rootOverLog _root_.Risch.G0F.Route.routeExpr5_base_of_not_rootOverLog

/-- **RF6 (conservativity).** Where `routeExpr4` has a verdict, the extended run is its answer. -/
theorem routeExpr5_base_of_verdict (pr : Producers) (pr2 : Producers2) (prF : ProducerF)
    (e : Expr) {b : Bool} (h : (routeExpr4 pr pr2 e).verdict = some b) :
    routeExpr5 pr pr2 prF e = .base (routeExpr4 pr pr2 e) :=
  by apply _root_.Risch.G0F.Route.routeExpr5_base_of_verdict <;> assumption

example : type_of% @routeExpr5_base_of_verdict = type_of% @_root_.Risch.G0F.Route.routeExpr5_base_of_verdict := rfl
#same_binders routeExpr5_base_of_verdict _root_.Risch.G0F.Route.routeExpr5_base_of_verdict

/-- **RF7 (no answer lost, no flip; same producers).** -/
theorem routeExpr5_verdict_of (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (e : Expr)
    (b : Bool) (h : (routeExpr4 pr pr2 e).verdict = some b) :
    (routeExpr5 pr pr2 prF e).verdict = some b :=
  by apply _root_.Risch.G0F.Route.routeExpr5_verdict_of <;> assumption

example : type_of% @routeExpr5_verdict_of = type_of% @_root_.Risch.G0F.Route.routeExpr5_verdict_of := rfl
#same_binders routeExpr5_verdict_of _root_.Risch.G0F.Route.routeExpr5_verdict_of

/-- **RF8 (the fall-backs).** No translation, or a refusal of `runG0F`: `routeExpr4`'s answer. -/
theorem routeExpr5_base_of_none (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (e : Expr)
    (ht : toG0F e = none) :
    routeExpr5 pr pr2 prF e = .base (routeExpr4 pr pr2 e) :=
  by apply _root_.Risch.G0F.Route.routeExpr5_base_of_none <;> assumption

example : type_of% @routeExpr5_base_of_none = type_of% @_root_.Risch.G0F.Route.routeExpr5_base_of_none := rfl
#same_binders routeExpr5_base_of_none _root_.Risch.G0F.Route.routeExpr5_base_of_none

theorem routeExpr5_base_of_refused (pr : Producers) (pr2 : Producers2) (prF : ProducerF)
    (e : Expr) {inp : G0FInput} (ht : toG0F e = some inp) {why : RefuseReason}
    (hr : runG0F prF inp = .refused why) :
    routeExpr5 pr pr2 prF e = .base (routeExpr4 pr pr2 e) :=
  by apply _root_.Risch.G0F.Route.routeExpr5_base_of_refused <;> assumption

example : type_of% @routeExpr5_base_of_refused = type_of% @_root_.Risch.G0F.Route.routeExpr5_base_of_refused := rfl
#same_binders routeExpr5_base_of_refused _root_.Risch.G0F.Route.routeExpr5_base_of_refused

/-- **RF9 (provenance, rule 9c).** A `g0f` answer comes after `routeExpr4` answered a
`rootOverLog` report (RF2b; so no verdict), its input is `toG0F e` (computed from `e` alone), its result is `runG0F prF` on it, and it is an
`integral` whose certificate is the producer's, checked. -/
theorem routeExpr5_g0f (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (e : Expr)
    (inp : G0FInput) (r : G0FResult inp) (h : routeExpr5 pr pr2 prF e = .g0f inp r) :
    rootOverLog4 (routeExpr4 pr pr2 e) = true ∧ (routeExpr4 pr pr2 e).verdict = none ∧
      toG0F e = some inp ∧ r = runG0F prF inp ∧
      ∃ c hc ics, r = .integral c hc ics ∧ prF inp = some c :=
  by apply _root_.Risch.G0F.Route.routeExpr5_g0f <;> assumption

example : type_of% @routeExpr5_g0f = type_of% @_root_.Risch.G0F.Route.routeExpr5_g0f := rfl
#same_binders routeExpr5_g0f _root_.Risch.G0F.Route.routeExpr5_g0f

section Bridge

variable {L : Type u} [Field L] [Differential L] (S : ExpLog L) (X : L)
variable [CharZero L]

/-- **RF10 (the bridge).** Under E2E's hypotheses, an input in G0-F's class read in `S` at `X`
gives a realization of `toG0F e` reading `x` as `X` and the integrand as `e`'s value: node `i`
with key `(a, q)` is `E((1/q)·Lg a)`, a `q`-th root of `a` (Bézout). -/
theorem exists_reads {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (hX : X′ = 1) {e : Expr}
    {inp : G0FInput} (ht : toG0F e = some inp) (hdef : e.Defined S X) :
    ∃ R : G0FRealization inp C L, R.ev (Lvl.x 0) = X ∧ R.srcVal = e.eval S X :=
  by apply _root_.Risch.G0F.Route.exists_reads <;> assumption

example : type_of% @exists_reads.{u} = type_of% @_root_.Risch.G0F.Route.exists_reads.{u} := rfl
#same_binders exists_reads _root_.Risch.G0F.Route.exists_reads

end Bridge

section Sound

variable {L : Type u} [Field L] [Differential L]
variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]

/-- **RF11 (soundness).** Under E2E's hypotheses every answer holds (RF4): amendment R's RR9 on
`base`; ADR 0031's S5 and S6 on `g0f`, through the bridge (RF10). -/
theorem routeExpr5_sound (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) : (routeExpr5 pr pr2 prF e).Holds C S X :=
  by apply _root_.Risch.G0F.Route.routeExpr5_sound <;> assumption


/-- **RF12 (W8b's form).** A `true` verdict is an elementary integral (any constants). -/
theorem routeExpr5_integral (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (h : (routeExpr5 pr pr2 prF e).verdict = some true) :
    HasElementaryIntegralAnyConstants L (e.eval S X) :=
  by apply _root_.Risch.G0F.Route.routeExpr5_integral (C := C) <;> assumption


/-- **RF13 (W8c's form).** A `false` verdict that holds means no elementary integral (a `g0f`
answer is never `false`: ADR 0031's S7). -/
theorem verdict5_false_holds {e : Expr} {S : ExpLog L} {X : L} (r : Routed5 e)
    (h : r.verdict = some false) (hH : r.Holds C S X) :
    ¬ HasElementaryIntegralAnyConstants L (e.eval S X) :=
  by apply _root_.Risch.G0F.Route.verdict5_false_holds (C := C) <;> assumption


end Sound

-- the Sound section's checks, outside it (its instance variables would enter an `example`)
example : type_of% @routeExpr5_sound.{u} = type_of% @_root_.Risch.G0F.Route.routeExpr5_sound.{u} := rfl
#same_binders routeExpr5_sound _root_.Risch.G0F.Route.routeExpr5_sound

example : type_of% @routeExpr5_integral.{u} = type_of% @_root_.Risch.G0F.Route.routeExpr5_integral.{u} := rfl
#same_binders routeExpr5_integral _root_.Risch.G0F.Route.routeExpr5_integral

example : type_of% @verdict5_false_holds.{u} = type_of% @_root_.Risch.G0F.Route.verdict5_false_holds.{u} := rfl
#same_binders verdict5_false_holds _root_.Risch.G0F.Route.verdict5_false_holds


/-- **RF14 (W8d's form, no flip).** No `true`/`false` pair from two runs (any producers, G0-F's
included) on one `e` with a model of E2E's hypotheses.

**Its `hmod` is not discharged on G0-F's corpus (v2, review M-2).** ADR 0030's `modelCheck` with
its canonical certificate accepts single quadratic radicals only, and accepts none of the 71
genus-0 entries (checked: `modelCheck e (canonCert e) = false` on all 71; `true` on the controls
`x·√(x+1)` and `eHi`). Inputs in `toG0F`'s class can be defined in no structure (`P` is
torsion-free: `x^{1/3}·(−x)^{1/3}`), and then RF11–RF14 say nothing about them. **Named follow-up
NV-G0F:** a model certificate for G0-F's class (ADR 0030's checker, multi-radical visits), which
would discharge `hmod` on the answered entries. -/
theorem routed5_no_flip {e : Expr}
    (hmod : ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra (AlgebraicClosure ℚ) L)
      (S : ExpLog L) (X : L), X′ = 1 ∧
      (∀ c : AlgebraicClosure ℚ, (algebraMap (AlgebraicClosure ℚ) L c)′ = 0) ∧
      (∀ y : L, y′ = 0 → y ∈ (algebraMap (AlgebraicClosure ℚ) L).range) ∧
      IntermediateField.adjoin (AlgebraicClosure ℚ)
        (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ ∧ e.Defined S X)
    (pr pr' : Producers) (pr2 pr2' : Producers2) (prF prF' : ProducerF) :
    ¬ ((routeExpr5 pr pr2 prF e).verdict = some true ∧
      (routeExpr5 pr' pr2' prF' e).verdict = some false) :=
  by apply _root_.Risch.G0F.Route.routed5_no_flip <;> assumption

example : type_of% @routed5_no_flip = type_of% @_root_.Risch.G0F.Route.routed5_no_flip := rfl
#same_binders routed5_no_flip _root_.Risch.G0F.Route.routed5_no_flip

end Risch.G0F.Route.Adr31RStatements

/-! ## Re-review N-2: RF1-RF5 and RF2b pinned by `rfl` -/

namespace Risch.G0F.Route.Adr31RPins

open Risch Risch.Build Risch.NLM Risch.G0F Risch.G0F.Route Risch.Route

-- RF1: `zp`, `nodeOf`, every case of `trF`, `toG0F`
example (r : RExpr) (k : ℤ) : zp r k = (if k = 1 then r else if k = -1 then .inv r
    else if 0 ≤ k then .pow r k.toNat else .inv (.pow r k.natAbs)) := rfl
example (a : Expr) (b : RExpr) (q : ℕ) (s : TrS) : nodeOf a b q s =
    (match s.1.findIdx? (· == (a, q)) with
     | some i => some (i, s)
     | none => some (s.1.length, (s.1 ++ [(a, q)], s.2 ++ [⟨b, q⟩]))) := rfl
example : trF .x = pure .x := rfl
example (q : ℚ) : trF (.rat q) = pure (.rat q) := rfl
example (a b : Expr) : trF (.add a b) = (do let u ← trF a; let v ← trF b; pure (.add u v)) := rfl
example (a b : Expr) : trF (.mul a b) = (do let u ← trF a; let v ← trF b; pure (.mul u v)) := rfl
example (a : Expr) : trF (.neg a) = (do let u ← trF a; pure (.neg u)) := rfl
example (a : Expr) : trF (.inv a) = (do let u ← trF a; pure (.inv u)) := rfl
example (a : Expr) (k : ℤ) : trF (.zpow a k) = (do let u ← trF a; pure (zp u k)) := rfl
example (c : ℚ) (a : Expr) : trF (.exp (.mul (.rat c) (.log a))) = (do
    let u ← trF a
    if c.den = 1 then pure (zp u c.num)
    else do
      let i ← nodeOf a u c.den
      pure (zp (.root i) c.num)) := rfl
example (a : Expr) : trF (.log a) = failure := rfl
example : trF (.exp .x) = failure := rfl
example (a : Expr) : trF (.exp (.mul .x a)) = failure := rfl
example (c : ℚ) : trF (.exp (.mul (.rat c) .x)) = failure := rfl
example (e : Expr) : toG0F e = (match (trF e).run ([], []) with
    | some (f, (_, ns)) => if ns.isEmpty then none else some ⟨ns, f⟩
    | none => none) := rfl

-- RF2: the constructors of `Routed5`
example : type_of% @Routed5.base = ∀ {e : Expr}, Routed4 e → Routed5 e := rfl
example : type_of% @Routed5.g0f = ∀ {e : Expr} (inp : G0FInput), G0FResult inp → Routed5 e := rfl

-- RF2b: the allowlist
example {e : Expr} (w : Risch.Build.ReportCert) (o : Risch.Build.ReportOut) (h : _) :
    rootOverLog4 (Routed4.base (Routed3.base (Routed2.base (Routed.direct (ExprResult.report (e := e) w o h))))) =
      decide (o.kind = .rootOverLog) := rfl
example {e : Expr} (r : G0XResult e) : rootOverLog4 (Routed4.g0x r) = false := rfl

-- RF3: the run
example (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (e : Expr) :
    routeExpr5 pr pr2 prF e = (
      let r4 := routeExpr4 pr pr2 e
      if rootOverLog4 r4 then
        match toG0F e with
        | none => .base r4
        | some inp =>
          match runG0F prF inp with
          | .refused _ => .base r4
          | r => .g0f inp r
      else .base r4) := rfl

section
variable {L : Type u} [Field L] [Differential L]
variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]

-- RF4: the meaning, both cases (the `g0f` quantifier included)
example {e : Expr} (S : ExpLog L) (X : L) (r : Routed4 e) :
    (Routed5.base r).Holds C S X = r.Holds C S X := rfl
example {e : Expr} (S : ExpLog L) (X : L) (inp : G0FInput) (r : G0FResult inp) :
    (Routed5.g0f (e := e) inp r).Holds C S X = (HasElementaryIntegral L (e.eval S X) ∧
      ∀ R : G0FRealization inp C L, R.ev (Lvl.x 0) = X → R.srcVal = e.eval S X → r.Holds R) := rfl
end

-- RF5: the verdict, every case
example {e : Expr} (r : Routed4 e) : (Routed5.base r).verdict = r.verdict := rfl
example {e : Expr} (inp : G0FInput) (c : G0FCert) (hc : checkG0F inp c = true) (ics) :
    (Routed5.g0f (e := e) inp (.integral c hc ics)).verdict = some true := rfl
example {e : Expr} (inp : G0FInput) (w : RefuseReason) :
    (Routed5.g0f (e := e) inp (.refused w)).verdict = none := rfl

end Risch.G0F.Route.Adr31RPins
