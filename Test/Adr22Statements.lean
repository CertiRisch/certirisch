import Risch.Route.Run4
import Risch.Trig.Run3

/-!
# ADR 0022's signed-off statements, machine-checked against the repository

The statements of ADR 0022 (signed off 2026-11-12 as draft v5, Appendix A) proved: all of them, S1 (`routeTrig_eq`), S2 (`toTrig_sound`), S3 (`routeTrig_sound`), S4
(`routeTrig_notElementary`), S5 (`routeTrig_integral`), S5′ (`routeTrig_hasElementaryIntegral`) and S6
(`routeTrig_no_flip`), stages S1–S3. Each copy is the signed-off text, proved by the
repository lemma of the same name, plus `type_of% copy = type_of% repo := rfl` and
`#same_binders copy repo` (as ADRs 0020 and 0023). If a repository statement drifts from its
signed-off text, this file stops compiling. The file grows with each stage. Negative control:
`scripts/test_adr22_statements.py`. Docstrings are not compared.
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

namespace Risch.Trig.Adr22Statements

open Risch Risch.Build Risch.M2I Risch.G0 Risch.G0K Risch.Route

/-- **S1 (provenance).** `routeTrig`'s answer is `routeExpr2`'s on the computed `e_t`. -/
theorem routeTrig_eq (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) : (routeTrig pr pr2 e).verdict = (routeExpr2 pr pr2 p.et).verdict :=
  _root_.Risch.Trig.routeTrig_eq pr pr2 e p hp

example : type_of% @routeTrig_eq = type_of% @_root_.Risch.Trig.routeTrig_eq := rfl
#same_binders routeTrig_eq _root_.Risch.Trig.routeTrig_eq

section S2
variable {L : Type u} [Field L] [Differential L]
open scoped Differential

/-- **S2 (the transfer: the front end's meaning).** In any `ExpLog` structure where `e` is defined
(`X′ = 1`, `σ` landing in the constants; no hypothesis on the constants, review N-1): with
`u = uOf σ S X q` (defined) and `t = tOf σ u`, we have `u ∉ {0, −1}`, `t′ = (q/2)(1 + t²) ≠ 0`,
`e_t` is defined at `t`, and `e = t′·e_t(t)`. -/
theorem toTrig_sound (σ : QI →+* L)
    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog L) (X : L) (hX : X′ = 1) (e : ExprK QI)
    (hdef : e.Defined σ S X) (p : TrigProblem) (hp : toTrig e = some p) :
    σ (ι * (p.q : QI)) * X ∈ S.A ∧
    let u := uOf σ S X p.q
    let t := tOf σ u
    u ≠ 0 ∧ u + 1 ≠ 0 ∧ t′ = ((p.q / 2 : ℚ) : L) * (1 + t ^ 2) ∧ t′ ≠ 0 ∧
    p.et.Defined S t ∧ e.eval σ S X = t′ * p.et.eval S t :=
  _root_.Risch.Trig.toTrig_sound σ hσ S X hX e hdef p hp

end S2

example : type_of% @toTrig_sound.{u} = type_of% @_root_.Risch.Trig.toTrig_sound.{u} := rfl
#same_binders toTrig_sound _root_.Risch.Trig.toTrig_sound

section S3toS6
variable {L : Type u} [Field L] [Differential L]
variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]
open scoped Differential

set_option linter.unusedVariables false

/-- **S4 (`notElementary` transfers).** If `routeExpr2` answers `notElementary` on `e_t`, `e` has
no elementary integral over `L`. *Plan (review L-3):* the `x`-free part
`F = C(t, values of e_t's subterms)` (it contains `Lg A`) is `D`-stable; with a restricted
`ExpLog` (a local `letI`) and the scaled derivation it is a model of `e_t`; `L` is elementary over
`F` through `iq·X` (a logarithm: `(iqX)′ = u′/u`) and radicals; G2 and `ElementaryTower`
transitivity (new library work) give the `L`-level claim. The `false` half of S3. -/
theorem routeTrig_notElementary (pr : Producers) (pr2 : Producers2) (e : ExprK QI)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (σ : QI →+* L)
    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X}) = ⊤)
    (hdef : e.Defined σ S X) (h : (routeTrig pr pr2 e).verdict = some false) :
    ¬ HasElementaryIntegralAnyConstants L (e.eval σ S X) := by
  exact _root_.Risch.Trig.routeTrig_notElementary pr pr2 e hconst hC σ hσ S X hX hgen hdef h

/-- **S5 (`integral` transfers).** If `routeExpr2` answers `integral` on `e_t`, its own meaning
(`trueReads`: the entry point's certificate-reading meaning per realization in a `D`-stable
subfield, or ADR 0008's for `direct`) holds in the scaled structure `Scaled L w` at `t`. *Plan: the ∃ part from the `x`-free
model (S4's construction), the ∀ part by the entry points' per-realization soundness, as ADR
0017's N5 (risk R1).* The `true` half of S3. -/
theorem routeTrig_integral (pr : Producers) (pr2 : Producers2) (e : ExprK QI)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (σ : QI →+* L)
    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X}) = ⊤)
    (hdef : e.Defined σ S X) (p : TrigProblem) (hp : toTrig e = some p)
    (h : (routeExpr2 pr pr2 p.et).verdict = some true) :
    trueReads C (S.scale (wOf σ S X p.q)) (Scaled.of (tOf σ (uOf σ S X p.q)))
      (routeExpr2 pr pr2 p.et) := by
  exact _root_.Risch.Trig.routeTrig_integral pr pr2 e hconst hC σ hσ S X hX hgen hdef p hp h

/-- **S5′.** The corollary: an elementary integral over `L`, any constants. *Plan (as ADR 0017's
N5′; re-check N-1):* the entry point's F3 identity in the realization's subfield `K` is a
Liouville identity; it holds in `Scaled L w` (`K` a differential subfield); H8
(`hasElementaryIntegral_of_liouville`) there; then G2 back to `L`. -/
theorem routeTrig_hasElementaryIntegral (pr : Producers) (pr2 : Producers2)
    (e : ExprK QI) (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (σ : QI →+* L)
    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X}) = ⊤)
    (hdef : e.Defined σ S X) (h : (routeTrig pr pr2 e).verdict = some true) :
    HasElementaryIntegralAnyConstants L (e.eval σ S X) := by
  exact _root_.Risch.Trig.routeTrig_hasElementaryIntegral pr pr2 e hconst hC σ hσ S X hX hgen hdef h

/-- **S3 (soundness).** Every answer of the trig route holds, under ADR 0008's hypotheses for
`e` over `ℚ(i)` (`L` generated by `x` and the values of `e`'s subterms). -/
theorem routeTrig_sound (pr : Producers) (pr2 : Producers2) (e : ExprK QI)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (σ : QI →+* L)
    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X}) = ⊤)
    (hdef : e.Defined σ S X) : (routeTrig pr pr2 e).Holds C σ S X := by
  exact _root_.Risch.Trig.routeTrig_sound pr pr2 e hconst hC σ hσ S X hX hgen hdef

/-- **S6 (no flip).** Two runs with possibly different producers never answer `true` and `false`
on the same `e`, when a structure satisfying S3's hypotheses exists. -/
theorem routeTrig_no_flip (pr pr' : Producers) (pr2 pr2' : Producers2) (e : ExprK QI)
    (hmod : ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L)
      (σ : QI →+* L) (S : ExpLog L) (X : L),
      (∀ c : C, (algebraMap C L c)′ = 0) ∧ (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) ∧
      (∀ c : QI, (σ c)′ = 0) ∧ X′ = 1 ∧
      IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X}) = ⊤ ∧
      e.Defined σ S X) :
    ¬ ((routeTrig pr pr2 e).verdict = some true ∧ (routeTrig pr' pr2' e).verdict = some false) := by
  exact _root_.Risch.Trig.routeTrig_no_flip pr pr' pr2 pr2' e hmod

end S3toS6

example : type_of% @routeTrig_notElementary.{u} = type_of% @_root_.Risch.Trig.routeTrig_notElementary.{u} := rfl
#same_binders routeTrig_notElementary _root_.Risch.Trig.routeTrig_notElementary
example : type_of% @routeTrig_integral.{u} = type_of% @_root_.Risch.Trig.routeTrig_integral.{u} := rfl
#same_binders routeTrig_integral _root_.Risch.Trig.routeTrig_integral
example : type_of% @routeTrig_hasElementaryIntegral.{u} = type_of% @_root_.Risch.Trig.routeTrig_hasElementaryIntegral.{u} := rfl
#same_binders routeTrig_hasElementaryIntegral _root_.Risch.Trig.routeTrig_hasElementaryIntegral
example : type_of% @routeTrig_sound.{u} = type_of% @_root_.Risch.Trig.routeTrig_sound.{u} := rfl
#same_binders routeTrig_sound _root_.Risch.Trig.routeTrig_sound
example : type_of% @routeTrig_no_flip.{u} = type_of% @_root_.Risch.Trig.routeTrig_no_flip.{u} := rfl
#same_binders routeTrig_no_flip _root_.Risch.Trig.routeTrig_no_flip

/-! ## Amendment T2-gcd (signed off 2026-12-19; frozen text sha256 `a8a4bfc9…f9e25b`)

The new `chooseQ` body (with `ratGcd` and `leastAbs`) pinned by `rfl` against copies of the frozen text, and S-T2a
(`chooseQ_spec`, replacing the signed text's `q ∈ rs`), S-T2b (`sigma_mul_mem_of_closure`) and its NLM twin
(`ratCast_mul_mem_of_closure`) as above. S-T2c (`chooseQ_eq_old`) is stated about `chooseQOld`, which lives in
`Test/Adr22T2gcd.lean` only; it is proved there, in the frozen text. -/

section T2gcd
open Risch Risch.Build Risch.Trig
open scoped Differential

def ratGcdBody (a b : ℚ) : ℚ :=
  ((Int.gcd (a.num * b.den) (b.num * a.den) : ℕ) : ℚ) / ((a.den * b.den : ℕ) : ℚ)

def leastAbsBody (rs : List ℚ) : Option ℚ :=
  rs.foldl (fun acc q => match acc with
    | none => some q
    | some p => if |q| < |p| then some q else some p) none

def chooseQBody (rs : List ℚ) : Option ℚ :=
  let g := rs.foldl _root_.Risch.Trig.ratGcd 0
  if g = 0 then none else
    match _root_.Risch.Trig.leastAbs rs with
    | none => none
    | some m => some (if m < 0 then -g else g)

example : @ratGcdBody = @_root_.Risch.Trig.ratGcd := rfl
example : @leastAbsBody = @_root_.Risch.Trig.leastAbs := rfl
example : @chooseQBody = @_root_.Risch.Trig.chooseQ := rfl

theorem chooseQ_spec {rs : List ℚ} {q : ℚ} (h : _root_.Risch.Trig.chooseQ rs = some q) :
    q ≠ 0 ∧ q ∈ AddSubgroup.closure {r : ℚ | r ∈ rs} ∧ ∀ r ∈ rs, (r / q).den = 1 :=
  _root_.Risch.Trig.chooseQ_spec h

theorem sigma_mul_mem_of_closure {L : Type*} [Field L] [Differential L] (σ : QI →+* L) (S : ExpLog L) (X : L)
    {rs : List ℚ} (h : ∀ r ∈ rs, σ (ι * (r : QI)) * X ∈ S.A)
    {q : ℚ} (hq : q ∈ AddSubgroup.closure {r : ℚ | r ∈ rs}) :
    σ (ι * (q : QI)) * X ∈ S.A :=
  _root_.Risch.Trig.sigma_mul_mem_of_closure σ S X h hq

theorem ratCast_mul_mem_of_closure {L : Type*} [Field L] [CharZero L] [Differential L] (S : ExpLog L) (X : L)
    {rs : List ℚ} (h : ∀ r ∈ rs, (r : L) * X ∈ S.A)
    {q : ℚ} (hq : q ∈ AddSubgroup.closure {r : ℚ | r ∈ rs}) :
    (q : L) * X ∈ S.A :=
  _root_.Risch.Trig.ratCast_mul_mem_of_closure S X h hq

end T2gcd

example : type_of% @chooseQ_spec = type_of% @_root_.Risch.Trig.chooseQ_spec := rfl
#same_binders chooseQ_spec _root_.Risch.Trig.chooseQ_spec
example : type_of% @sigma_mul_mem_of_closure.{u} = type_of% @_root_.Risch.Trig.sigma_mul_mem_of_closure.{u} := rfl
#same_binders sigma_mul_mem_of_closure _root_.Risch.Trig.sigma_mul_mem_of_closure
example : type_of% @ratCast_mul_mem_of_closure.{u} = type_of% @_root_.Risch.Trig.ratCast_mul_mem_of_closure.{u} := rfl
#same_binders ratCast_mul_mem_of_closure _root_.Risch.Trig.ratCast_mul_mem_of_closure

end Risch.Trig.Adr22Statements
