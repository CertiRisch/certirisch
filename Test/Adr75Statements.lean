import Risch.Trig.T0

/-!
# ADR 0075's statements (T0: completeness of the trig route on rational functions of the six trig functions)

Each statement is copied in `∀`-form and proved by the repository theorem of the same name, with
`type_of% copy = type_of% repo := rfl` and `#same_binders copy repo`; definitions are pinned by their equations
(`rfl`, case by case for the recursive ones). Negative controls: `scripts/test_adr75_statements.py`. Docstrings are
not compared.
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

/-! ## ADR 0075 T0 -/

namespace Adr75Check

set_option linter.unusedVariables false

open Risch Risch.Build Risch.M2I Risch.Trig Risch.Route Risch.Trig.T0
open scoped Differential

-- D-T0: the encoding
example (r : ℚ) : T0Expr.argK r = .mul (.cst ι) (.mul (.cst (r : QI)) .x) := rfl
example (r : ℚ) : T0Expr.sinK r =
    .mul (.add (.exp (T0Expr.argK r)) (.neg (.exp (.neg (T0Expr.argK r))))) (.inv (.mul (.cst (2 : QI)) (.cst ι))) := rfl
example (r : ℚ) : T0Expr.cosK r =
    .mul (.add (.exp (T0Expr.argK r)) (.exp (.neg (T0Expr.argK r)))) (.cst ((1 / 2 : ℚ) : QI)) := rfl
example (q : ℚ) : (T0Expr.rat q).toK = .cst (q : QI) := rfl
example (r : ℚ) : (T0Expr.sin r).toK = T0Expr.sinK r := rfl
example (r : ℚ) : (T0Expr.cos r).toK = T0Expr.cosK r := rfl
example (r : ℚ) : (T0Expr.tan r).toK = .mul (T0Expr.sinK r) (.inv (T0Expr.cosK r)) := rfl
example (r : ℚ) : (T0Expr.cot r).toK = .mul (T0Expr.cosK r) (.inv (T0Expr.sinK r)) := rfl
example (r : ℚ) : (T0Expr.sec r).toK = .inv (T0Expr.cosK r) := rfl
example (r : ℚ) : (T0Expr.csc r).toK = .inv (T0Expr.sinK r) := rfl
example (a b : T0Expr) : (T0Expr.add a b).toK = .add a.toK b.toK := rfl
example (a b : T0Expr) : (T0Expr.mul a b).toK = .mul a.toK b.toK := rfl
example (a : T0Expr) : (T0Expr.neg a).toK = .neg a.toK := rfl
example (a : T0Expr) : (T0Expr.inv a).toK = .inv a.toK := rfl
example (a : T0Expr) (k : ℤ) : (T0Expr.zpow a k).toK = .zpow a.toK k := rfl

-- the multiples and the inverses' arguments
example (q : ℚ) : (T0Expr.rat q).rs = [] := rfl
example (r : ℚ) : (T0Expr.tan r).rs = [r] := rfl
example (r : ℚ) : (T0Expr.csc r).rs = [r] := rfl
example (a b : T0Expr) : (T0Expr.add a b).rs = a.rs ++ b.rs := rfl
example (a : T0Expr) (k : ℤ) : (T0Expr.zpow a k).rs = a.rs := rfl
example (r : ℚ) : (T0Expr.sin r).invArgs = [] := rfl
example (r : ℚ) : (T0Expr.tan r).invArgs = [.cos r] := rfl
example (r : ℚ) : (T0Expr.sec r).invArgs = [.cos r] := rfl
example (r : ℚ) : (T0Expr.cot r).invArgs = [.sin r] := rfl
example (r : ℚ) : (T0Expr.csc r).invArgs = [.sin r] := rfl
example (a b : T0Expr) : (T0Expr.mul a b).invArgs = a.invArgs ++ b.invArgs := rfl
example (a : T0Expr) : (T0Expr.inv a).invArgs = a :: a.invArgs := rfl
example (a : T0Expr) (k : ℤ) : (T0Expr.zpow a k).invArgs = (if k < 0 then [a] else []) ++ a.invArgs := rfl

-- D-IS: the scope
example (te : T0Expr) : InvsNonzero te = (match chooseQ (trigRs te.toK) with
    | none => True
    | some q => ∀ a ∈ te.invArgs, nf q (.cst 1) a.toK ≠ some []) := rfl
example (te : T0Expr) : InScopeT0 te = (te.rs ≠ [] ∧ (∀ r ∈ te.rs, r ≠ 0) ∧ InvsNonzero te) := rfl

-- D-SN: the sentence (as changed at sign-off)
example : sentenceT0 =
  "Every rational function with rational coefficients of sin(r·x), cos(r·x), tan(r·x), cot(r·x), sec(r·x) and " ++
  "csc(r·x), for nonzero rational r, that uses at least one of them and never divides by an expression that is " ++
  "identically zero, has an elementary antiderivative, and CertiRisch's trig route always finds one (proved in " ++
  "Lean: routeTrig3_complete_T0); some inputs can take longer than the time limit." := rfl

-- invArg_zero_exact
theorem invArg_zero_exact :
    ∀ (te : T0Expr) (hr : ∀ r ∈ te.rs, r ≠ 0) {q : ℚ}
    (hq : chooseQ (trigRs te.toK) = some q) (a : T0Expr) (ha : a ∈ te.invArgs) {L : Type} [Field L] [Differential L] (σ : QI →+* L) (S : ExpLog L) (X : L)
    (hσ : ∀ c : QI, (σ c)′ = 0) (hX : X′ = 1) (hA : σ (ι * (q : QI)) * X ∈ S.A)
    (φ : LvlK QI 0 →+* L) (hφx : φ (LvlK.x 0) = uOf σ S X q) (hφc : ∀ c, φ (LvlK.const c) = σ c)
    (hdef : a.toK.Defined σ S X),
    (nf q (.cst 1) a.toK = some [] → a.toK.eval σ S X = 0) ∧
    (Function.Injective φ → nf q (.cst 1) a.toK ≠ some [] → a.toK.eval σ S X ≠ 0) :=
  @_root_.Risch.Trig.T0.invArg_zero_exact
example : type_of% @invArg_zero_exact = type_of% @_root_.Risch.Trig.T0.invArg_zero_exact := rfl
#same_binders invArg_zero_exact _root_.Risch.Trig.T0.invArg_zero_exact

-- routeTrig3_complete_T0
theorem routeTrig3_complete_T0 :
    ∀ (te : T0Expr) (h : InScopeT0 te) (pr : Producers) (pr2 : Producers2),
    (routeTrig3 pr pr2 te.toK).verdict = some true :=
  @_root_.Risch.Trig.T0.routeTrig3_complete_T0
example : type_of% @routeTrig3_complete_T0 = type_of% @_root_.Risch.Trig.T0.routeTrig3_complete_T0 := rfl
#same_binders routeTrig3_complete_T0 _root_.Risch.Trig.T0.routeTrig3_complete_T0

-- toTrig_T0
theorem toTrig_T0 :
    ∀ (te : T0Expr) (h : InScopeT0 te),
    ∃ p, toTrig te.toK = some p ∧ p.terms.all (fun t => t.1 = 0) = true :=
  @_root_.Risch.Trig.T0.toTrig_T0
example : type_of% @toTrig_T0 = type_of% @_root_.Risch.Trig.T0.toTrig_T0 := rfl
#same_binders toTrig_T0 _root_.Risch.Trig.T0.toTrig_T0

end Adr75Check
