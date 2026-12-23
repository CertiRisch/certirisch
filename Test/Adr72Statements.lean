import Risch.Printed.Semantics

/-!
# ADR 0072's statements (F1: one real semantics for printed formulas)

Each statement is copied in `∀`-form and proved by the repository theorem of the same name, with
`type_of% copy = type_of% repo := rfl` and `#same_binders copy repo`; definitions are pinned by their equations
(`DExpr` by its recursor, so a constructor cannot be added unpinned; `val`, `DefinedAt`, `hasX` constructor by
constructor). Negative controls and the path-test statement check: `scripts/test_adr72_statements.py`. Docstrings are
not compared. The definitions and statements are provisional (ADR 0072 §7): confirmed by the main session's review
before F1's gate.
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

/-! ## ADR 0072 -/

namespace Adr72Check

-- the pins share one binder list; most use part of it
set_option linter.unusedVariables false

open Polynomial Risch.Printed Risch.Build Risch.Interval

-- D-F1-E (the recursor: the constructors, in order)
universe u in
example : type_of% @DExpr.rec.{u} = ∀ {motive : DExpr → Sort u},
    motive .x → (∀ i, motive (.param i)) → (∀ q, motive (.rat q)) → motive .pi →
    (∀ a b, motive a → motive b → motive (.add a b)) → (∀ a b, motive a → motive b → motive (.mul a b)) →
    (∀ a, motive a → motive (.neg a)) → (∀ a, motive a → motive (.inv a)) →
    (∀ a k, motive a → motive (.zpow a k)) → (∀ a q, motive a → motive (.rpow a q)) →
    (∀ a, motive a → motive (.exp a)) → (∀ a, motive a → motive (.log a)) → (∀ a, motive a → motive (.abs a)) →
    (∀ a, motive a → motive (.sin a)) → (∀ a, motive a → motive (.cos a)) → (∀ a, motive a → motive (.tan a)) →
    (∀ a, motive a → motive (.cot a)) → (∀ a, motive a → motive (.sec a)) → (∀ a, motive a → motive (.csc a)) →
    (∀ a, motive a → motive (.sinh a)) → (∀ a, motive a → motive (.cosh a)) → (∀ a, motive a → motive (.tanh a)) →
    (∀ a, motive a → motive (.coth a)) → (∀ a, motive a → motive (.sech a)) → (∀ a, motive a → motive (.csch a)) →
    (∀ a, motive a → motive (.arctan a)) → (∀ a, motive a → motive (.arcsin a)) →
    (∀ a, motive a → motive (.arccos a)) →
    (∀ a, motive a → motive (.floor a)) → (∀ P k, motive (.algRoot P k)) → motive .y → ∀ t, motive t := rfl

-- D-F1-R
example (P : ℚ[X]) : realRoots P = ((P.map (algebraMap ℚ ℝ)).roots.toFinset.sort (· ≤ ·)) := rfl

-- D-F1-V (constructor by constructor)
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : DExpr.x.val env t = t := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.param i).val env t = env i := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.rat q).val env t = (q : ℝ) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : DExpr.pi.val env t = Real.pi := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.add a b).val env t = a.val env t + b.val env t := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.mul a b).val env t = a.val env t * b.val env t := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.neg a).val env t = -a.val env t := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.inv a).val env t = (a.val env t)⁻¹ := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.zpow a k).val env t = a.val env t ^ k := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.rpow a q).val env t = Real.rpow (a.val env t) q := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.exp a).val env t = Real.exp (a.val env t) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.log a).val env t = Real.log (a.val env t) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.abs a).val env t = |a.val env t| := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.sin a).val env t = Real.sin (a.val env t) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.cos a).val env t = Real.cos (a.val env t) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.tan a).val env t = Real.sin (a.val env t) / Real.cos (a.val env t) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.cot a).val env t = Real.cos (a.val env t) / Real.sin (a.val env t) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.sec a).val env t = (Real.cos (a.val env t))⁻¹ := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.csc a).val env t = (Real.sin (a.val env t))⁻¹ := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.sinh a).val env t = Real.sinh (a.val env t) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.cosh a).val env t = Real.cosh (a.val env t) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.tanh a).val env t = Real.tanh (a.val env t) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.coth a).val env t = (Real.tanh (a.val env t))⁻¹ := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.sech a).val env t = (Real.cosh (a.val env t))⁻¹ := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.csch a).val env t = (Real.sinh (a.val env t))⁻¹ := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.arctan a).val env t = Real.arctan (a.val env t) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.arcsin a).val env t = Real.arcsin (a.val env t) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.floor a).val env t = ((Int.floor (a.val env t) : ℤ) : ℝ) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.algRoot P n).val env t = (realRoots P).getD n 0 := rfl

-- D-F1-D (constructor by constructor)
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : DExpr.x.DefinedAt env t = (True) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.param i).DefinedAt env t = (True) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.rat q).DefinedAt env t = (True) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : DExpr.pi.DefinedAt env t = (True) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.add a b).DefinedAt env t = (a.DefinedAt env t ∧ b.DefinedAt env t) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.mul a b).DefinedAt env t = (a.DefinedAt env t ∧ b.DefinedAt env t) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.neg a).DefinedAt env t = (a.DefinedAt env t) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.exp a).DefinedAt env t = (a.DefinedAt env t) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.abs a).DefinedAt env t = (a.DefinedAt env t) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.sin a).DefinedAt env t = (a.DefinedAt env t) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.cos a).DefinedAt env t = (a.DefinedAt env t) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.sinh a).DefinedAt env t = (a.DefinedAt env t) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.cosh a).DefinedAt env t = (a.DefinedAt env t) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.tanh a).DefinedAt env t = (a.DefinedAt env t) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.sech a).DefinedAt env t = (a.DefinedAt env t) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.arctan a).DefinedAt env t = (a.DefinedAt env t) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.floor a).DefinedAt env t = (a.DefinedAt env t) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.inv a).DefinedAt env t = (a.DefinedAt env t ∧ a.val env t ≠ 0) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.zpow a k).DefinedAt env t = (a.DefinedAt env t ∧ (0 ≤ k ∨ a.val env t ≠ 0)) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.rpow a q).DefinedAt env t = (a.DefinedAt env t ∧ 0 < a.val env t) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.log a).DefinedAt env t = (a.DefinedAt env t ∧ 0 < a.val env t) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.tan a).DefinedAt env t = (a.DefinedAt env t ∧ Real.cos (a.val env t) ≠ 0) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.sec a).DefinedAt env t = (a.DefinedAt env t ∧ Real.cos (a.val env t) ≠ 0) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.cot a).DefinedAt env t = (a.DefinedAt env t ∧ Real.sin (a.val env t) ≠ 0) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.csc a).DefinedAt env t = (a.DefinedAt env t ∧ Real.sin (a.val env t) ≠ 0) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.coth a).DefinedAt env t = (a.DefinedAt env t ∧ a.val env t ≠ 0) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.csch a).DefinedAt env t = (a.DefinedAt env t ∧ a.val env t ≠ 0) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.arcsin a).DefinedAt env t = (a.DefinedAt env t ∧ |a.val env t| < 1) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.algRoot P n).DefinedAt env t = (P ≠ 0 ∧ n < (realRoots P).length) := rfl

-- D-F1-X (constructor by constructor)
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : DExpr.x.hasX = (true) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.param i).hasX = (false) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.rat q).hasX = (false) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : DExpr.pi.hasX = (false) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.algRoot P n).hasX = (false) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.add a b).hasX = (a.hasX || b.hasX) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.mul a b).hasX = (a.hasX || b.hasX) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.neg a).hasX = (a.hasX) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.inv a).hasX = (a.hasX) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.exp a).hasX = (a.hasX) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.log a).hasX = (a.hasX) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.abs a).hasX = (a.hasX) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.sin a).hasX = (a.hasX) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.cos a).hasX = (a.hasX) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.tan a).hasX = (a.hasX) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.cot a).hasX = (a.hasX) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.sec a).hasX = (a.hasX) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.csc a).hasX = (a.hasX) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.sinh a).hasX = (a.hasX) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.cosh a).hasX = (a.hasX) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.tanh a).hasX = (a.hasX) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.coth a).hasX = (a.hasX) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.sech a).hasX = (a.hasX) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.csch a).hasX = (a.hasX) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.arctan a).hasX = (a.hasX) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.arcsin a).hasX = (a.hasX) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.floor a).hasX = (a.hasX) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.zpow a k).hasX = (a.hasX) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) (i n : ℕ) (q : ℚ) (k : ℤ) (P : ℚ[X]) : (DExpr.rpow a q).hasX = (a.hasX) := rfl

-- D-F1-O (constructor by constructor)
example : DExpr.ofExpr .x = .x := rfl
example (q : ℚ) : DExpr.ofExpr (.rat q) = .rat q := rfl
example (a b : Expr) : DExpr.ofExpr (.add a b) = .add (.ofExpr a) (.ofExpr b) := rfl
example (a b : Expr) : DExpr.ofExpr (.mul a b) = .mul (.ofExpr a) (.ofExpr b) := rfl
example (a : Expr) : DExpr.ofExpr (.neg a) = .neg (.ofExpr a) := rfl
example (a : Expr) : DExpr.ofExpr (.inv a) = .inv (.ofExpr a) := rfl
example (a : Expr) (k : ℤ) : DExpr.ofExpr (.zpow a k) = .zpow (.ofExpr a) k := rfl
example (a : Expr) : DExpr.ofExpr (.exp a) = .exp (.ofExpr a) := rfl
example (a : Expr) : DExpr.ofExpr (.log a) = .log (.ofExpr a) := rfl

-- D-F1-S (the structure's recursor) and its readings
universe u in
example : type_of% @RootSum.rec.{u} = ∀ {motive : RootSum → Sort u},
    (∀ (R : List DExpr) (A : ℚ[X]) (S : List DExpr), motive ⟨R, A, S⟩) → ∀ t, motive t := rfl
example (env : ℕ → ℝ) (s : RootSum) : s.polyR env =
    ∑ i : Fin s.R.length, Polynomial.C (((s.R.get i).val env 0 : ℝ) : ℂ) * Polynomial.X ^ (i : ℕ) := rfl
example (env : ℕ → ℝ) (s : RootSum) : s.roots env = (s.polyR env).roots.toFinset := rfl
example (env : ℕ → ℝ) (s : RootSum) (α : ℂ) (t : ℝ) :
    s.argAt env α t = ∑ i : Fin s.S.length, (((s.S.get i).val env t : ℝ) : ℂ) * α ^ (i : ℕ) := rfl
example (s : RootSum) (α : ℂ) : s.coefAt α = (s.A.map (algebraMap ℚ ℂ)).eval α := rfl

-- D-F1-W
example (env : ℕ → ℝ) (s : RootSum) (I : Set ℝ) : s.WellFormed env I =
    ((∀ c ∈ s.R, c.hasX = false ∧ c.DefinedAt env 0) ∧ s.polyR env ≠ 0 ∧
      ∀ t ∈ I, ∀ c ∈ s.S, c.DefinedAt env t) := rfl

-- D-F1-L
example (g : ℝ → ℂ) (I : Set ℝ) (ℓ : ℝ → ℂ) :
    ContLog g I ℓ = (ContinuousOn ℓ I ∧ ∀ t ∈ I, Complex.exp (ℓ t) = g t) := rfl

-- D-F1-F
universe u in
example : type_of% @DForm.rec.{u} = ∀ {motive : DForm → Sort u},
    (∀ (main : DExpr) (sums : List RootSum), motive ⟨main, sums⟩) → ∀ t, motive t := rfl
example (env : ℕ → ℝ) (d : DForm) (ℓ : ℕ → ℂ → ℝ → ℂ) (t : ℝ) : d.sumsVal env ℓ t =
    ∑ j : Fin d.sums.length, (∑ α ∈ (d.sums.get j).roots env, (d.sums.get j).coefAt α * ℓ j α t).re := rfl

-- D-F1-RO
example (env : ℕ → ℝ) (d : DForm) (I : Set ℝ) (F : ℝ → ℝ) : d.ReadsOn env I F =
    ∃ ℓ : ℕ → ℂ → ℝ → ℂ,
      (∀ j : Fin d.sums.length, ∀ α ∈ (d.sums.get j).roots env,
        ContLog ((d.sums.get j).argAt env α) I (ℓ j α)) ∧
      ∀ t ∈ I, F t = d.main.val env t + d.sumsVal env ℓ t := rfl

-- D-F1-A
example (env : ℕ → ℝ) (d : DForm) (f : ℝ → ℝ) (I : Set ℝ) : d.AntiderivOn env f I =
    ((∀ s ∈ d.sums, s.WellFormed env I) ∧
      ∃ F : ℝ → ℝ, d.ReadsOn env I F ∧ ∀ t ∈ I, d.main.DefinedAt env t ∧ HasDerivAt F (f t) t) := rfl

-- val_ofExpr (F1-E1)
theorem val_ofExpr :
    ∀ (env : ℕ → ℝ) (t : ℝ) (e : Expr), (DExpr.ofExpr e).val env t = realValAt t e :=
  @_root_.Risch.Printed.val_ofExpr
example : type_of% @val_ofExpr = type_of% @_root_.Risch.Printed.val_ofExpr := rfl
#same_binders val_ofExpr _root_.Risch.Printed.val_ofExpr

-- definedAt_ofExpr_iff (F1-E2)
theorem definedAt_ofExpr_iff :
    ∀ (env : ℕ → ℝ) (t : ℝ) (e : Expr),
      (DExpr.ofExpr e).DefinedAt env t ↔ ∀ cd ∈ e.conditions, cd.RealHoldsAt t :=
  @_root_.Risch.Printed.definedAt_ofExpr_iff
example : type_of% @definedAt_ofExpr_iff = type_of% @_root_.Risch.Printed.definedAt_ofExpr_iff := rfl
#same_binders definedAt_ofExpr_iff _root_.Risch.Printed.definedAt_ofExpr_iff

-- readsOn_sub_const (F1-U)
theorem readsOn_sub_const :
    ∀ (env : ℕ → ℝ) (d : DForm) {I : Set ℝ} (hI : IsPreconnected I) {F G : ℝ → ℝ}
      (hF : d.ReadsOn env I F) (hG : d.ReadsOn env I G), ∃ c : ℝ, ∀ t ∈ I, F t - G t = c :=
  @_root_.Risch.Printed.DForm.readsOn_sub_const
example : type_of% @readsOn_sub_const = type_of% @_root_.Risch.Printed.DForm.readsOn_sub_const := rfl
#same_binders readsOn_sub_const _root_.Risch.Printed.DForm.readsOn_sub_const

-- exists_readsOn (F1-N)
theorem exists_readsOn :
    ∀ (env : ℕ → ℝ) (d : DForm) {I : Set ℝ} (hIo : IsOpen I) (hIc : Convex ℝ I)
      (hc : ∀ s ∈ d.sums, ∀ α ∈ s.roots env, ContinuousOn (s.argAt env α) I)
      (h0 : ∀ s ∈ d.sums, ∀ α ∈ s.roots env, ∀ t ∈ I, s.argAt env α t ≠ 0), ∃ F, d.ReadsOn env I F :=
  @_root_.Risch.Printed.DForm.exists_readsOn
example : type_of% @exists_readsOn = type_of% @_root_.Risch.Printed.DForm.exists_readsOn := rfl
#same_binders exists_readsOn _root_.Risch.Printed.DForm.exists_readsOn

end Adr72Check
