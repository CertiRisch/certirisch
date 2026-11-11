import Risch.TowerK.Check
import Risch.Build.Expr

/-!
# ADR 0018, E1–E3: expressions over `K` and their meaning (ADR 0008's D1–D2 over `K`; signed off
2026-11-11; Appendix A's `E.lean`, verbatim but for this header)

`ExprK K` is ADR 0008's `Expr` with the rational leaf `rat (q : ℚ)` replaced by a constant leaf
`cst (c : K)`. The meaning reads constants through a ring hom `σ : K →+* L` (every embedding; its
image is constant by K0 when `K` is algebraic over `ℚ`). `ExpLog` is ADR 0008's (generic in `L`),
unchanged. Everything else is ADR 0008's text with `Expr ↦ ExprK K`.
-/

universe u

namespace Risch.M2I

open Risch
open Risch.Build (ExpLog)
open scoped Differential

variable (K : Type) [Field K] [DecidableEq K]

/-- **E1.** Exp/log expressions over `K(x)`. -/
inductive ExprK where
  | x
  | cst (c : K)
  | add (a b : ExprK)
  | mul (a b : ExprK)
  | neg (a : ExprK)
  | inv (a : ExprK)
  | zpow (a : ExprK) (k : ℤ)
  | exp (a : ExprK)
  | log (a : ExprK)
  deriving DecidableEq

variable {K}

namespace ExprK

/-- **E1.** Append unless listed. -/
def ins (e : ExprK K) (acc : List (ExprK K)) : List (ExprK K) := if e ∈ acc then acc else acc ++ [e]

/-- **E1.** Post-order traversal. -/
def post : ExprK K → List (ExprK K) → List (ExprK K)
  | .x, acc => ins .x acc
  | .cst c, acc => ins (.cst c) acc
  | .add a b, acc => ins (.add a b) (b.post (a.post acc))
  | .mul a b, acc => ins (.mul a b) (b.post (a.post acc))
  | .neg a, acc => ins (.neg a) (a.post acc)
  | .inv a, acc => ins (.inv a) (a.post acc)
  | .zpow a k, acc => ins (.zpow a k) (a.post acc)
  | .exp a, acc => ins (.exp a) (a.post acc)
  | .log a, acc => ins (.log a) (a.post acc)

/-- **E1.** The subterms, children first, each once; `e` last (every cited position indexes this
list, computed from `e`: rule 9c). -/
def subterms (e : ExprK K) : List (ExprK K) := e.post []

/-- **E1.** The immediate children. -/
def children : ExprK K → List (ExprK K)
  | .x | .cst _ => []
  | .add a b | .mul a b => [a, b]
  | .neg a | .inv a | .zpow a _ | .exp a | .log a => [a]

variable {L : Type u} [Field L] [Differential L]

/-- **E2.** The value of `e` in `S` at `X`, constants read by `σ`. -/
def eval (σ : K →+* L) (S : ExpLog L) (X : L) : ExprK K → L
  | .x => X
  | .cst c => σ c
  | .add a b => a.eval σ S X + b.eval σ S X
  | .mul a b => a.eval σ S X * b.eval σ S X
  | .neg a => - a.eval σ S X
  | .inv a => (a.eval σ S X)⁻¹
  | .zpow a k => a.eval σ S X ^ k
  | .exp a => S.E (a.eval σ S X)
  | .log a => S.Lg (a.eval σ S X)

/-- **E2.** `e` is defined in `S` at `X` (ADR 0008's conditions). -/
def Defined (σ : K →+* L) (S : ExpLog L) (X : L) : ExprK K → Prop
  | .x | .cst _ => True
  | .add a b | .mul a b => a.Defined σ S X ∧ b.Defined σ S X
  | .neg a => a.Defined σ S X
  | .inv a => a.Defined σ S X ∧ a.eval σ S X ≠ 0
  | .zpow a k => a.Defined σ S X ∧ (k < 0 → a.eval σ S X ≠ 0)
  | .exp a => a.Defined σ S X ∧ a.eval σ S X ∈ S.A
  | .log a => a.Defined σ S X ∧ a.eval σ S X ∈ S.P

/-- **E2.** One condition (ADR 0008's `Cond`). -/
inductive Cond (K : Type) [Field K] [DecidableEq K] where
  | nonzero (a : ExprK K)
  | expArg (a : ExprK K)
  | logArg (a : ExprK K)

/-- **E2.** The conditions of `e`, computed from `e`. -/
def conditions (e : ExprK K) : List (Cond K) :=
  e.subterms.filterMap fun
    | .inv a => some (.nonzero a)
    | .zpow a k => if k < 0 then some (.nonzero a) else none
    | .exp a => some (.expArg a)
    | .log a => some (.logArg a)
    | _ => none

/-- **E2.** What a condition says. -/
def Cond.Holds (σ : K →+* L) (S : ExpLog L) (X : L) : Cond K → Prop
  | .nonzero a => a.eval σ S X ≠ 0
  | .expArg a => a.eval σ S X ∈ S.A
  | .logArg a => a.eval σ S X ∈ S.P

end ExprK

/-- **E3 (the κ rule over `K`; the ADR's decision 6).** `κ` is a root of unity other than `1`,
detected by `κᵐ = 1` for some `1 ≤ m ≤ B` (`B` a bound passed by the caller; for `ℚ(i)`, `B = 4`
finds every root of unity: `±1, ±i`). Detection need not be complete for soundness: a missed
root of unity leaves a `logConst` report whose claim holds vacuously (the expression is then
defined nowhere). -/
def isRootOfUnityB (B : ℕ) (κ : K) : Bool :=
  κ ≠ 1 && (List.range B).any fun m => κ ^ (m + 1) = 1

end Risch.M2I
