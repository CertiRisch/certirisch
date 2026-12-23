import Risch.Analytic.QI.Route

/-!
# ADR 0076 Q2 tests: the route over `ℚ(i)` (`runQ`), rebasing and its forgeries

The frozen draft v2's `#guard`s (ADR 0076 §1.2 items 2, 3, 16; §4), now run against the library's `runQ`:
honest inputs of S0's classes, `notElementary` inputs, the winding input 1/(5 + 3 cos x), typed refusals, the
rebasing input eˣ·sin(x/2)·sin(x/3) through the rebased path (the lead's required guard), forged witnesses
`wBad1`–`wBad7`, the nested input, degenerate inputs; and S1's `x:rebase3` with a witness.
-/

set_option autoImplicit false

namespace Risch.Analytic.QI.Q2Tests

open CompPoly Risch Risch.GC Risch.NumField Risch.S2 Risch.S2b Risch.M2I Risch.Analytic Risch.Printed Risch.Trig
open Risch.Analytic.QI

def kindQ : QResult KI → String
  | .ran _ _ _ _ (.integral ..) => "integral"
  | .ran _ _ _ _ .notElementary => "notElementary"
  | .ran _ _ _ _ .unknown => "unknown"
  | .ran _ _ _ _ (.invalidTower _) => "invalidTower"
  | .refused .notInFragment => "notInFragment"
  | .refused .buildFailed => "buildFailed"
  | .refused (.report r) => match r with
    | .undefined => "undefined" | .logConst .. => "logConst" | .expConst .. => "expConst"
    | .expRoot .. => "expRoot" | .logRoot .. => "logRoot"

def none' : ExprK KI → RebaseW KI := fun _ => ⟨[], []⟩
def run (e : DExpr) (pr : ExprK KI → RebaseW KI := none') : String := kindQ (runQ PE ιI pr e)

def X : DExpr := .x
def r (q : ℚ) : DExpr := .rat q
def lin (q : ℚ) : DExpr := .mul (.rat q) .x

/-! ## QI-D1, QI-D2: the fragment and the lowering -/

#guard InQI (.tan (.log X)) == true
#guard InQI (.exp (.sin (.mul X X))) == true
#guard InQI (.mul X .pi) == false
#guard InQI (.rpow X (1 / 2)) == false
#guard InQI (.arctan X) == true   -- ADR 0076 §13
#guard InQI (.arcsin X) == false
#guard InQI (.abs X) == false
#guard (lowerQ ιI (.sin .pi)).isNone
#guard (lowerQ ιI (.sin (.log X))).isSome

/-- T0's class inside `DExpr`. -/
def embT0 : Risch.Trig.T0.T0Expr → DExpr
  | .rat q => .rat q
  | .sin q => .sin (lin q) | .cos q => .cos (lin q) | .tan q => .tan (lin q)
  | .cot q => .cot (lin q) | .sec q => .sec (lin q) | .csc q => .csc (lin q)
  | .add a b => .add (embT0 a) (embT0 b) | .mul a b => .mul (embT0 a) (embT0 b)
  | .neg a => .neg (embT0 a) | .inv a => .inv (embT0 a) | .zpow a k => .zpow (embT0 a) k

/-! T0-agree: on T0's class (over `QI`), `lowerQ` is T0's signed encoding `T0Expr.toK`. -/
#guard lowerQ (K := QI) ι (embT0 (.sin 2)) == some (Risch.Trig.T0.T0Expr.toK (.sin 2))
#guard lowerQ (K := QI) ι (embT0 (.cos (1 / 2))) == some (Risch.Trig.T0.T0Expr.toK (.cos (1 / 2)))
#guard lowerQ (K := QI) ι (embT0 (.tan 3)) == some (Risch.Trig.T0.T0Expr.toK (.tan 3))
#guard lowerQ (K := QI) ι (embT0 (.cot 1)) == some (Risch.Trig.T0.T0Expr.toK (.cot 1))
#guard lowerQ (K := QI) ι (embT0 (.add (.sec 1) (.mul (.rat 2) (.zpow (.csc 3) (-2))))) ==
  some (Risch.Trig.T0.T0Expr.toK (.add (.sec 1) (.mul (.rat 2) (.zpow (.csc 3) (-2)))))

/-! ## The route: honest inputs (S0's classes), refusals, the winding input -/

-- linear: eˣ·sin x, x·eˣ·sin x
#guard run (.mul (.exp X) (.sin X)) == "integral"
#guard run (.mul X (.mul (.exp X) (.sin X))) == "integral"
-- general arguments: e^{sin x}·cos x, sin(log x), x·sin(log x), sin(eˣ)·eˣ
#guard run (.mul (.exp (.sin X)) (.cos X)) == "integral"
#guard run (.sin (.log X)) == "integral"
#guard run (.mul X (.sin (.log X))) == "integral"
#guard run (.mul (.sin (.exp X)) (.exp X)) == "integral"
-- notElementary: e^{sin x}, log(sin x), sin(eˣ), eˣ·sin(x²)
#guard run (.exp (.sin X)) == "notElementary"
#guard run (.log (.sin X)) == "notElementary"
#guard run (.sin (.exp X)) == "notElementary"
#guard run (.mul (.exp X) (.sin (.mul X X))) == "notElementary"
-- item 16's winding input: 1/(5 + 3 cos x) (the log argument E + 1/3 winds around 0)
#guard run (.inv (.add (r 5) (.mul (r 3) (.cos X)))) == "integral"
-- (c): the constant e¹ is needed: a typed refusal
#guard run (.exp (.add (.zpow (.sin X) 2) (.zpow (.cos X) 2))) == "expConst"
-- outside the fragment
#guard run (.mul (.exp X) (.cos (.mul .pi X))) == "notInFragment"
#guard run (.arctan X) == "integral"   -- ADR 0076 §13
#guard run (.arcsin X) == "notInFragment"

/-! ## Rebasing (§2(d)): eˣ·sin(x/2)·sin(x/3) (the lead's mixed test) -/

/-- The input. -/
def eR : DExpr := .mul (.exp X) (.mul (.sin (lin (1 / 2))) (.sin (lin (1 / 3))))
/-- Its lowered `exp` arguments `ι·(x/2)`, `ι·(x/3)`. -/
def A2 : ExprK KI := .mul (.cst ιI) (.mul (.cst ((1 / 2 : ℚ) : KI)) .x)
def A3 : ExprK KI := .mul (.cst ιI) (.mul (.cst ((1 / 3 : ℚ) : KI)) .x)
/-- The honest witness: `b = ι·x/2 − ι·x/3 = ι·x/6` (coefficients over the listed arguments); `ι·x/2 = 3b`,
`ι·x/3 = 2b`. -/
def cs : List (ExprK KI × List ℤ) := [(A2, [3]), (.neg A2, [-3]), (A3, [2]), (.neg A3, [-2])]
def wOK : RebaseW KI := ⟨cs, [[1, 0, -1, 0]]⟩

-- without a witness: the builder's `expRoot` report
#guard run eR == "expRoot"
-- with the honest witness: answered
#guard run eR (fun _ => wOK) == "integral"
-- (required) the honest witness answers **through the rebased path**: the run built `rebase wOK k`
#guard (match lowerQ ιI eR with
  | some k => match runQ PE ιI (fun _ => wOK) eR with
    | .ran k' _ _ _ (.integral ..) => k' == rebase wOK k
    | _ => false
  | none => false) == true
-- the check's own expression builds, and every identity is 0 there
#guard (match buildK (chkQ wOK) with
  | .rep rc => match repOfK (chkQ wOK) rc with
    | .ok o => idsZero wOK (chkQ wOK) o
    | .error _ => false
  | _ => false) == true
-- every listed argument is an `exp` argument of the input
#guard (match lowerQ ιI eR with | some k => coordsIn wOK k | none => false) == true

/-! Forged witnesses (rule 9b): each is refused by the check, and the run falls back to the unrebased input. -/
-- wrong coordinates (ι·x/2 = 2b)
def wBad1 : RebaseW KI := ⟨[(A2, [2]), (.neg A2, [-2]), (A3, [2]), (.neg A3, [-2])], [[1, 0, -1, 0]]⟩
#guard run eR (fun _ => wBad1) == "expRoot"
-- a wrong basis (b = ι·x/2 + ι·x/3) with the honest coordinates
def wBad2 : RebaseW KI := ⟨cs, [[1, 0, 1, 0]]⟩
#guard run eR (fun _ => wBad2) == "expRoot"
-- a degenerate witness: listed arguments, empty basis (every monomial is 1)
def wBad3 : RebaseW KI := ⟨[(A2, []), (A3, [])], []⟩
#guard run eR (fun _ => wBad3) == "expRoot"
-- one argument right, its negative wrong
def wBad4 : RebaseW KI := ⟨[(A2, [3]), (.neg A2, [3]), (A3, [2]), (.neg A3, [-2])], [[1, 0, -1, 0]]⟩
#guard run eR (fun _ => wBad4) == "expRoot"

/-! Honest-input control (checklist 3): a witness on an input that needs none does not change the answer. -/
def wId : RebaseW KI := ⟨[(A2, [1])], [[1]]⟩
#guard run (.mul (.exp X) (.sin (lin (1 / 2)))) (fun _ => wId) == "integral"

/-! The rebased monomial agrees with the identity it was checked against: `e^{ι·x/2} − (e^{ι·x/2 − ι·x/3})³` rebases
to `0`. -/
def kM : ExprK KI := .add (.exp A2) (.neg (.zpow (.exp (.add A2 (.neg A3))) 3))
#guard (match buildK (rebase wOK kM) with
  | .rep rc => match repOfK (rebase wOK kM) rc with
    | .ok o => o.top == 0
    | .error _ => false
  | _ => false) == true

/-! A listed argument that is not an `exp` argument of the input (`1/(x − 5)`): refused by `coordsIn`. -/
def wBad5 : RebaseW KI := ⟨cs ++ [(.inv (.add .x (.cst (-5))), [0])], [[1, 0, -1, 0, 0]]⟩
#guard (match lowerQ ιI eR with | some k => coordsIn wBad5 k | none => true) == false
#guard run eR (fun _ => wBad5) == "expRoot"

/-! A listed argument that is not an `exp` argument of the input but whose identity holds (`ι·x/2 + ι·x/3 = 5b`):
refused by `coordsIn` alone. -/
def wBad7 : RebaseW KI := ⟨cs ++ [(.add A2 A3, [5])], [[1, 0, -1, 0, 0]]⟩
#guard run eR (fun _ => wBad7) == "expRoot"

/-! Identities that cancel in a sum (`−b + b + b − b = 0`) but are nonzero separately: refused (each is checked). -/
def wBad6 : RebaseW KI := ⟨[(A2, [4]), (.neg A2, [-4]), (A3, [1]), (.neg A3, [-1])], [[1, 0, -1, 0]]⟩
#guard run eR (fun _ => wBad6) == "expRoot"

/-! Nested: a listed argument that itself needs rebasing (`sin(x/2)·sin(x/3)` inside `exp`): the builder refuses
`chkQ`, and the run falls back to the input's typed refusal. -/
def eN : DExpr := .exp (.mul (.sin (lin (1 / 2))) (.sin (lin (1 / 3))))
def aN : ExprK KI := (lowerQ ιI (.mul (.sin (lin (1 / 2))) (.sin (lin (1 / 3))))).getD .x
def wN : RebaseW KI := ⟨[(aN, [1])], [[1]]⟩
#guard (match lowerQ ιI eN with | some k => coordsIn wN k | none => false) == true
#guard (match buildK (chkQ wN) with | .report _ => true | _ => false) == true
#guard run eN (fun _ => wN) == "expRoot"
-- the same input with the inner arguments listed (the honest witness) is rebased and answered
#guard run eN (fun _ => wOK) != "expRoot"

/-! Degenerate inputs (checklist 2): the zero integrand, a constant, and division by an identically zero expression. -/
#guard run (r 0) == "integral"
#guard run (.exp (r 0)) == "integral"
#guard run (.inv (.add (.add (.zpow (.sin X) 2) (.zpow (.cos X) 2)) (r (-1)))) == "undefined"

/-! S1's `x:rebase3` (ADR 0076 §6): e^{x/2}·e^{x/3}·cos x, as written (`lowerQ` keeps both exponentials), needs a
witness: `b = x/2 − x/3 = x/6`, `x/2 = 3b`, `x/3 = 2b`. -/
def eR3 : DExpr := .mul (.mul (.exp (lin (1 / 2))) (.exp (lin (1 / 3)))) (.cos X)
def B2 : ExprK KI := .mul (.cst ((1 / 2 : ℚ) : KI)) .x
def B3 : ExprK KI := .mul (.cst ((1 / 3 : ℚ) : KI)) .x
def wR3 : RebaseW KI := ⟨[(B2, [3]), (B3, [2])], [[1, -1]]⟩
#guard run eR3 == "expRoot"
#guard run eR3 (fun _ => wR3) == "integral"

end Risch.Analytic.QI.Q2Tests
