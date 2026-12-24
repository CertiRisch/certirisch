import Tool.DispCheck
import Tool.QIRoute
import Tool.ToDExpr
import Tool.Print
import Risch.Display.Core

/-!
# The trig route's display, proved as printed by reading it back (a stopgap that step A1 removes)

ADR 0074 §17 step A1 builds the trig route's display as a `DExpr` tree and checks that tree with `checkT`
(`Risch.Display.checkT_antiderivOn`). Until then the route builds its display as text, checked numerically. This
stopgap (the lead, 2026-12-23, for Preview.4) reads the shown text back into a tree, with the tool's own parser
(`parse`, `ToDExpr.ofSrc`), folds rational constants, and runs `checkT` on that tree and the integrand's.

**Why the parser need not be trusted.** The display is reported "proved as printed" only if printing the checked tree
gives exactly the shown text in both styles: `Print.toUni` of the tree equals the Unicode text shown
(`Display.uniMath` of the display), and one of the tree's two ASCII printings (its Unicode printing written in ASCII,
`Display.asciiText`, or the input syntax, `Print.toAscii`) equals the ASCII text shown. So the theorem is about the tree whose printing the user reads, whatever the parser and the folding
did. The integrand's tree is the one the parser reads from the input, as for every `DExpr` route (its "Read as" line).

**Never a timeout.** `checkT` runs only on trees of at most `maxNodes` nodes (the display's and the integrand's): the
bound is set from the corpus measurement, so that the stopgap's time stays far below the answer's own.
-/

namespace Risch.Tool.TrigProved

open Risch.Printed Risch.Display Risch.Tool

/-- The value of a closed rational subterm (no `x`, parameter, `π` or function), if it is one. -/
def constVal? : DExpr → Option ℚ
  | .rat q => some q
  | .add a b => do pure ((← constVal? a) + (← constVal? b))
  | .mul a b => do pure ((← constVal? a) * (← constVal? b))
  | .neg a => (- ·) <$> constVal? a
  | .inv a => do let q ← constVal? a; if q = 0 then none else pure q⁻¹
  | .zpow a k => do let q ← constVal? a; if q = 0 ∧ k < 0 then none else pure (q ^ k)
  | _ => none

/-- Rational constants folded: every closed rational subterm becomes `.rat` (untrusted: the exact reprint guards it). -/
def fold : DExpr → DExpr
  | e@(.add a b) => (constVal? e).elim (.add (fold a) (fold b)) .rat
  | e@(.mul a b) =>
    match constVal? e with
    | some q => .rat q
    | none =>
      -- `a/c` stays a division by `c` (the printer writes `x/2` from `.mul .x (.inv (.rat 2))`)
      let fb := match b with
        | .inv c => (constVal? c).elim (fold b) fun q => .inv (.rat q)
        | _ => fold b
      -- a negative leading constant as a negation (the printer writes `−(1/2)·cos(x)` from `.neg (.mul …)`)
      match fold a, b with
      | .rat q, _ => if q < 0 then .neg (.mul (.rat (-q)) fb) else .mul (.rat q) fb
      | .neg (.rat q), _ => .neg (.mul (.rat q) fb)
      -- `−x/2`: the parser reads `(−x)/2`, the printer writes `−x/2` from `.neg (.mul .x (.inv (.rat 2)))`
      | .neg a', .inv _ => .neg (.mul a' fb)
      | fa, _ => .mul fa fb
  -- a negated constant stays a negation: the printer writes `a + (−c)` as `a − c`
  | .neg a => .neg (fold a)
  | e@(.inv a) => (constVal? e).elim (.inv (fold a)) .rat
  | e@(.zpow a k) => (constVal? e).elim (.zpow (fold a) k) .rat
  | .rpow a q => .rpow (fold a) q
  | .exp a => .exp (fold a) | .log a => .log (fold a) | .abs a => .abs (fold a)
  | .sin a => .sin (fold a) | .cos a => .cos (fold a) | .tan a => .tan (fold a)
  | .cot a => .cot (fold a) | .sec a => .sec (fold a) | .csc a => .csc (fold a)
  | .sinh a => .sinh (fold a) | .cosh a => .cosh (fold a) | .tanh a => .tanh (fold a)
  | .coth a => .coth (fold a) | .sech a => .sech (fold a) | .csch a => .csch (fold a)
  | .arctan a => .arctan (fold a) | .arcsin a => .arcsin (fold a) | .floor a => .floor (fold a)
  | e => e

/-- The number of nodes of a tree. -/
def nodes : DExpr → Nat
  | .add a b | .mul a b => nodes a + nodes b + 1
  | .neg a | .inv a | .zpow a _ | .rpow a _ | .exp a | .log a | .abs a | .sin a | .cos a | .tan a | .cot a
  | .sec a | .csc a | .sinh a | .cosh a | .tanh a | .coth a | .sech a | .csch a | .arctan a | .arcsin a
  | .floor a => nodes a + 1
  | _ => 1

/-- A condition that holds at every point: a nonzero, or positive, rational constant. -/
def trivialCond : Cond → Bool
  | .ne0 (.rat q) => q != 0
  | .pos (.rat q) => 0 < q
  | _ => false

/-- The formula is defined at every real point: each of its conditions (`defCond`) holds everywhere. Used for the
whole-line sentence: `checkT`'s and `checkQ`'s theorems assume the display's conditions as well as the integrand's. -/
def definedEverywhere (d : DExpr) : Bool := (defCond d).all trivialCond

/-- **`definedEverywhere` is sound** (the lead, 2026-12-23: the whole-line sentence needs a theorem): when it holds,
every condition of the formula holds at every real point, so the formula is defined there (`conds_defined`). -/
theorem definedEverywhere_sound {d : DExpr} (h : definedEverywhere d = true) (env : ℕ → ℝ) (t : ℝ) :
    CondsAt env t (defCond d) := by
  intro c hc
  have hc' := List.all_eq_true.mp h c hc
  cases c with
  | ne0 a => cases a <;> simp_all [trivialCond, Cond.Holds, DExpr.val]
  | pos a => cases a <;> simp_all [trivialCond, Cond.Holds, DExpr.val]
  | _ => simp [trivialCond] at hc'

/-- The shown text, read back (folded or not), is proved defined at every real point (`definedEverywhere_sound`); `false`
when it does not read back. -/
def shownDefinedEverywhere (v disp : String) : Bool :=
  match parse (DispCheck.prep disp) with
  | .ok s => (ToDExpr.ofSrc v s).any fun t => definedEverywhere t || definedEverywhere (fold t)
  | .error _ => false

/-- The size bound for `checkT` (set from the corpus measurement; see the module docstring). -/
def maxNodes : Nat := 400

/-- **The exact reprint** (shared by every read-back check): the tree prints as the text shown, in both styles. The
Unicode text shown (`Display.uniMath` of the display) is `Print.toUni` of the tree, and the ASCII text shown is one of
the tree's two ASCII printings (its Unicode printing written in ASCII, or the input syntax `Print.toAscii`), exactly. -/
def printsAsShown (v disp : String) (d : DExpr) : Bool :=
  let u := Print.toUni v d
  u == Display.uniMath disp && (Display.asciiText u == Display.asciiText disp || Print.toAscii v d == Display.asciiText disp)

/-- Why a display was not proved (for the corpus report; never shown to the user). -/
inductive Miss where
  | noTree        -- the shown text does not read back to a tree (e.g. `⌊…⌋` written as text the parser refuses)
  | noIntegrand   -- the integrand has no tree
  | tooBig        -- over `maxNodes`
  | reprint       -- no candidate tree prints exactly as shown
  | check         -- `checkT` refuses every candidate that prints exactly as shown
  deriving BEq, Repr

/-- Which checker accepted the tree. -/
inductive By where
  | checkT
  | checkQ (w : Risch.Display.CheckQW)

/-- The tree whose printing is exactly the shown text in both styles, checked by `checkT` against the integrand's
tree: candidates are the tree read back and its folded form. `.ok (d, b)` only if `checkT ⟨d, []⟩ f = true` (or
`checkQ ⟨d, []⟩ f w = true` for `b = .checkQ w`) and
`Print.toUni v d = Display.uniMath disp` and `Display.asciiText (Print.toUni v d) = Display.asciiText disp`. -/
def provedTree (v disp : String) (integrand : Src) : Except Miss (DExpr × By) := do
  let raw ← match parse (DispCheck.prep disp) with
    | .ok s => (ToDExpr.ofSrc v s).elim (.error .noTree) .ok
    | .error _ => .error .noTree
  let f ← (ToDExpr.ofSrc v integrand).elim (.error .noIntegrand) .ok
  if nodes raw > maxNodes || nodes f > maxNodes then .error .tooBig
  let printsAsShown := printsAsShown v disp
  let cands := [raw, fold raw].filter printsAsShown
  if cands.isEmpty then .error .reprint
  -- `checkT` first; where it refuses (e.g. `x` outside a trig function), ADR 0076's `checkQ` with `QIRoute.wQ`'s
  -- witness (Q3b-S holds for every witness, given its three conditions: the display's, the integrand's and `SegOK`)
  match cands.find? (fun d => checkT ⟨d, []⟩ f) with
  | some d => .ok (d, .checkT)
  | none =>
    -- `checkQ_antiderivOn` also needs `SegOK w.c t (diffQ …)` at each point (Q3b-S's third condition; the analytic
    -- session's finding, 2026-12-23: without it a wrong formula, x·arctan(sin x / cos x) − x²/2 for x, passed):
    -- `segCheck` on the whole line gives it at every point (`segCheck_sound`), as the ℚ(i) route does
    match cands.findSome? (fun d => (QIRoute.wQ ⟨d, []⟩ f).bind fun w =>
        if Risch.Analytic.QI.segCheck w.c none none (Risch.Display.diffQ ⟨d, []⟩ f w.intFirst) then some (d, w)
        else none) with
    | some (d, w) => .ok (d, .checkQ w)
    | none => .error .check

end Risch.Tool.TrigProved
