import Tool.Run

/-!
# ADR 0076 §17: what backs a printed interval

`segCheck` accepts the honest intervals and refuses forged ones; the tool prints a named interval only when it accepts
(the bounds printed are the ones accepted); a shown formula's own poles are part of the sentence (the two inputs that
printed a wrong interval beside "Proved as printed" until 2026-12-23).
-/

set_option autoImplicit false

namespace Risch.Tool.TestAdr76Interval

open Risch Risch.Printed Risch.Analytic.QI Risch.Tool

def X : DExpr := .x
def L (p q : ℚ) : DExpr := .add (.mul (.rat p) .x) (.rat q)
def two : DExpr := .sin (.add (.log X) (.inv (L 1 (-2))))
def neg : DExpr := .cos (.log (L (-1) 1))

/-! ## The check: honest intervals -/

#guard segCheck 1 (some 0) none (.sin (.log X))
#guard segCheck (-5/3) (some (-2)) none (.cos (.log (L 3 6)))
#guard segCheck 1 (some 0) (some 2) two
#guard segCheck 0 none (some 1) neg
#guard segCheck (-1) none none (.arctan (L 1 1))
#guard segCheck 1 (some (1/2)) (some (3/2)) two              -- a smaller interval is fine
#guard segCheck 1 (some 0) none (.sin (.zpow X (-2)))

/-! ## Forged intervals (each near an honest one) -/

#guard !segCheck 1 none none (.sin (.log X))                 -- no bound at all
#guard !segCheck 1 (some (-1/100)) none (.sin (.log X))      -- a bound past the singularity
#guard !segCheck (-1) none (some 0) (.sin (.log X))          -- the wrong side: log of a negative number
#guard segCheck (-1) none (some 0) (.sin (.inv X))           -- (non-vacuous: for 1/x that side is fine)
#guard !segCheck 1 (some 0) (some 3) two                     -- across the pole at 2
#guard !segCheck 3 (some 0) (some 2) two                     -- the anchor outside
#guard !segCheck 0 (some 0) (some 2) two                     -- the anchor at the end
#guard !segCheck 0 none (some 2) neg                         -- past the end, a negative slope
#guard !segCheck 1 (some 0) none (.sin (.log (.mul X X)))    -- not linear: refused, not guessed
#guard !segCheck 1 (some 0) none (.arctan (.inv (.rat 0)))   -- 1/0

-- the curve variable and arccos, inside a listed argument (`defOn`) and bare (`InQI`: `segArgs` lists nothing there)
#guard !segCheck 0 none none (.sin .y)
#guard !segCheck 0 none none (.sin (.arccos .x))
#guard !segCheck 0 none none .y
#guard !segCheck 0 none none (.arccos .x)
#guard !segCheck 0 none none (.arcsin .x)
#guard !segCheck 0 none none (.add (.sin .x) (.arccos .x))
#guard segCheck 0 none none (.add (.sin .x) (.cos .x))       -- (non-vacuous: the honest neighbour)

/-! ## `InQI` and `segArgs` together (the lead, 2026-12-23)

Every function `InQI` accepts must be handled by `segArgs`: its argument listed, or the function named here as one whose
condition is local (`isLocal`; the pins below say `segArgs` looks through it). A function newly accepted by `InQI`
(arcsin, arccos in §16) makes `inQI_handled` fail until `segArgs` lists its argument in the same change. -/

/-- Accepted without listing an argument. No function is added here without a proof that its condition is local. -/
def isLocal : DExpr → Bool
  | .x | .rat _ | .add _ _ | .mul _ _ | .neg _ | .inv _ | .zpow _ _ | .exp _ | .log _ => true
  | _ => false

/-- The argument of the functions that must be listed. A new constructor has none here, so accepting it fails too. -/
def listedArg : DExpr → Option DExpr
  | .sin a | .cos a | .tan a | .cot a | .sec a | .csc a | .arctan a | .arcsin a | .arccos a => some a
  | _ => none

def Handled (F : DExpr → Bool) : Prop :=
  ∀ e, F e = true → isLocal e = true ∨ ∃ a, listedArg e = some a ∧ segArgs e = a :: segArgs a

theorem inQI_handled : Handled InQI := by
  intro e; cases e <;> simp [InQI, isLocal, listedArg, segArgs]

example (a b : DExpr) : segArgs (.add a b) = segArgs a ++ segArgs b := rfl
example (a b : DExpr) : segArgs (.mul a b) = segArgs a ++ segArgs b := rfl
example (a : DExpr) : segArgs (.neg a) = segArgs a := rfl
example (a : DExpr) : segArgs (.inv a) = segArgs a := rfl
example (a : DExpr) (k : ℤ) : segArgs (.zpow a k) = segArgs a := rfl
example (a : DExpr) : segArgs (.exp a) = segArgs a := rfl
example (a : DExpr) : segArgs (.log a) = segArgs a := rfl

-- controls: `InQI` accepting one more function, with `segArgs` as it is, is not handled
example : ¬ Handled (fun e => InQI e || match e with | .arcsin _ => true | _ => false) := fun h => by
  simpa [isLocal, listedArg, segArgs] using h (.arcsin .x) rfl
example : ¬ Handled (fun e => InQI e || match e with | .arccos _ => true | _ => false) := fun h => by
  simpa [isLocal, listedArg, segArgs] using h (.arccos .x) rfl
example : ¬ Handled (fun e => InQI e || match e with | .sinh _ => true | _ => false) := fun h => by
  simpa [isLocal, listedArg] using h (.sinh .x) rfl

/-! ## The producer: every interval it returns is one the check accepted -/

def fam : List DExpr :=
  let ls := [L 1 0, L 1 1, L (-1) 2, L 3 6, L (-2) (-1), L (1/2) (-3)]
  let at' := ls.flatMap fun l => [.log l, .inv l, .zpow l (-2), l]
  at'.flatMap fun a => at'.flatMap fun b => [.sin (.add a b), .mul (.sin a) (.arctan b)]
#guard fam.all fun e => match QIRoute.anchorFor e with
  | some (c, lo, hi) => if AdmQ e then c == 0 && lo.isNone && hi.isNone else segCheck c lo hi e
  | none => true
#guard 300 < (fam.filter fun e => !AdmQ e && (QIRoute.anchorFor e).isSome).length   -- not vacuous

/-! ## The formula's own poles -/

/-- `arctan(eˣ/x)`'s derivative is defined at `0`; the formula is not. -/
def shown : DExpr := .arctan (.mul (.exp X) (.inv X))
def deriv : DExpr := .mul (.add (.mul X (.exp X)) (.neg (.exp X))) (.inv (.add (.zpow X 2) (.zpow (.exp X) 2)))
example : deriv.DefinedAt (fun _ => 0) 0 ∧ ¬ shown.DefinedAt (fun _ => 0) 0 := by
  constructor <;> simp [deriv, shown, X, DExpr.DefinedAt, DExpr.val]

def o (s : String) := run s
#guard let r := o "x*sin(x)+(x*exp(x)-exp(x))/(x^2+exp(2*x))"; r.checked &&
  (r.display.getD "") == "-cos(x)*x + sin(x) + arctan(exp(x)/x)" &&
  r.holds == "On every open interval where the integrand and the formula shown are both defined."
#guard let r := o "sin(log(x))+((x-1)*exp(x)-exp(x))/((x-1)^2+exp(2*x))"; r.checked &&
  ((r.display.getD "").splitOn "arctan(exp(x)/(1 - x))").length == 2 &&
  r.holds == "For x > 0, on every open interval where the integrand and the formula shown are both defined."
-- no named interval without the check: log(x²) is not linear, so no interval is claimed
#guard let r := o "sin(log(x^2))"; r.verdict == "integral" && (r.holds.splitOn "No interval is claimed").length == 2

end Risch.Tool.TestAdr76Interval
