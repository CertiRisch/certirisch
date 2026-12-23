import Tool.Run

/-!
# ADR 0076 §14: the tool's rebasing producer (`latticeRebase`, untrusted; QI-D3's check validates it)

The exponents' coordinates over `{t, ιt}`, the Hermite basis of their ℤ-lattice, each argument an integer combination
of it. Honest inputs answered; a forged witness refused by the check (the run falls back to the input: `expRoot`, not
a wrong answer); a two-generator lattice (an argument along `(1 + ι)x`) through the check and the builder; inputs the
builder already takes get no witness (conservativity).
-/

set_option autoImplicit false

namespace Risch.Tool.TestAdr76Rebase

open Risch Risch.M2I Risch.Printed Risch.Analytic.QI Risch.Tool Risch.Tool.QIRoute

def kindQ : QResult KI → String
  | .ran _ _ _ _ (.integral ..) => "integral"
  | .ran _ _ _ _ .notElementary => "notElementary"
  | .ran _ _ _ _ _ => "other"
  | .refused .notInFragment => "notInFragment"
  | .refused .buildFailed => "buildFailed"
  | .refused (.report r) => match r with
    | .expRoot .. => "expRoot" | .logRoot .. => "logRoot" | .expConst .. => "expConst" | .logConst .. => "logConst"
    | .undefined => "undefined"

def dOf (s : String) : Option DExpr := do let (src, _) ← (parseD s).toOption; ToDExpr.ofSrc "x" src
def kOf (s : String) : Option (ExprK KI) := do lowerQ ιI (← dOf s)
def runS (s : String) (pr : ExprK KI → RebaseW KI) : String := ((dOf s).map fun e => kindQ (runQ PE ιI pr e)).getD "-"

/-- QI-D3's check on a witness for `k`: listed arguments in `k`, and every identity `0` in the tower of `chkQ w`. -/
def checks (w : RebaseW KI) (k : ExprK KI) : Bool :=
  !w.coords.isEmpty && coordsIn w k &&
    match buildK (chkQ w) with
    | .rep rc => match repOfK (chkQ w) rc with | .ok o => idsZero w (chkQ w) o | .error _ => false
    | _ => false

/-! ## Honest: eˣ·sin(x/2)·sin(x/3) -/

def s1 := "exp(x)*sin(x/2)*sin(x/3)"
-- before (no producer): the builder's expRoot; with it: integral, the witness checked, the base ix/6
#guard runS s1 noRebase == "expRoot"
#guard runS s1 latticeRebase == "integral"
#guard ((kOf s1).map fun k => checks (latticeRebase k) k) == some true
#guard ((kOf s1).map fun k => (latticeRebase k).basis.length) == some 2
-- through the tool: answered and proved as printed
#guard let r := run s1; r.verdict == "integral" && r.route == "runQ" && r.checked

/-! ## A forged witness: one exponent off (a₁ = 4·b, not 3·b) -/

def forge (w : RebaseW KI) : RebaseW KI :=
  match w.coords with
  | (a, m) :: rest => ⟨(a, m.map (· + 1)) :: rest, w.basis⟩
  | [] => w
-- near the honest one (same arguments, same basis), but its first identity is false: the check refuses it, and the
-- run uses the input itself (expRoot), never the forged rebasing
#guard ((kOf s1).map fun k => checks (forge (latticeRebase k)) k) == some false
#guard runS s1 (fun k => forge (latticeRebase k)) == "expRoot"
-- a witness listing an argument not in the input: coordsIn refuses it
def stray (w : RebaseW KI) : RebaseW KI := ⟨(.mul (.cst 7) .x, [1, 0]) :: w.coords, w.basis⟩
#guard ((kOf s1).map fun k => coordsIn (stray (latticeRebase k)) k) == some false

/-! ## A two-generator lattice: e^{(1+ι)x/3}·e^{x/2}·sin(x/2) (built below the parser: input cannot write ι) -/

def X : ExprK KI := .x
def kL : ExprK KI :=
  .mul (.mul (.exp (.mul (.cst ((1 + ιI) / 3)) X)) (.exp (.mul (.cst (1 / 2)) X))) (sinQ ιI (.mul (.cst (1 / 2)) X))
-- the arguments x/2 (real), ±ιx/2, (1 + ι)x/3 span a rank-2 lattice in coordinates (x, ιx) whose basis is not among them
#guard (latticeRebase kL).basis.length == 2
#guard checks (latticeRebase kL) kL
-- the builder refuses the input as it is (expRoot), and builds the rebased one, which the run integrates
#guard (match buildK kL with | .report .. => true | _ => false)
#guard kindQ (runOn PE (rebase (latticeRebase kL) kL)) == "integral"

/-! ## No witness where the builder already takes its bases among the input's exponentials (conservativity) -/

#guard ["sin(x)*sin(2*x)", "exp(x)*sin(x)", "exp(2*x)*exp(x)", "sin(x/2)*cos(x)", "x*sin(x)"].all fun s =>
  ((kOf s).map fun k => (latticeRebase k).coords.isEmpty) == some true

end Risch.Tool.TestAdr76Rebase
