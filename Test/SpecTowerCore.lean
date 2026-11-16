import Risch.Spec.Tower.Core
import Risch.Rational.LogDeriv

/-! # ADR 0036 M2 tests: the polynomial core's trees (`coreG`, `expRounds`, `primRounds`,
`paramPrimX0`)

End-to-end at `ℚ(x)(log x)` and `ℚ(x)(eˣ)` over the level-0 classes, under the library's answers as
a strategy (`σlib`):
- **honest inputs**: each tree evaluates to the library run, and asks the body's questions in the
  body's order (`ld`, `li`, then `primRounds`' `prde`s; `expRounds`' `prde`);
- **refinement** (`paramPrimX0Prog_refines`, `coreGProg_refines`) on the honest and the perturbed
  strategies;
- **near-honest negative controls** (CLAUDE.md items 9b, 12): a forged `ld` answer next to the
  honest one is rejected by the checker and by the tree's own guard; mutant trees that
  ask the round's `prde` with a shifted coefficient differ from the library run;
- **a correct, non-canonical `ld` answer** (`2/x` for `1/x`) is accepted and leaves the result
  unchanged (§13.7, obligation 1: the tree uses `ld`'s `z` only up to a constant factor). -/

namespace Risch.S1.TC

open Risch Risch.S0 Risch.S1 Risch.Run Risch.Exp Risch.Rde Risch.P11b Risch.B1
open scoped Differential

abbrev x0 : Lvl 0 := LvlK.x 0
abbrev u (a : Lvl 0) : Lvl 1 := LvlK.up a
abbrev t1 : Lvl 1 := LvlK.t 0
abbrev B := Tower.base

instance : Differential (Lvl 0) := ⟨B.D⟩

/-- The library's answers at level 0 as a strategy: checked answers, negatives passed through. -/
def σlib : Strategy (levelClass.{0} B) := fun q => match q with
  | .li α η => match (drvs combFam B).li α η with
    | some (.sol b c, _) => some (some (b, c))
    | _ => none
  | .ld α => (ldLib B α).map some
  | .prde g M rhs => (prdeLib B g M rhs).map some
  | _ => none

/-- `σlib` with the `ld` question at `α` answered `a`. -/
def σld (α : Lvl 0) (a : LogDerivAns (Lvl 0)) : Strategy (levelClass.{0} B) := fun q =>
  match q with
  | .ld α' => if α' = α then some (some a) else σlib (.ld α')
  | q => σlib q

def nm (q : LQ 0) : String := match q with
  | .li .. => "li" | .ld .. => "ld" | .prde _ M _ => s!"prde{M}" | _ => "other"

/-! ## `paramPrimX0` at `ℚ(x)(log x)` (`η₀ = 1/x`), `f = 1/x`, `g = 1`: it asks `ld (−1/x)`, then
`li`, then `coreG`'s primitive rounds -/

abbrev η₀ : Lvl 0 := B.D x0 / x0
abbrev f1 : Frac (Lvl 0) := ofL (u (1 / x0))
abbrev g1 : Fin 1 → Frac (Lvl 0) := ![ofL (u 1)]

def tree := paramPrimX0Prog (Q := PLDQ B) (fun {_} => askPrde B) (fun {_} => askLiT B)
  (fun {_} => askLdT B) η₀ f1 g1
def lib := paramPrimX0 η₀ (drvs combFam B).li (logDeriv3 combFam B) (drvs combFam B).param f1 g1
/-- The body with the callbacks built from a strategy (the refinement target). -/
def body (σ : Strategy (levelClass.{0} B)) :=
  paramPrimX0 η₀ (liOf (Q := PLDQ B) B σ) (ldOf B σ) (belowOf B σ) f1 g1

-- honest: answered, equal to the library run, and the body's questions in its order
#guard (lib.map (·.1)).isSome
#guard (tree.eval σlib).map (·.1) == lib.map (·.1)
#guard (tree.path σlib).map nm == ["ld", "li", "prde1", "prde3"]
#guard (tree.eval σlib).map (·.1) == (body σlib).map (·.1)
-- the honest `ld` answer is `yes (1/x)`, checked
#guard ldLib B (-(1 / x0)) == some (.yes (1 / x0))

-- near-honest forgery: `ld (−1/x)` answered `yes x` (nonzero, the wrong log-derivative) is
-- rejected by the checker, and the tree's own guard (`r₁ = z′/z`) returns `none`
#guard LChk B (.ld (-(1 / x0))) (some (.yes x0)) == false
#guard ((tree.eval (σld (-(1 / x0)) (.yes x0))).map (·.1)).isNone
#guard (tree.eval (σld (-(1 / x0)) (.yes x0))).map (·.1) ==
  (body (σld (-(1 / x0)) (.yes x0))).map (·.1)

-- a correct, non-canonical `ld` answer `yes (2/x)` is accepted, and changes nothing
#guard LChk B (.ld (-(1 / x0))) (some (.yes (2 / x0))) == true
#guard (tree.eval (σld (-(1 / x0)) (.yes (2 / x0)))).map (·.1) == lib.map (·.1)

-- (No "skip `ld`" mutant: on inputs with `deg a = 0`, as here, `lcq = z′ + f·z = 0`, so the second
-- `li` gives `m = 0` and `boundPrimX` keeps its default bound; the `ld` answer then cannot change
-- the result, and such a mutant would be a vacuous control (item 12). The forged answer above is
-- the `ld` control: it changes the outcome.)

-- mutant tree: the rounds' `prde` asked with a shifted coefficient differs from the library
def treeShift := paramPrimX0Prog (Q := PLDQ B) (fun {_} g M rhs k => askPrde B (g + 1) M rhs k)
  (fun {_} => askLiT B) (fun {_} => askLdT B) η₀ f1 g1
#guard (treeShift.eval σlib).map (·.1) != lib.map (·.1)

/-! ## `coreG`'s exp rounds at `ℚ(x)(eˣ)` (`η₀ = 1`), LimitedIntegrate of `g = t` -/

def etree := coreGProg (Q := PLDQ B) (fun {_} => askPrde B) .exp (1 : Lvl 0) 0 ![ofL t1]
  (liReduceExp (1 : Lvl 0) ![ofL t1])
def elib := coreG .exp (1 : Lvl 0) (drvs combFam B).param 0 ![ofL t1]
  (liReduceExp (1 : Lvl 0) ![ofL t1])

#guard (elib.map (·.1)).isSome
#guard (etree.eval σlib).map (·.1) == elib.map (·.1)
#guard (etree.path σlib).map nm == ["prde1", "prde2"]
#guard (etree.eval σlib).map (·.1) ==
  (coreG .exp (1 : Lvl 0) (belowOf (Q := PLDQ B) B σlib) 0 ![ofL t1]
    (liReduceExp (1 : Lvl 0) ![ofL t1])).map (·.1)

-- mutant: the round's `prde` with a shifted coefficient differs from the library
def etreeShift := coreGProg (Q := PLDQ B) (fun {_} g M rhs k => askPrde B (g + 1) M rhs k) .exp
  (1 : Lvl 0) 0 ![ofL t1] (liReduceExp (1 : Lvl 0) ![ofL t1])
#guard (etreeShift.eval σlib).map (·.1) != elib.map (·.1)

-- control: the round's `prde` passed through (`none`) makes the core return `none`, as `coreG`
-- does with `below` failing
def σnoPrde : Strategy (levelClass.{0} B) := fun q => match q with
  | .prde .. => none
  | q => σlib q
#guard ((etree.eval σnoPrde).map (·.1)).isNone

/-- The refinement holds for these trees under EVERY strategy (`paramPrimX0Prog_eval`). -/
example (σ : Strategy (levelClass.{0} B)) : tree.eval σ = body σ :=
  paramPrimX0Prog_eval (fun {_} => askPrde B) (fun {_} => askLiT B) (fun {_} => askLdT B)
    (li := liOf B σ) (ld := ldOf B σ) (askPrde_asksBelow B σ) (fun _ _ _ => rfl) (fun _ _ => rfl)
    η₀ f1 g1

end Risch.S1.TC
