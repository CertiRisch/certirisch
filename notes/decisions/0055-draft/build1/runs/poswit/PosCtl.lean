import Risch.TB.Interface

/-! # ADR 0055 (draft v5): tests, review prefix (Appendix B) -/

namespace Risch.TB.Tests

open Risch Risch.TB Risch.FF Risch.M2I Risch.S2 Risch.PF

/-- **(v3, H4)** The compiled representative, outside `Risch/` (the tests' own; the statements hold
for every representative). -/
instance {n : ℕ} : Inhabited (FQpair n) := ⟨FQpair.zero⟩
unsafe def repTU {n : ℕ} (x : FQ n) : FQpair n := Quot.unquot x
@[implemented_by repTU] opaque repTO {n : ℕ} (x : FQ n) : FQpair n
def repT : FQRep := fun x => repTO x
abbrev K0 := FQ 0
abbrev E := ExprK K0
def X : E := .x
def q (r : ℚ) : E := .cst (r : K0)
def pc : E := .cst (FQ.fvar 0 0)
/-- (ADR 0055 stage 2 design, measurement only) A product decomposition: a constant and atoms with
integer exponents (through `mul`, `inv`, `zpow`, `neg`, `cst`). -/
def flatP {K : Type} [Field K] [DecidableEq K] : ExprK K → K × List (ExprK K × ℤ)
  | .cst c => (c, [])
  | .mul a b => let r := flatP a; let t := flatP b; (r.1 * t.1, r.2 ++ t.2)
  | .inv a => let r := flatP a; (r.1⁻¹, r.2.map fun tk => (tk.1, -tk.2))
  | .zpow a k => let r := flatP a; (r.1 ^ k, r.2.map fun tk => (tk.1, tk.2 * k))
  | .neg a => let r := flatP a; (-r.1, r.2)
  | e => (1, [(e, 1)])

def netExp {K : Type} [Field K] [DecidableEq K] (l : List (ExprK K × ℤ)) : List (ExprK K × ℤ) :=
  let ats := (l.map (·.1)).eraseDups
  (ats.map fun a => (a, (l.filter (·.1 == a)).foldl (fun s t => s + t.2) 0)).filter (·.2 != 0)

def posRatQ (rep : FQRep) {k : ℕ} (q : FQ k) : Bool :=
  match FQOps.rep? rep q with
  | some r => match r.n.val, r.d.val with
    | .c a, .c d => d != 0 && a / d > 0
    | _, _ => false
  | none => false

/-- A `log` subterm whose argument is `b₀ⁿ · q · Π aⱼ^{kⱼ}`, `n` odd, `q` a positive rational, each
`aⱼ` an `exp` subterm or a `log` subterm's argument. -/
def posWit (rep : FQRep) {k : ℕ} (e : ExprK (FQ k)) (b₀ : FQ k) : Option (ℕ × ℤ) :=
  let subs := e.subterms
  let posAtoms := subs.filterMap fun s => match s with | .exp _ => some s | .log a => some a | _ => none
  if b₀ == 0 then none else
  (List.range subs.length).findSome? fun p => match subs.getD p .x with
    | .log a =>
      let r := flatP a
      if (netExp r.2).all fun t => posAtoms.contains t.1 then
        ([1, -1, 3, -3, 5, -5, 7, -7] : List ℤ).findSome? fun n =>
          if posRatQ rep (r.1 / b₀ ^ n) then some (p, n) else none
      else none
    | _ => none

-- honest: log 2 with b = 2; log(2·eˣ) with b = 2 (n = 1); log(c·eˣ), c a parameter, b = c;
-- log(c³·x) with log x a subterm, b = c (n = 3); log(1/c) with b = c (n = −1)
#guard (posWit repT (.log (q 2)) 2).isSome
#guard (posWit repT (.log (.mul (q 2) (.exp X))) 2).isSome
#guard (posWit repT (.log (.mul pc (.exp X))) (FQ.fvar 0 0)).isSome
#guard (posWit repT (.add (.log X) (.log (.mul (.zpow pc 3) X))) (FQ.fvar 0 0) |>.map (·.2)) == some 3
#guard (posWit repT (.log (.inv pc)) (FQ.fvar 0 0) |>.map (·.2)) == some (-1)
-- negative: b = −2 for log 2; log(−2·eˣ) with b = 2; log(2·x) without log x (x's sign unknown);
-- log(c²) with b = c (even only); b = c with no log subterm at all; b = 0
#guard (posWit repT (.log (q 2)) (-2)).isNone
#guard (posWit repT (.log (.mul (q (-2)) (.exp X))) 2).isNone
#guard (posWit repT (.log (.mul (q 2) X)) 2).isNone
#guard (posWit repT (.log (.zpow pc 2)) (FQ.fvar 0 0)).isNone
#guard (posWit repT (.exp (.mul pc X)) (FQ.fvar 0 0)).isNone
#guard (posWit repT (.log (q 2)) 0).isNone
#guard (posWit repT (.log (.neg (.mul pc (.exp X)))) (FQ.fvar 0 0)).isNone
end Risch.TB.Tests
