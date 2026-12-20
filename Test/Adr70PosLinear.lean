import Tool.Conditions

/-!
# The positivity tests in one pass (`Tool.Conditions`: `posNonneg`)

`alwaysPos` and `nonneg` were mutually recursive: on a sum, `structPos` called `alwaysPos` and `nonneg` on both
summands and `nonneg` called `alwaysPos` again, each with a Sturm count, so the work grew about threefold per summand.
On the trig path's sums in `tan(x/2)` that dominated the run: `sin(2x)^2*cos(x)` took 85 s (all of it in
`Where.nonzeroOf`), `sin(2x)*cos(3x)` 65 s; with `posNonneg` both take 0.1 s.

- **Same values:** the former definitions, copied here verbatim as the reference, agree with `alwaysPos` and `nonneg`
  on every expression of a generated family (atoms, every unary operation on them, and every sum and product of two
  of those).
- **Negative control:** a mutant of `posNonneg` (a sum positive only when both summands are) disagrees with the
  reference on the same family, so the comparison can see a wrong case.
- **Speed:** a sum of 14 positive terms (`1 + x² + x⁴ + …`), exponential for the former definitions, is decided here.
-/

namespace Risch.Tool.PosLinearTest

open Risch Risch.Build Risch.Tool Risch.Tool.RealRoots

mutual
/-- The former `alwaysPos` (verbatim). -/
partial def alwaysPosOld (e : Expr) : Bool :=
  structPosOld e || (match ratFn e with
    | some (p, q) => ratAlwaysPos p q
    | none => false)
/-- The former `structPos` (verbatim). -/
partial def structPosOld (e : Expr) : Bool :=
  match e with
  | .rat q => q > 0
  | .exp _ => true
  | .add a b => (alwaysPosOld a && nonnegOld b) || (nonnegOld a && alwaysPosOld b)
  | .mul a b => (alwaysPosOld a && alwaysPosOld b)
  | .inv a => alwaysPosOld a
  | .zpow a k => alwaysPosOld a || (k % 2 == 0 && match ratFn a with
      | some (p, q) => countReal p == 0 && countReal q == 0 && p ≠ 0
      | none => false)
  | _ => false
/-- The former `nonneg` (verbatim). -/
partial def nonnegOld (e : Expr) : Bool :=
  alwaysPosOld e || match e with
    | .zpow _ k => k % 2 == 0
    | .add a b => nonnegOld a && nonnegOld b
    | .mul a b => nonnegOld a && nonnegOld b
    | .rat q => q ≥ 0
    | _ => false
end

/-- A mutant: a sum is positive only if both summands are (the negative control). -/
partial def posNonnegBad (e : Expr) : Bool × Bool :=
  match e with
  | .add a b =>
    let (pa, na) := posNonnegBad a
    let (pb, nb) := posNonnegBad b
    let pos := pa && pb
    (pos, pos || (na && nb))
  | _ => posNonneg e

def atoms : List Expr :=
  [.x, .rat 2, .rat (-1), .rat 0, .rat (1/3), .exp .x, .log .x, .add .x (.rat 1)]

def unary (e : Expr) : List Expr :=
  [.neg e, .inv e, .zpow e 2, .zpow e 3, .zpow e (-2), .exp e]

def level1 : List Expr := atoms ++ atoms.flatMap unary

def family : List Expr :=
  level1 ++ level1.flatMap fun a => level1.flatMap fun b => [.add a b, .mul a b]

#guard family.length > 5000

-- same values as the former definitions on the whole family
#guard family.all fun e => alwaysPos e == alwaysPosOld e && nonneg e == nonnegOld e

-- the family is not trivial: it has positive, nonnegative-only and neither cases
#guard family.any fun e => alwaysPosOld e
#guard family.any fun e => nonnegOld e && !alwaysPosOld e
#guard family.any fun e => !nonnegOld e

-- negative control: the mutant is caught by the same comparison
#guard family.any fun e => (posNonnegBad e).1 != alwaysPosOld e

-- speed: 1 + x² + x⁴ + … + x²⁶ (14 terms), left-nested
def evenSum (n : ℕ) : Expr :=
  (List.range n).foldl (fun acc k => .add acc (.zpow .x (2 * (k + 1)))) (.rat 1)

#guard alwaysPos (evenSum 13) && nonneg (evenSum 13)
#guard !alwaysPos (.add (evenSum 13) (.rat (-2)))

end Risch.Tool.PosLinearTest
