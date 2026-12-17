import Risch.Build.Expr

/-!
# ADR 0070 U4b: naming the special function of a not-elementary integral (§14.5)

When an integrand is proved not elementary and has one of four shapes, the tool names the special function its
antiderivative is usually written with. It gives the **name only, no formula** (the lead, 2026-12-16). Each shape's
underlying formula is checked numerically, with a wrong-formula control, by `scripts/check_special_names.py`:

* `c·xᵐ·e^(a·xⁿ)`, `m ≥ 0`, `n ≥ 2`: `erf` (n = 2, a < 0), `erfi` (n = 2, a > 0), otherwise the incomplete gamma
  function;
* `c·e^(a·x + b)/(x + d)` (`a ≠ 0`): the exponential integral `Ei`;
* `c/log(x)`: the logarithmic integral `li`;
* `c·e^(e^x)`: `Ei` at `e^x`.

Untrusted display code: it only adds a note to an answer whose verdict a theorem already proves. A shape outside
the list gets no note.
-/

namespace Risch.Tool.Special

open Risch.Build

/-- Polynomials in `x` as coefficient lists, lowest degree first. -/
abbrev P := List ℚ

def padd : P → P → P
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: padd p q

def pscale (c : ℚ) (p : P) : P := p.map (c * ·)

def pmul : P → P → P
  | [], _ => []
  | a :: p, q => padd (pscale a q) (0 :: pmul p q)

def ppow (p : P) : ℕ → P
  | 0 => [1]
  | n + 1 => pmul p (ppow p n)

/-- Drop trailing zero coefficients. -/
def trim (p : P) : P := (p.reverse.dropWhile (· == 0)).reverse

/-- A polynomial in `x`, if `e` is one (non-negative powers only). -/
def polyOf : Expr → Option P
  | .x => some [0, 1]
  | .rat q => some [q]
  | .add a b => do pure (padd (← polyOf a) (← polyOf b))
  | .mul a b => do pure (pmul (← polyOf a) (← polyOf b))
  | .neg a => do pure (pscale (-1) (← polyOf a))
  | .zpow a k => if 0 ≤ k then do pure (ppow (← polyOf a) k.toNat) else none
  | _ => none

/-- `c·xⁿ` with `c ≠ 0`: `(c, n)`. -/
def monomial (p : P) : Option (ℚ × ℕ) :=
  match (trim p).zipIdx.filter (·.1 != 0) with
  | [(c, n)] => some (c, n)
  | _ => none

/-- Degree exactly 1: `(a, b)` for `a·x + b`. -/
def linear (p : P) : Option (ℚ × ℚ) :=
  match trim p with
  | [b, a] => if a != 0 then some (a, b) else none
  | _ => none

/-- The factors of a product, each with an integer exponent; numeric factors are dropped (a nonzero constant
factor does not change the special function). -/
def factors : Expr → List (Expr × Int)
  | .mul a b => factors a ++ factors b
  | .neg a => factors a
  | .inv a => (factors a).map fun (f, k) => (f, -k)
  | .zpow a k => (factors a).map fun (f, j) => (f, j * k)
  | .rat _ => []
  | e => [(e, 1)]

/-- The special function's name, for the four shapes above. -/
def name? (e : Expr) : Option String :=
  let fs := factors e
  let isExp : Expr × Int → Bool := fun | (.exp _, _) => true | _ => false
  let exps := fs.filter isExp
  let rest := fs.filter (!isExp ·)
  -- `e^(e^x)`
  if fs == [(.exp (.exp .x), 1)] then some "the exponential integral Ei, taken at e^x" else
  -- `1/log(x)`
  if fs == [(.log .x, -1)] then some "the logarithmic integral li" else
  match exps with
  | [(.exp arg, k)] =>
    match polyOf arg with
    | none => none
    | some p =>
      let p := pscale k p
      -- the `x`-power: every other factor is `x` itself
      let xpow : Option Int := rest.foldl (fun acc (f, j) => do
        let a ← acc; if f == .x then pure (a + j) else none) (some 0)
      if (linear p).isSome then
        -- `e^(a·x + b)` over one linear factor
        match rest with
        | [(f, -1)] => if ((polyOf f).bind linear).isSome then some "the exponential integral Ei" else none
        | _ => none
      else
        match xpow, monomial p with
        | some m, some (c, n) =>
          if 0 ≤ m && 2 ≤ n then
            if n == 2 then some (if c < 0 then "the error function erf" else "the imaginary error function erfi")
            else some "the incomplete gamma function"
          else none
        | _, _ => none
  | _ => none

end Risch.Tool.Special
