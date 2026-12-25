import Tool.Answer
import Tool.Syntax
import Risch.S2b.CompleteOn
import Risch.TB.Instance
import Risch.FF.Canon

/-!
# ADR 0070 U5: parametric input (D1, lowering; D3, printing over `ℚ(params)`)

Untrusted tool code (ADR 0070 §2). The verdict is the library's parametric run `runE (towerBuilderFQ k) repCanon true`
(ADR 0051, C-S9 `integrateE_sound`); this file only reads the input into it and prints its answer.

**D1. Lowering** (§8.2). The input's symbolic constants, in order of first appearance, become the parameters
`c₀, …, c_k` of `FQ k = ℚ(c₀, …, c_k)` (`FQ.fvar k i`). A symbolic power `u^b` is `exp(b·log u)` with the obligation
`u > 0` (as U1's rational powers). **Normalization**, each an identity of functions wherever both sides are defined,
with the obligations kept: `exp(u)·exp(v) = exp(u + v)`, `exp(u)^k = exp(k·u)`, `exp(b·log u)·exp(c·log u) =
exp((b + c)·log u)`.

**D3. Printing.** An `FQ k` element prints with the parameters' names (`ParamNames`), as a quotient of sums of
monomials (`1/a`, `a + b`, `1/(n + 1)`). Tower elements are converted to U1's `Expr` with each coefficient that
involves a parameter replaced by a **marker** (a rational no answer contains), printed by U1's printer, and the
markers then replaced by the coefficients' text (in parentheses when compound). Coefficients without parameters stay
ordinary rationals.
-/

namespace Risch.Tool.Param

open Risch Risch.Build Risch.FF Risch.M2I

/-! ## `SP` and `FQ k` as text -/

/-- The monomials of a sparse polynomial: `(coefficient, [(variable, exponent)])`, exponents positive. -/
partial def spMonos : SP → List (ℤ × List (ℕ × ℕ))
  | .c a => if a == 0 then [] else [(a, [])]
  | .p v ts => ts.flatMap fun (e, a) =>
      (spMonos a).map fun (c, m) => (c, if e == 0 then m else (v, e) :: m)

/-- Conventional order: higher total degree first, then by the variables' order. -/
def monoKey (m : List (ℕ × ℕ)) : ℕ × List (ℕ × ℕ) :=
  ((m.map (·.2)).foldl (· + ·) 0, (m.toArray.qsort (fun a b => a.1 < b.1)).toList)

def sortedMonos (p : SP) : List (ℤ × List (ℕ × ℕ)) :=
  ((spMonos p).toArray.qsort fun a b =>
    let ka := monoKey a.2
    let kb := monoKey b.2
    ka.1 > kb.1 || (ka.1 == kb.1 && decide (ka.2.map (·.1) < kb.2.map (·.1)))).toList

/-- The parameters' names, by index. -/
abbrev ParamNames := Array String

def monoText (ns : ParamNames) (c : ℕ) (m : List (ℕ × ℕ)) : String :=
  let vars := (m.toArray.qsort (fun a b => a.1 < b.1)).toList.map fun (v, e) =>
    let n := ns[v]?.getD s!"c{v}"
    if e == 1 then n else s!"{n}^{e}"
  match vars with
  | [] => toString c
  | _ => (if c == 1 then "" else s!"{c}*") ++ "*".intercalate vars

/-- A polynomial in the parameters as text (`a + b`, `n + 1`, `-a`). -/
def spText (ns : ParamNames) (p : SP) : String :=
  match sortedMonos p with
  | [] => "0"
  | (c, m) :: rest =>
    let first := (if c < 0 then "-" else "") ++ monoText ns c.natAbs m
    rest.foldl (fun acc (c, m) => acc ++ (if c < 0 then " - " else " + ") ++ monoText ns c.natAbs m) first

/-- Monomials (already in order) as text. -/
def monosText (ns : ParamNames) (ms : List (ℤ × List (ℕ × ℕ))) : String :=
  match ms with
  | [] => "0"
  | (c, m) :: rest =>
    let first := (if c < 0 then "-" else "") ++ monoText ns c.natAbs m
    rest.foldl (fun acc (c, m) => acc ++ (if c < 0 then " - " else " + ") ++ monoText ns c.natAbs m) first

/-- Whether a polynomial prints as one factor (a name, a power, a product of them, or a nonnegative integer). -/
def spAtomic (p : SP) : Bool :=
  match sortedMonos p with
  | [(c, [])] => 0 ≤ c
  | [(1, _)] => true
  | _ => false

/-- Printable after `/` without parentheses: a nonnegative constant, or one factor with coefficient 1 (`c`, `c^6`).
A product of several factors needs them: `x/(b*c^6)`, not `x/b*c^6`, which reads as `(x/b)·c^6` (analytic,
2026-12-24: 14 of the parametric answers the numerical check refused were misprinted this way). -/
def spAtomicDen (p : SP) : Bool :=
  match sortedMonos p with
  | [(c, [])] => 0 ≤ c
  | [(1, [_])] => true
  | _ => false

/-- The sign of the leading monomial's coefficient (`true`: negative). -/
def spNeg (p : SP) : Bool :=
  match sortedMonos p with
  | (c, _) :: _ => c < 0
  | [] => false

/-- The canonical representative's numerator and denominator. -/
def fqND {k : ℕ} (x : FQ k) : SP × SP := let r := repCanon x; (r.n.val, r.d.val)

/-- A constant (no parameter), as a rational. -/
def fqRat? {k : ℕ} (x : FQ k) : Option ℚ :=
  match fqND x with
  | (.c n, .c d) => if d == 0 then none else some ((n : ℚ) / d)
  | _ => none

/-- `(negative?, |x| as text, compound?)` for a nonzero `x`, the sign normalized to a positive denominator and a
positive leading numerator coefficient. -/
def fqParts {k : ℕ} (ns : ParamNames) (x : FQ k) : Bool × String × Bool :=
  let (n, d) := fqND x
  let neg := spNeg n != spNeg d
  let n' := if spNeg n then SP.neg n else n
  let d' := if spNeg d then SP.neg d else d
  let paren (p : SP) : String := if spAtomic p then spText ns p else s!"({spText ns p})"
  let parenD (p : SP) : String := if spAtomicDen p then spText ns p else s!"({spText ns p})"
  match d' with
  | .c 1 => (neg, spText ns n', !spAtomic n')
  | _ =>
    if (match n' with | .c 1 => true | _ => false) then (neg, s!"1/{parenD d'}", true)
    else (neg, s!"{paren n'}/{parenD d'}", true)

/-- `x` as text (with its sign). -/
def fqText {k : ℕ} (ns : ParamNames) (x : FQ k) : String :=
  let (neg, t, _) := fqParts ns x
  (if neg then "-" else "") ++ t

/-! ## Markers: tower elements to U1's `Expr` -/

/-- The marker for the `j`-th parametric coefficient: `(10⁶ + j)/999983` (999983 is prime, so it is in lowest terms
and printed exactly so; no answer's own coefficient is this). -/
def marker (j : ℕ) : ℚ := ((1000000 + j : ℕ) : ℚ) / 999983

def markerText (j : ℕ) : String := s!"{1000000 + j}/999983"

/-- What printing collects: the markers' texts (index `j` is marker `j`: `(text, compound?)`), and the denominators
of every parametric coefficient met (D5: their zeros are the excluded values). -/
structure Marks where
  texts : Array (String × Bool) := #[]
  dens : List SP := []
  /-- each marker's value, as the numerator and denominator shown (a division marker: its divisor's) -/
  nds : Array (SP × SP) := #[]

abbrev MarkM := StateM Marks

/-- A coefficient as `(negative?, |c| as Expr)`: a rational, or a marker for a parametric one. -/
def coefM {k : ℕ} (ns : ParamNames) (c : FQ k) : MarkM (Option (Bool × Expr)) := do
  if c = 0 then return none
  match fqRat? c with
  | some q => return ratCoef q
  | none =>
    -- `1/D` (and `-1/D`) is a division by `D` in the display: `exp(a·x)/a`, not `(1/a)·exp(a·x)`
    let (n0, d0) := fqND c
    let unitNum := match n0 with | .c 1 | .c (-1) => true | _ => false
    let (neg, t, comp) := if unitNum then
        let (dn, dt, dc) := fqParts ns (1 / c)
        (dn, dt, dc)
      else fqParts ns c
    let st ← get
    let j := match st.texts.findIdx? (·.1 == t) with
      | some j => j
      | none => st.texts.size
    let d := (fqND c).2
    let dens := if spText ns d ∈ st.dens.map (spText ns) then st.dens else st.dens ++ [d]
    let nd := if unitNum then fqND (1 / c) else fqND c
    set ({ texts := if j == st.texts.size then st.texts.push (t, comp) else st.texts, dens := dens,
           nds := if j == st.nds.size then st.nds.push nd else st.nds } : Marks)
    let _ := d0
    return some (neg, if unitNum then .inv (.rat (marker j)) else .rat (marker j))

/-- `polyE` with a stateful coefficient printer. -/
def polyEM {K : Type} [Field K] [DecidableEq K] (coef : K → MarkM (Option (Bool × Expr))) (v : Expr) (p : Poly K) :
    MarkM Expr := do
  let mut ts : List (Bool × Expr) := []
  for k in (List.range (p.natDegree + 1)).reverse do
    if let some (n, c) ← coef (p.coeff k) then ts := ts ++ [(n, monoE c k v)]
  return sumE ts

def fracEM {K : Type} [Field K] [DecidableEq K] (coef : K → MarkM (Option (Bool × Expr))) (v : Expr) (f : Frac K) :
    MarkM Expr := do
  let num ← polyEM coef v f.1.num
  if f.1.den = 1 then return num
  return .mul num (.inv (← polyEM coef v f.1.den))

/-- **An element of level `n` over `FQ k`**, with the generators `gens`. -/
def toExprM {k : ℕ} (ns : ParamNames) : (n : ℕ) → Array Expr → LvlK (FQ k) n → MarkM Expr
  | 0, _, a => fracEM (coefM ns) .x (show Frac (FQ k) from a)
  | n + 1, g, a =>
    fracEM (fun c => do return exprCoef (← toExprM ns n g c)) (g[n]?.getD .x) (show Frac (LvlK (FQ k) n) from a)

/-- The generators of a tower over `FQ k`, each written in `x`. -/
def gensOfM {k : ℕ} (ns : ParamNames) : {n : ℕ} → TowerK (FQ k) n → MarkM (Array Expr)
  | 0, .base => return #[]
  | n + 1, .snoc T (.exp b) => do let g ← gensOfM ns T; return g.push (.exp (← toExprM ns n g b))
  | n + 1, .snoc T (.log u _) => do let g ← gensOfM ns T; return g.push (.log (← toExprM ns n g u))

/-- Replace the markers in a printed text by the coefficients: a parenthesized marker (a factor, an exponent) by the
text, in parentheses when compound; a bare one by the text. Highest index first, so no marker's text is a prefix of
another's. -/
def unmark (tbl : Array (String × Bool)) (s : String) : String := Id.run do
  let mut out := s
  for j in (List.range tbl.size).reverse do
    let (t, comp) := tbl[j]!
    -- after a function name (`inv(…)` in the exact form) the parentheses are the call's: always kept (before the round
    -- trip caught it, `inv(a)` became `inva`)
    -- right after `/` (a divisor) the text is parenthesized unless it is one factor (`c`, `c^6`, `3`):
    -- `log|x + a/b|/(b*c^6)`, not `…/b*c^6`, which reads as `(…/b)·c^6` (analytic, 2026-12-24: 14 parametric answers
    -- were refused by the numerical check for this)
    let single := t.all fun ch => ch.isAlphanum || ch == '^' || ch == '_'
    -- right after `^` (an exponent) the text is bracketed unless it is a single unsigned number or a single letter (the
    -- lead's one display rule, 2026-12-24: `x^(n^2)`, never `x^n^2`, shown `x^n²`)
    let plainExp := (!t.isEmpty && t.all Char.isDigit) || (t.length == 1 && t.all Char.isAlpha)
    let parts := out.splitOn s!"({markerText j})"
    out := match parts with
      | [] => out
      | p0 :: rest => rest.foldl (fun acc p =>
          let call := match acc.back? with | some c => c.isAlpha | none => false
          let div := acc.back? == some '/'
          let pow := acc.back? == some '^'
          acc ++ (if call || comp || (div && !single) || (pow && !plainExp) then s!"({t})" else t) ++ p) p0
    out := match out.splitOn (markerText j) with
      | [] => out
      | p0 :: rest => rest.foldl (fun acc p =>
          let div := acc.back? == some '/'
          let pow := acc.back? == some '^'
          acc ++ (if (div && !single) || (pow && !plainExp) then s!"({t})" else t) ++ p) p0
  return out

/-- A marker for the value `n/d` (both as shown), added if new. -/
def markND (ns : ParamNames) (n d : SP) : MarkM Expr := do
  let neg := spNeg n != spNeg d
  let n' := if spNeg n then SP.neg n else n
  let d' := if spNeg d then SP.neg d else d
  let paren (p : SP) : String := if spAtomic p then spText ns p else s!"({spText ns p})"
  let parenD (p : SP) : String := if spAtomicDen p then spText ns p else s!"({spText ns p})"
  let (t, comp) : String × Bool := match d' with
    | .c 1 => (spText ns n', !spAtomic n')
    | _ => (s!"{paren n'}/{parenD d'}", true)
  let st ← get
  let j := match st.texts.findIdx? (·.1 == t) with
    | some j => j
    | none => st.texts.size
  if j == st.texts.size then set ({ st with texts := st.texts.push (t, comp), nds := st.nds.push (n', d') } : Marks)
  return if neg then .neg (.rat (marker j)) else .rat (marker j)

/-- The marker index of a rational, if it is one. -/
def markerIdx? (q : ℚ) : Option ℕ :=
  if q.den == 999983 && q.num ≥ 1000000 && q.num < 2000000 then some (q.num.toNat - 1000000) else none

/-- **Display: `x·x^m = x^(m+1)`** (`x^n`'s answer `x^(n+1)/(n+1)`): a product of `x` (possibly after a coefficient)
and `exp(m·log x)` with `m` a marker becomes one power, `m + 1` computed exactly from the marker's value. -/
partial def mergeXPow (ns : ParamNames) : Expr → MarkM Expr
  | .mul a b => do
    let a ← mergeXPow ns a
    let b ← mergeXPow ns b
    let st ← get
    let bump (q : ℚ) : MarkM (Option Expr) := do
      match markerIdx? q with
      | some j =>
        match st.nds[j]? with
        | some (n, d) => return some (.exp (.mul (← markND ns (SP.add n d) d) (.log .x)))
        | none => return none
      | none => return none
    match a, b with
    | .x, .exp (.mul (.rat q) (.log .x)) =>
      return (← bump q).getD (.mul a b)
    | .mul c .x, .exp (.mul (.rat q) (.log .x)) =>
      match ← bump q with
      | some p => return .mul c p
      | none => return .mul a b
    | _, _ => return .mul a b
  | .add a b => return .add (← mergeXPow ns a) (← mergeXPow ns b)
  | .neg a => return .neg (← mergeXPow ns a)
  | e => return e

/-! ## Values: evaluation, substitution (D5, D7) -/

/-- `p` at the parameter values `vs` (`vs[i]` for `cᵢ`). -/
partial def spEval (vs : Array ℚ) : SP → ℚ
  | .c a => a
  | .p v ts => ts.foldl (fun acc (e, a) => acc + (vs[v]?.getD 0) ^ e * spEval vs a) 0

/-- `x` at the parameter values, if its denominator is nonzero there. -/
def fqEval {k : ℕ} (vs : Array ℚ) (x : FQ k) : Option ℚ :=
  let (n, d) := fqND x
  let dv := spEval vs d
  if dv = 0 then none else some (spEval vs n / dv)

/-- A rational as input syntax. -/
def ratSrc (q : ℚ) : Src :=
  let a : Src := if q.den = 1 then .num (toString q.num.natAbs) else .div (.num (toString q.num.natAbs)) (.num (toString q.den))
  .paren (if q < 0 then .neg a else a)

/-- The input with each parameter replaced by its value. -/
partial def substSrc (vals : List (String × ℚ)) : Src → Src
  | .ident n => match vals.lookup n with | some q => ratSrc q | none => .ident n
  | .num t => .num t
  | .add a b => .add (substSrc vals a) (substSrc vals b)
  | .sub a b => .sub (substSrc vals a) (substSrc vals b)
  | .mul a b => .mul (substSrc vals a) (substSrc vals b)
  | .div a b => .div (substSrc vals a) (substSrc vals b)
  | .neg a => .neg (substSrc vals a)
  | .pow a b => .pow (substSrc vals a) (substSrc vals b)
  | .app f a => .app f (substSrc vals a)
  | .paren a => .paren (substSrc vals a)
  | .call f a => .call f (substSrc vals a)

/-- A printed formula with each parameter's name replaced, as a whole word only, by its value in parentheses (so
`a` inside `arctan` is untouched). -/
def substText (vals : List (String × ℚ)) (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let isW (c : Char) : Bool := c.isAlphanum || c == '_'
  let mut out := ""
  let mut i := 0
  while i < cs.size do
    if isW cs[i]! && (i == 0 || !isW cs[i-1]!) then
      let mut j := i
      while j < cs.size && isW cs[j]! do j := j + 1
      let w := String.ofList (cs.extract i j).toList
      out := out ++ (match vals.lookup w with
        | some q => s!"({if q.den = 1 then toString q.num else s!"{q.num}/{q.den}"})"
        | none => w)
      i := j
    else
      out := out.push cs[i]!
      i := i + 1
  return out

/-! ## D7 for the sum-over-roots form: complex numbers and polynomial roots, numerically -/

/-- A complex number in floating point (the check is numerical; nothing here is trusted). -/
structure CF where
  re : Float
  im : Float
  deriving Inhabited

namespace CF
def ofF (a : Float) : CF := ⟨a, 0⟩
def add (a b : CF) : CF := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : CF) : CF := ⟨a.re - b.re, a.im - b.im⟩
def mul (a b : CF) : CF := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def div (a b : CF) : CF :=
  let d := b.re * b.re + b.im * b.im
  ⟨(a.re * b.re + a.im * b.im) / d, (a.im * b.re - a.re * b.im) / d⟩
def abs (a : CF) : Float := Float.sqrt (a.re * a.re + a.im * a.im)
/-- The principal logarithm. -/
def log (a : CF) : CF := ⟨Float.log a.abs, Float.atan2 a.im a.re⟩
def finite (a : CF) : Bool := a.re.isFinite && a.im.isFinite
end CF

/-- The roots of a polynomial with real coefficients (`cs[i]` the coefficient of `zⁱ`, the leading one nonzero), by
Durand–Kerner: enough for the numerical check of a printed sum over the roots. -/
def rootsCF (cs : Array Float) : Array CF := Id.run do
  let n := cs.size - 1
  if n == 0 then return #[]
  let lead := cs[n]!
  let monic := cs.map (· / lead)
  let ev (z : CF) : CF := (List.range (n + 1)).reverse.foldl (fun acc i => CF.add (CF.mul acc z) (CF.ofF monic[i]!)) (CF.ofF 0)
  let mut zs : Array CF := (Array.range n).map fun i =>
    -- (0.4 + 0.9i)^i, the usual start
    (List.range i).foldl (fun acc _ => CF.mul acc ⟨0.4, 0.9⟩) (CF.ofF 1)
  for _ in [0:500] do
    let mut next := zs
    for i in [0:n] do
      let mut den := CF.ofF 1
      for j in [0:n] do
        if j != i then den := CF.mul den (CF.sub zs[i]! zs[j]!)
      next := next.set! i (CF.sub zs[i]! (CF.div (ev zs[i]!) den))
    zs := next
  return zs

/-- Whether an `Expr` contains a marker (a coefficient with parameters): such an expression's sign or positivity can't
be read from its markers' values. -/
partial def hasMarker : Expr → Bool
  | .rat q => q.den == 999983
  | .x => false
  | .add a b | .mul a b => hasMarker a || hasMarker b
  | .neg a | .inv a | .zpow a _ | .exp a | .log a => hasMarker a

/-- A lowered parametric expression as U1's `Expr`, coefficients marked (for printing obligations). -/
def exprOfK {k : ℕ} (ns : ParamNames) : ExprK (FQ k) → MarkM Expr
  | .x => return .x
  | .cst c => do
    match ← coefM ns c with
    | some (true, a) => return .neg a
    | some (false, a) => return a
    | none => return .rat 0
  | .add a b => return .add (← exprOfK ns a) (← exprOfK ns b)
  | .mul a b => return .mul (← exprOfK ns a) (← exprOfK ns b)
  | .neg a => return .neg (← exprOfK ns a)
  | .inv a => return .inv (← exprOfK ns a)
  | .zpow a n => return .zpow (← exprOfK ns a) n
  | .exp a => return .exp (← exprOfK ns a)
  | .log a => return .log (← exprOfK ns a)

/-- A polynomial in the one parameter `c₀` as a polynomial over `ℚ` (D5, one parameter). -/
def spPoly1 (p : SP) : Poly ℚ :=
  (spMonos p).foldl (fun acc (c, m) =>
    let e := (m.map (·.2)).foldl (· + ·) 0
    acc + CompPoly.CPolynomial.C (c : ℚ) * CompPoly.CPolynomial.X ^ e) 0

/-- **D5: the integrand's own undefined values** (the lead's control: reported, not re-run). The constant factors
of every inverse's, negative power's and log's argument, at their rational roots in one parameter: `1/(a·x)` and
`log(a·x)` at `a = 0`. -/
partial def undefVals {k : ℕ} (e : ExprK (FQ k)) : List (ℕ × ℚ) :=
  let rec factors : ExprK (FQ k) → List (FQ k)
    | .mul a b => factors a ++ factors b
    | .neg a => factors a
    | .cst c => [c]
    | _ => []
  let fromArg (a : ExprK (FQ k)) : List (ℕ × ℚ) :=
    (factors a).flatMap fun c =>
      let n := (fqND c).1
      match ((spMonos n).flatMap fun (_, m) => m.map (·.1)).eraseDups with
      | [i] => (Risch.Poly.fastRationalRoots (spPoly1 n)).map (i, ·)
      | _ => []
  let here : List (ℕ × ℚ) := match e with
    | .inv a | .log a => fromArg a
    | .zpow a k => if k < 0 then fromArg a else []
    | _ => []
  let sub : List (ℕ × ℚ) := match e with
    | .add a b | .mul a b => undefVals a ++ undefVals b
    | .neg a | .inv a | .exp a | .log a | .zpow a _ => undefVals a
    | _ => []
  (here ++ sub).eraseDups

/-! ## D1: lowering into `ExprK (FQ k)` -/

/-- A lowered parametric input: the expression and the positivity obligations (`u > 0` for each symbolic or
rational power `u^b`). -/
structure LoweredP (k : ℕ) where
  expr : ExprK (FQ k)
  obligations : List (ExprK (FQ k)) := []

/-- `exp(b·log u)`. -/
def powE {k : ℕ} (u b : ExprK (FQ k)) : ExprK (FQ k) := .exp (.mul b (.log u))

/-- A numeric or symbolic exponent `c` of `u^c`: an integer stays a `zpow`; anything else is `exp(c·log u)` with the
obligation `u`. -/
def powP {k : ℕ} (u : ExprK (FQ k)) (c : ExprK (FQ k)) : LoweredP k :=
  -- the one rule for powers (`Syntax.powRead`), shared with the read-back of the shown text
  match powRead (match c with | .cst q => fqRat? q | _ => none) with
  | .int n => ⟨.zpow u n, []⟩
  | .rat _ | .expLog => ⟨powE u c, [u]⟩

/-- The hyperbolic functions through `exp` (as U1 reads them). -/
def hypP {k : ℕ} (g : String) (u : ExprK (FQ k)) : Option (ExprK (FQ k)) :=
  let ep := ExprK.exp u
  let em := ExprK.exp (.neg u)
  let half : ExprK (FQ k) := .cst ((1 : FQ k) / 2)
  match g with
  | "sinh" => some (.mul half (.add ep (.neg em)))
  | "cosh" => some (.mul half (.add ep em))
  | "tanh" => some (.mul (.add ep (.neg em)) (.inv (.add ep em)))
  | "coth" => some (.mul (.add ep em) (.inv (.add ep (.neg em))))
  | "sech" => some (.mul (.cst 2) (.inv (.add ep em)))
  | "csch" => some (.mul (.cst 2) (.inv (.add ep (.neg em))))
  | _ => none

/-- **D1 normalization** (§8.2): merge exponentials and powers of the same base. -/
partial def normalize {k : ℕ} : ExprK (FQ k) → ExprK (FQ k)
  | .mul a b =>
    match normalize a, normalize b with
    -- exp(b·log u)·exp(c·log u) = exp((b + c)·log u)
    | .exp (.mul b₁ (.log u₁)), .exp (.mul b₂ (.log u₂)) =>
      if u₁ = u₂ then .exp (.mul (.add b₁ b₂) (.log u₁)) else .mul (.exp (.mul b₁ (.log u₁))) (.exp (.mul b₂ (.log u₂)))
    -- exp(u)·exp(v) = exp(u + v)
    | .exp u, .exp v => .exp (.add u v)
    | a', b' => .mul a' b'
  -- exp(u)^k = exp(k·u)
  | .zpow a n =>
    match normalize a with
    | .exp u => .exp (.mul (.cst (n : FQ k)) u)
    | a' => .zpow a' n
  | .add a b => .add (normalize a) (normalize b)
  | .neg a => .neg (normalize a)
  | .inv a => .inv (normalize a)
  | .exp a => .exp (normalize a)
  | .log a => .log (normalize a)
  | e => e

/-- **D1.** Lower a parsed input with the variable `v` and the parameters `ps` (`ps[i]` is `cᵢ`). -/
partial def lowerP {k : ℕ} (v : String) (ps : List String) (s : Src) : Except Unsupported (LoweredP k) := do
  if let some q := lit? s then return ⟨.cst (q : FQ k), []⟩
  match s with
  | .num t => throw (.other s!"'{t}' is not a number this tool can read (use integers, fractions or short decimals).")
  | .ident n =>
    if n = v then return ⟨.x, []⟩
    else if n = "e" then return ⟨.exp (.cst 1), []⟩
    else if n = "i" then throw .imag
    else if n = "pi" || n = "π" then throw .pi
    else match ps.idxOf? n with
      | some i => if h : i < k + 1 then return ⟨.cst (FQ.fvar k ⟨i, h⟩), []⟩ else throw (.param n)
      | none => throw (.param n)
  | .paren a => lowerP v ps a
  | .call n a => throw (.notFunction n (srcText a))
  | .add a b => do
      let a ← lowerP v ps a; let b ← lowerP v ps b
      return ⟨.add a.expr b.expr, a.obligations ++ b.obligations⟩
  | .sub a b => do
      let a ← lowerP v ps a; let b ← lowerP v ps b
      return ⟨.add a.expr (.neg b.expr), a.obligations ++ b.obligations⟩
  | .mul a b => do
      let a ← lowerP v ps a; let b ← lowerP v ps b
      return ⟨.mul a.expr b.expr, a.obligations ++ b.obligations⟩
  | .div a b => do
      let a ← lowerP v ps a; let b ← lowerP v ps b
      return ⟨.mul a.expr (.inv b.expr), a.obligations ++ b.obligations⟩
  | .neg a => do let a ← lowerP v ps a; return ⟨.neg a.expr, a.obligations⟩
  | .pow (.ident "e") b => do let b ← lowerP v ps b; return ⟨.exp b.expr, b.obligations⟩
  | .pow a b => do
      let a ← lowerP v ps a
      let b ← lowerP v ps b
      let r := powP a.expr b.expr
      return ⟨r.expr, a.obligations ++ b.obligations ++ r.obligations⟩
  | .app f a =>
    if f ∈ trigNames || f ∈ arcNames then throw (.trig f) else
    if notYetInput? f then throw (.notYetInput f) else
    let a ← lowerP v ps a
    match f with
    | "exp" => return ⟨.exp a.expr, a.obligations⟩
    | "log" | "ln" => return ⟨.log a.expr, a.obligations⟩
    | "inv" => return ⟨.inv a.expr, a.obligations⟩
    | "sqrt" => let r := powP a.expr (.cst ((1 : FQ k) / 2)); return ⟨r.expr, a.obligations ++ r.obligations⟩
    -- the real cube root `a·(a²)^(−1/3)` (as `Syntax.cbrtE`), obligation `a² > 0`; the fourth root as `a^(1/4)`
    | "cbrt" =>
      return ⟨.mul a.expr (powE (.zpow a.expr 2) (.cst ((-1 : FQ k) / 3))), a.obligations ++ [.zpow a.expr 2]⟩
    | "∜" => let r := powP a.expr (.cst ((1 : FQ k) / 4)); return ⟨r.expr, a.obligations ++ r.obligations⟩
    | g =>
      match hypP g a.expr with
      | some r => return ⟨r, a.obligations⟩
      | none => throw (.other s!"'{g}' is not a function this tool knows. It knows exp, log (ln) and sinh, cosh, tanh, coth, sech, csch.")

end Risch.Tool.Param
