import Tool.Answer
import Tool.RealRoots
import Tool.Conditions
import Risch.Fac.Defs

/-!
# ADR 0070 (UT-1, item B): root sums in real form (untrusted)

A certificate's root sum is `Σ_{R(α)=0} α·log S(α)`, over the distinct complex roots of `R ∈ ℚ[a]`, with
`S ∈ K[a]` (`K` the run's tower). Its real form (the one `realForm_cross_unconditional` proves an antiderivative
on each interval where the conditions hold) has `α·log|S(α)|` for each real root. This file writes the real roots
out explicitly, after factoring `R` over `ℚ` (`Risch.AlgC.factorQ`):

- a **linear** factor `a − α`: the term `α·log|S(α)|`, with `S(α) ∈ K` (a rational coefficient, like the
  certificate's own logs);
- a **quadratic** factor with two real roots `α, α' = p ± q·√d` (`d` a squarefree integer): writing
  `S(p ± q√d) = P ± √d·Q` with `P, Q ∈ K`, the pair is `p·log|P² − d·Q²| + q·√d·log|(P + √d·Q)/(P − √d·Q)|`
  (`|ab| = |a||b|`);
- any other factor (complex roots, or degree 3 and more) stays a compact sum over the roots of that factor, with
  the number of its real roots (Sturm), so the output can say what it is.

Nothing here is trusted: the expanded form goes through the same closure check as every printed answer
(`Answer.closure`), and is labelled as not re-checked if the check does not accept it.
-/

namespace Risch.Tool.RootSums

open Risch Risch.Build Risch.Tool.RealRoots

/-! ## Squarefree integers and quadratic roots -/

/-- `n = m²·d` with `d` squarefree. Trial division only up to `∛r` (analytic, 2026-12-24: up to `√r` it took 30 s on
`1/(3x² + 10000000000000061)`): what is left then has every prime factor `≥ p` and `p³ > r`, so at most two prime
factors; it is a square exactly when `Nat.sqrt r ^ 2 = r`. Same results as the `√r` version (`Test/SqfDecomp.lean`). -/
partial def sqfDecomp (n : ℕ) : ℕ × ℕ := Id.run do
  if n = 0 then return (1, 0)
  let mut m := 1
  let mut d := 1
  let mut r := n
  let mut p := 2
  while p * p * p ≤ r do
    let mut k := 0
    while r % p = 0 do
      r := r / p; k := k + 1
    m := m * p ^ (k / 2)
    d := d * p ^ (k % 2)
    p := p + 1
  let s := Nat.sqrt r
  return (if r > 1 && s * s = r then (m * s, d) else (m, d * r))

/-- `√d` as an `Expr` (`exp((1/2)·log d)`, printed `sqrt(d)`). -/
def sqrtE (d : ℕ) : Expr := .exp (.mul (.rat (1 / 2)) (.log (.rat d)))

/-- A term `coef·log(arg)`: its sign, its absolute value as an `Expr`, and the log's argument. -/
structure Term where
  neg : Bool
  term : Expr
  arg : Expr
  /-- a rational function of the tower whose real zeros and poles are where `arg` is zero or undefined -/
  gapArg : Expr
  /-- `arg` is positive everywhere by construction (a split pair's `A² + B²`): no `|…|`, no zeros -/
  positive : Bool := false

/-- What remains compact: the text of the sum over the roots of one factor, its degree and its real roots. -/
structure Compact where
  text : String
  /-- the polynomial in `a` whose roots the sum runs over -/
  poly : String := ""
  degree : ℕ
  real : ℕ
  /-- for the self-check: the factor's coefficients (lowest first) and `S mod F`'s coefficients in `x` -/
  rcoeffs : List Float := []
  scoeffs : List Expr := []
  /-- exact: the factor's coefficients (lowest first) and `S mod F`'s as polynomials in `x` (level 0 only), for
  writing out quartics (U3b) -/
  rexact : List ℚ := []
  sPolys : Option (List (Poly ℚ)) := none

/-- An arctangent term `±coef·arctan(arg)` (display only: `Expr` has no arctan, so these answers are not read back). -/
structure Atan where
  neg : Bool
  coef : Option Expr
  arg : Expr

structure Expanded where
  terms : List Term := []
  atans : List Atan := []
  compact : List Compact := []

/-- `|q|·rest·log(arg)`, with its sign (`1` and a missing `rest` left out). -/
def mkTerm (q : ℚ) (rest : Option Expr) (arg : Expr) : Term :=
  let l : Expr := .log arg
  let c : Option Expr := match rest with
    | none => if |q| = 1 then none else some (.rat |q|)
    | some r => some (if |q| = 1 then r else .mul (.rat |q|) r)
  { neg := q < 0, term := match c with | some c => .mul c l | none => l, arg := arg, gapArg := arg }

variable {n : ℕ}

/-- `S(α)` for rational `α`. -/
def evalAt (S : Poly (Lvl n)) (α : ℚ) : Lvl n :=
  (List.range (S.natDegree + 1)).foldr (fun k acc => acc * (α : Lvl n) + S.coeff k) 0

/-- `S(p + q·r)` with `r² = d`, as `P + r·Q`. -/
def evalQuad (S : Poly (Lvl n)) (p q : ℚ) (d : ℚ) : Lvl n × Lvl n :=
  -- Horner in `ℚ(r)` with coefficients in `K`: `(P + rQ)(p + qr) + s = (Pp + dQq + s) + r(Pq + Qp)`
  (List.range (S.natDegree + 1)).foldr
    (fun k (acc : Lvl n × Lvl n) =>
      let (P, Q) := acc
      (P * (p : Lvl n) + Q * ((q * d : ℚ) : Lvl n) + S.coeff k, P * (q : Lvl n) + Q * (p : Lvl n)))
    (0, 0)

/-- `S mod F` (`F ∈ ℚ[a]` monic after scaling, mapped into `K`): the same values at `F`'s roots, lower degree. -/
def reduceMod (S : Poly (Lvl n)) (F : Poly ℚ) : Poly (Lvl n) :=
  have : Inhabited (Lvl n) := ⟨0⟩
  Id.run do
  let d := F.natDegree
  let lf := F.coeff d
  let mut c : Array (Lvl n) := ((List.range (S.natDegree + 1)).map S.coeff).toArray
  let mut k := c.size
  while k > d && k > 0 do
    k := k - 1
    let top := c[k]!
    for i in [0:d] do
      c := c.set! (k - d + i) (c[k - d + i]! - top * ((F.coeff i / lf : ℚ) : Lvl n))
    c := c.set! k 0
  return ((List.range (min c.size d)).map fun i => CompPoly.CPolynomial.C c[i]! * CompPoly.CPolynomial.X ^ i).sum

/-- A factor's sum kept compact (`Σ` over its roots `α`, integer coefficients). -/
def compactOf (g : Array Expr) (rs : RootSumX n) (F : Poly ℚ) (xv : String := "x") : Compact :=
  let S := reduceMod rs.S F
  { text := rootSumText g { rs with R := F, S := S } xv, poly := polyText ratCoef (boundFor xv) (intPoly F),
    degree := F.natDegree, real := countReal F,
    rcoeffs := (List.range (F.natDegree + 1)).map fun k => let q := F.coeff k; Float.ofInt q.num / Float.ofNat q.den,
    scoeffs := (List.range (S.natDegree + 1)).map fun k => toExpr n g (S.coeff k),
    rexact := (List.range (F.natDegree + 1)).map F.coeff,
    sPolys := (List.range (S.natDegree + 1)).mapM fun k =>
      match Risch.Tool.ratFn (toExpr n g (S.coeff k)) with
      | some (p, q) => if q.natDegree = 0 && q.coeff 0 ≠ 0 then some (CompPoly.CPolynomial.C (1 / q.coeff 0) * p) else none
      | none => none }

/-- **Expand one root sum.** -/
def expand (g : Array Expr) (rs : RootSumX n) (xv : String := "x") : Expanded := Id.run do
  let mut out : Expanded := {}
  for (F, _) in Risch.AlgC.factorQ rs.R do
    let deg := F.natDegree
    if deg = 1 then
      let α := -(F.coeff 0) / F.coeff 1
      let u := toExpr n g (evalAt rs.S α)
      out := { out with terms := out.terms ++ [mkTerm α none u] }
    else if deg = 2 then
      let a := F.coeff 2
      let b := F.coeff 1 / a
      let c := F.coeff 0 / a
      let Δ := b * b / 4 - c
      if Δ > 0 then
        let p := -b / 2
        let (m, d) := sqfDecomp (Δ.num.toNat * Δ.den)
        let q : ℚ := (m : ℚ) / Δ.den
        let (P, Q) := evalQuad rs.S p q (d : ℚ)
        let r := sqrtE d
        let Pe := toExpr n g P
        let Qe := toExpr n g Q
        -- `P ± √d·Q`, with `Q`'s sign taken out so that `−1` prints as a minus sign
        let (qneg, qabs) := (exprCoef Qe).getD (false, .rat 0)
        let rQ : Expr := if qabs = .rat 1 then r else .mul qabs r
        let side (plus : Bool) : Expr :=
          let ts : List (Bool × Expr) := (match exprCoef Pe with | some t => [t] | none => []) ++
            [(if plus then qneg else !qneg, rQ)]
          sumE ts
        let N := toExpr n g (P * P - ((d : ℚ) : Lvl n) * Q * Q)
        let ratio : Expr := .mul (side true) (.inv (side false))
        if p ≠ 0 then
          out := { out with terms := out.terms ++ [mkTerm p none N] }
        out := { out with terms := out.terms ++ [{ mkTerm q (some r) ratio with gapArg := N }] }
      else
        -- a pair of complex roots `α = p ± q√e·i` (the lead, 2026-12-16: quadratics always written out). With
        -- `S(α) = P + i√e·Q`, the pair is `p·log(P² + e·Q²) − 2q√e·arg(P + i√e·Q)`, and when `Q` is a nonzero
        -- constant `c`, `arg(P + i√e·c) = const − arctan(P/(√e·c))`, continuous on the whole line; so the pair is
        -- `p·log(P² + e·Q²) + 2q√e·sign(c)·arctan(P/(√e·|c|))` up to a constant. Otherwise (Q not constant) a plain
        -- arctan could jump, so the sum stays compact until the continuous form (U3).
        let p := -b / 2
        let e0 := -Δ
        let (m, e) := sqfDecomp (e0.num.toNat * e0.den)
        let q : ℚ := (m : ℚ) / e0.den
        let (P, Q) := evalQuad rs.S p q (-(e : ℚ))
        let qc : Option ℚ := match toExpr n g Q with
          | .rat c => some c
          | .neg (.rat c) => some (-c)
          | _ => none
        match qc with
        | some c =>
          if c = 0 then
            out := { out with compact := out.compact ++ [compactOf g rs F xv] }
          else
          let N := toExpr n g (P * P + ((e : ℚ) : Lvl n) * Q * Q)
          if p ≠ 0 then
            out := { out with terms := out.terms ++ [mkTerm p none N] }
          let k : ℚ := 2 * q
          let coefE : Option Expr :=
            if e = 1 then (if k = 1 then none else some (.rat k)) else
            some (if k = 1 then sqrtE e else .mul (.rat k) (sqrtE e))
          -- `P/(√e·|c|)`, written with integer coefficients over `L·√e` when `P` is a polynomial in the variable
          -- (`(2x − 1)/√3`; the lead, 2026-12-16), else as `(√e/(e·|c|))·P`
          let Pe := toExpr n g P
          let arg : Expr := match ratFn Pe with
            | some (pp, 1) =>
              let cs := (List.range (pp.natDegree + 1)).map fun i => pp.coeff i / |c|
              let L : ℕ := cs.foldl (fun a (x : ℚ) => Nat.lcm a x.den) 1
              let G : ℕ := cs.foldl (fun a (x : ℚ) => Nat.gcd a (x * (L : ℚ)).num.natAbs) 0
              let G := if G = 0 then 1 else G
              -- `P/|c| = (G/L)·N` with `N` primitive; the argument is `G·N/(L·√e)`
              let N : Poly ℚ := ((List.range cs.length).map fun i =>
                CompPoly.CPolynomial.C (cs[i]! * (L : ℚ)) * CompPoly.CPolynomial.X ^ i).sum
              let Ne := polyE ratCoef .x N
              let den : Option Expr :=
                if e = 1 then (if L = 1 then none else some (.rat L))
                else some (if L = 1 then sqrtE e else .mul (.rat L) (sqrtE e))
              match den with
              | none => Ne
              | some d => .mul Ne (.inv d)
            | _ =>
              if e = 1 then (if |c| = 1 then Pe else .mul (.rat (1 / |c|)) Pe)
              else .mul (.mul (.rat (1 / (e * |c|))) (sqrtE e)) Pe
          out := { out with atans := out.atans ++ [{ neg := c < 0, coef := coefE, arg := arg }] }
        | _ =>
          out := { out with compact := out.compact ++ [compactOf g rs F xv] }
    else
      out := { out with compact := out.compact ++ [compactOf g rs F xv] }
  return out

end Risch.Tool.RootSums
