import Tool.Rioboo
import Tool.SelfCheck

/-!
# ADR 0070 U3b: quartic root sums split over a real quadratic field (untrusted display, self-checked)

A root sum over an irreducible quartic `F` (such as `256α⁴ + 1` for `∫ 1/(x⁴ + 1)`) is written out when `F` splits
into two quadratics over `ℚ(√d)` (Ferrari: the depressed quartic's resolvent cubic has a positive rational root `m`,
`d` the squarefree part of `2m`) and each quadratic's roots are `p ± i·q` with `p, q ∈ ℚ(√d)`. Then with
`S(p + iq) = A + iB` (`A, B ∈ ℚ(√d)[x]`) the pair contributes

  `p·log(A² + B²) + 2q·Σₖ arctan Pₖ`,

with `Pₖ` LogToAtan's chain for `(A, B)` (`Rioboo.logToAtan`, over `ℚ(√d)[x]`), the same real form as the library's
certificates read off (`integrateExpr_lineQ`'s `H`). The display is not certified today (R2-Q's roots are
`a + b√d·i` with `a, b` rational); it passes U3c's numerical self-check before it is shown, and it becomes "Proved
in Lean" when the analytic session's biquadratic certificate is added as a certifier (`Rioboo.certify`).
-/

namespace Risch.Tool.QuarticSplit

open Risch Risch.Build Risch.Tool.Rioboo Risch.Analytic.A6r

/-- A rational square root. -/
def ratSqrt (q : ℚ) : Option ℚ :=
  if q < 0 then none else
  let r := mkRat (Int.sqrt q.num) (Nat.sqrt q.den)
  if r * r = q then some r else none

/-- A square root of `u + v√d` in `ℚ(√d)`, positive in the real embedding, if there is one. -/
def qdSqrt (d : ℚ) (w : QD) : Option QD := do
  let (u, v) := w
  let fl (q : ℚ) : Float := Float.ofInt q.num / Float.ofNat q.den
  let pos (z : QD) : QD := if fl z.1 + fl z.2 * Float.sqrt (fl d) < 0 then (-z.1, -z.2) else z
  if v == 0 then
    match ratSqrt u with
    | some s => return pos (s, 0)
    | none => do let t ← ratSqrt (u / d); return pos (0, t)
  -- s² + d·t² = u, 2st = v
  let r ← ratSqrt (u * u - d * v * v)
  let cands := [(u + r) / 2, (u - r) / 2]
  let s ← cands.findSome? ratSqrt
  if s == 0 then none
  return pos (s, v / (2 * s))

def qd (q : ℚ) : QD := (q, 0)
def qdAdd (a b : QD) : QD := (a.1 + b.1, a.2 + b.2)
def qdNeg (a : QD) : QD := (-a.1, -a.2)

/-- A complex number over `ℚ(√d)`: `re + i·im`. -/
abbrev CD := QD × QD

def cdMul (d : ℚ) (a b : CD) : CD :=
  (qdAdd (qdMul d a.1 b.1) (qdNeg (qdMul d a.2 b.2)), qdAdd (qdMul d a.1 b.2) (qdMul d a.2 b.1))

/-- One written-out pair: `p·log(N)` and `2q·Σ arctan Pₖ`. -/
structure Pair where
  d : ℚ
  logCoef : QD
  logArg : QP
  atanCoef : QD
  atanArgs : List QP

/-- **Split** the monic irreducible quartic `F` (coefficients lowest first) for the root sum with `S`'s coefficients
`S` (polynomials in `x`, lowest power of `α` first). `none` outside the reach described above. -/
def split (F : List ℚ) (S : List (Poly ℚ)) : Option (List Pair) := do
  if F.length != 5 || F[4]! != 1 then none
  let a3 := F[3]!; let a2 := F[2]!; let a1 := F[1]!; let a0 := F[0]!
  -- α = y − a3/4: y⁴ + P·y² + Q·y + R
  let P := a2 - 3 * a3 * a3 / 8
  let Q := a1 - a3 * a2 / 2 + a3 ^ 3 / 8
  let R := a0 - a3 * a1 / 4 + a3 * a3 * a2 / 16 - 3 * a3 ^ 4 / 256
  -- the resolvent 8m³ + 8P·m² + (2P² − 8R)·m − Q² = 0: a positive rational root
  let res : Poly ℚ := CompPoly.CPolynomial.C 8 * CompPoly.CPolynomial.X ^ 3 + CompPoly.CPolynomial.C (8 * P) *
    CompPoly.CPolynomial.X ^ 2 + CompPoly.CPolynomial.C (2 * P * P - 8 * R) * CompPoly.CPolynomial.X +
    CompPoly.CPolynomial.C (-(Q * Q))
  let m ← (Risch.Tool.ratRoots res).find? (0 < ·)
  let (sm, k) := sqrtParts (2 * m)
  if k == 1 then none   -- F would factor over ℚ
  let d : ℚ := k
  -- the two factors in y: y² ∓ sm√d·y + (P/2 + m) ± (Q/(2·sm·d))√d
  let pairs ← [true, false].mapM fun plus => do
    let Bc : QD := (0, if plus then -sm else sm)
    let Cc : QD := (P / 2 + m, if plus then Q / (2 * sm * d) else -(Q / (2 * sm * d)))
    -- roots y = −B/2 ± √(B²/4 − C); complex: −D a square in ℚ(√d)
    let D : QD := qdAdd (qdMul d Bc Bc |> fun z => (z.1 / 4, z.2 / 4)) (qdNeg Cc)
    let q ← qdSqrt d (qdNeg D)
    let p : QD := qdAdd ((-Bc.1) / 2, (-Bc.2) / 2) (qd (-a3 / 4))
    -- S(p + iq) = A + iB
    let α : CD := (p, q)
    let mut pw : CD := (qd 1, qd 0)
    let mut A : QP := #[]
    let mut B : QP := #[]
    for sk in S do
      let sq : QP := ofQPoly (sk, 0)
      A := add A (scale d pw.1 sq)
      B := add B (scale d pw.2 sq)
      pw := cdMul d pw α
    let N := add (mul d A A) (mul d B B)
    let ch ← logToAtan d A B
    let args := ((checkChainQ d (toQPoly A) (toQPoly B) ch).getD []).map ofQPoly
    if args.isEmpty then none
    pure ({ d := d, logCoef := p, logArg := N, atanCoef := (2 * q.1, 2 * q.2), atanArgs := args } : Pair)
  pure pairs

/-- A pair as the display's terms: the log term (its argument positive, so no `|…|`) and the arctangent terms. -/
def pairTerms (pr : Pair) : List RootSums.Term × List RootSums.Atan :=
  let logT : List RootSums.Term := match qdExpr pr.d pr.logCoef with
    | some (neg, c) =>
      let arg := qpExpr pr.d pr.logArg
      [{ neg := neg, term := (if c == .rat 1 then .log arg else .mul c (.log arg)), arg := arg, gapArg := arg,
         positive := true }]
    | none => []
  let atanT : List RootSums.Atan := match qdExpr pr.d pr.atanCoef with
    | some (neg, c) => pr.atanArgs.map fun P =>
      { neg := neg, coef := (if c == .rat 1 then none else some c), arg := argExpr pr.d P }
    | none => []
  (logT, atanT)

end Risch.Tool.QuarticSplit
