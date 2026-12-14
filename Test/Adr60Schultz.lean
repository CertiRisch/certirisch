import Risch

/-!
# Milestone 3 on the Schultz example (MathOverflow 374089)

`∫ (29x² + 18x − 3)/√(x⁶ + 4x⁵ + 6x⁴ − 12x³ + 33x² − 16x) dx`: genus 2 (`y² = f`, `f = x·(x⁵ + 4x⁴ + 6x³ − 12x² +
33x − 16)` squarefree, `deg f = 6`), so in `S3` (`kumIn`) and not `superM1` (`gcd(2, 6) = 2`). The integrand's
residues are `±29` at the two places at infinity (`rInf = z² − 841`; the finite residue polynomial is a monomial), so
`integrateK1` takes the rational path (`ratBranch3`): divisor `29(∞₊ − ∞₋)`, `g = 29`, prime `p = 3`, torsion order
`N = 29` (`ordRedK3`), and the answer is `log(A + B·y)` with `deg A = 29`, `deg B = 26`, `A² − B²f = 2⁵⁴`.

The check below runs `integrateM3` once and verifies the answer's derivative against the integrand by polynomial
identities: `v = 0`; one log term `1·log u`, `u = A + B·y`, in a block `μ = z`; `A² − B²f = c` a nonzero constant (so
`u` is a unit); and, with `y′ = f′/(2y)`,
`u′/u = (A′ + B′y + B f′/(2y))(A − By)/c`, whose `y`-free part is `(A²−B²f)′/(2c) = 0` and whose `y` part is
`(2f(AB′ − A′B) + ABf′)/(2fc)·y`; so `(log u)′ = P/y = P·y/f` iff `2f(AB′ − A′B) + ABf′ = 2Pc`.
Negative controls (rule 9): the same check rejects the integrand `28x² + 18x − 3`, the conjugate `A − By`
(derivative `−P/y`), and `A + 2By`.
-/

open Risch CompPoly Risch.GC Risch.GCInt Risch.G5 Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M3

namespace Adr60Schultz

def q (cs : List ℚ) : PQ := ofList cs
def sup (n : ℕ) (T : PQ) : Curve := ⟨n, -T :: List.replicate (n - 1) 0⟩
def fS : PQ := q [0, -16, 33, -12, 6, 4, 1]
def P : PQ := q [-3, 18, 29]
def inpS : AlgInput := ⟨sup 2 fS, [0, P], fS⟩

#guard sqfreeQ fS
#guard superM1 inpS.C == false
#guard kumIn inpS.C
#guard fS != 0

/-- A coefficient list over `ℚ[z]`, evaluated at `z = 0`, as a polynomial in `x`. -/
def at0 (l : List PQ) : PQ := q (l.map (·.coeff 0))
def isZ (l : List PQ) : Bool := l.all (· == 0)

/-- `(log (A + B y))′ = P / y` on `y² = f`, as the polynomial identities above. -/
def logDerivIs (f P A B : PQ) : Bool :=
  let c := A * A - B * B * f
  c != 0 && c.natDegree == 0 &&
  pC 2 * f * (A * B.derivative - A.derivative * B) + A * B * f.derivative == pC 2 * P * c

/-- The answer is `0 + 1·log u` with `u = A + B y` (block `μ = z`, the other blocks empty); returns `(A, B)`. -/
def shape (r : AlgResult2 inpS) : Option (PQ × PQ) :=
  match r with
  | .integral a =>
    if a.v.num.all isZ && a.v.den.any (· != 0) then
      match (a.blocks.filter fun b => !b.2.isEmpty) with
      | [(μ, [(c, u)])] =>
        if μ == q [0, 1] && c == q [1] && u.den == [q [1]] && u.num.length == 2 then
          some (at0 (u.num.getD 0 []), at0 (u.num.getD 1 []))
        else none
      | _ => none
    else none
  | _ => none

/-- One run of `integrateM3`; the honest check passes and the three controls fail. -/
def verdict : Bool :=
  match shape (integrateM3 inpS) with
  | some (A, B) =>
    logDerivIs fS P A B && A.natDegree == 29 && B.natDegree == 26 &&
    !logDerivIs fS (q [-3, 18, 28]) A B && !logDerivIs fS P A (-B) && !logDerivIs fS P A (pC 2 * B)
  | none => false

#guard verdict

end Adr60Schultz
