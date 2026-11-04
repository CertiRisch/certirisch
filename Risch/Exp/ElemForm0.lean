import Risch.Exp.Stages
import Risch.Run.Run
import Risch.Rational.RationalRoots

/-!
# P11a item 3: the element-form question at `j = 0` (`ℚ(x)`, `D = d/dx`)

`elemForm0 η α` decides `α = m·η + Dz/z`, `m ∈ ℤ`, `z ∈ ℚ(x)*`, for `η = Db` with `b ∈ ℚ(x)`
non-constant (an exp step over `ℚ(x)`; review 1 M-1's procedure, with the observation that at
level 0 `m` is always determined):
1. Hermite splits every `r ∈ ℚ(x)` as `r = Dg + h + p`: `p` polynomial, `g` the non-simple part,
   `h` simple and proper. The split is linear, and a logarithmic derivative `Dz/z` has `p = 0`,
   `g = 0`.
2. `η = Db` has `p ≠ 0` (`b` a polynomial) or `g ≠ 0` (a pole of `b`: derivatives have no
   residues and poles of order `≥ 2`). So `p(α) = m·p(η)` or `g(α) = m·g(η)` fixes `m`, which must
   be an integer.
3. `β = α − m·η` must have `p = 0`, `g = 0`, and integer residues (`res_x(d, a − z·d′)` splits
   over `ℤ`). Then `z = ∏ gcd(d, a − n·d′)ⁿ`, and `β = Dz/z` is **checked** before the answer
   `yes m z`.

Unverified producer: a `yes` is checked by every stage (`yesOk`). The residues are found by the fast
root finder only when it accounts for every root of the squarefree `Rq` (strong check);
otherwise by the **complete** `Poly.rationalRoots` (`mem_rationalRoots_of_eval_eq_zero`). With the
fast finder alone the procedure gave a wrong `no` on residues `1, 1 + P` congruent mod every small
prime (`Test/ElemForm0Cex.lean`, found while proving `elemForm0_no`). The correctness of its `no`
(`elemForm0_no`) is a separate proof. A failing internal check gives `undecided`, never `no`.
-/

namespace Risch.Exp

open Risch Risch.Run CompPoly

/-- The derivation of `ℚ(x)`. -/
local instance : Differential (Lvl 0) := ⟨Tower.base.D⟩

/-- `(g, p, a, d)`: `r = Dg + a/d + p` with `a/d` simple proper (Hermite, then the residue split). -/
def parts0 (r : Lvl 0) : Lvl 0 × Poly ℚ × Poly ℚ × Poly ℚ :=
  letI : Differential ℚ := ⟨0⟩
  let ghr := RatFn.hermiteReduceM (CPolynomial.C (1 : ℚ)) r.1
  let qad := residueInputsX ghr.2.1
  (Frac.mk ghr.1, qad.1 + CPolynomial.divR ghr.2.2.num ghr.2.2.den, qad.2.1, qad.2.2)

/-- A constant of `ℚ(x)` read as a rational, if it is one. -/
def ratOf (r : Lvl 0) : Option ℚ :=
  if r.1.num.natDegree = 0 ∧ r.1.den.natDegree = 0 then some (r.1.num.coeff 0 / r.1.den.coeff 0)
  else none

/-- The integer `m` forced by the polynomial or the non-simple parts, if any. -/
def forcedM (η α : Lvl 0) : Option ℤ :=
  let pη := parts0 η
  let pα := parts0 α
  let mq : Option ℚ :=
    if pη.2.1 ≠ 0 then
      let i := pη.2.1.natDegree
      let m := pα.2.1.coeff i / pη.2.1.coeff i
      if pα.2.1 = CPolynomial.C m * pη.2.1 then some m else none
    else if pη.1 ≠ 0 then ratOf (pα.1 / pη.1)
    else none
  mq.bind fun m => if m.den = 1 then some m.num else none

/-- **The `j = 0` element-form decision.** -/
def elemForm0 (η α : Lvl 0) : ExpLogDerivAns (Lvl 0) :=
  let pη := parts0 η
  if pη.2.1 = 0 ∧ pη.1 = 0 then .undecided else
  match forcedM η α with
  | none => .no
  | some m =>
    let β := α - (m : Lvl 0) * η
    let pβ := parts0 β
    if pβ.1 ≠ 0 ∨ pβ.2.1 ≠ 0 then .no else
    let a := pβ.2.2.1
    let d := pβ.2.2.2
    if d.natDegree = 0 then
      (if β = 0 then .yes m 1 else .no)
    else
    let R := rtResultantF a (CPolynomial.derivative d) d
    let Rq := CPolynomial.divR R (CPolynomial.gcdU R (CPolynomial.derivative R))
    let fast := Poly.fastRationalRoots Rq
    let rts := if fast.length = Rq.natDegree then fast else Poly.rationalRoots Rq
    if rts.length ≠ Rq.natDegree ∨ rts.any (fun n => n.den ≠ 1) then .no else
    let fac (n : ℚ) : Lvl 0 := Run.ofP (CPolynomial.gcdU d (a - CPolynomial.C n * CPolynomial.derivative d))
    let z : Lvl 0 := rts.foldl (fun (acc : Lvl 0) (n : ℚ) => acc * fac n ^ n.num) 1
    if z ≠ 0 ∧ β = Tower.base.D z / z then .yes m z else .undecided

end Risch.Exp
