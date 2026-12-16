import Risch.Analytic.RiobooHalfQ
import Risch.Analytic.RiobooProduceQ

/-!
# ADR 0069 stage R2-H: an untrusted producer for half-line certificates

`produceQH e c b up` proposes a `RiobooCertQH` for an `integral` answer `c` of `integrateExpr e` on `ℚ(x)`: R2-Q's
roots and chains (`produceQL`'s), and D-PH witnesses read off the shift `p(b ± s)`: after `s^m`, a polynomial with
nonnegative coefficients and a positive constant term (`σ₀` the even powers, `σ₁` the odd ones, each `s^k` a square
or `s` times one), or a quadratic positive on `ℝ` (completing the square). It is **not** trusted: `checkedQH`
returns a certificate only if `checkRiobooQH` accepts it.
-/

namespace Risch.Analytic.A6r

open Risch Risch.Build

/-- A D-PH witness for `p` on the half-line, or `none`. -/
def posWHOf (p : Poly ℚ) (b : ℚ) (up : Bool) : Option PosWH :=
  let q := shiftP p b up
  let cs := (List.range (q.natDegree + 1)).map q.coeff
  let m := (cs.takeWhile (· = 0)).length
  let r := cs.drop m
  match r with
  | [] => none
  | r0 :: rest =>
    if 0 < r0 ∧ rest.all (0 ≤ ·) then
      let idx := (List.range rest.length).map (· + 1)
      let sq0 := (idx.zip rest).filterMap fun (k, a) =>
        if k % 2 = 0 ∧ a ≠ 0 then some (a, CompPoly.CPolynomial.X ^ (k / 2)) else none
      let sq1 := (idx.zip rest).filterMap fun (k, a) =>
        if k % 2 = 1 ∧ a ≠ 0 then some (a, CompPoly.CPolynomial.X ^ (k / 2)) else none
      some ⟨m, ⟨r0, sq0⟩, sq1⟩
    else match rest with
      | [b1, a2] =>
        if 0 < a2 ∧ 0 < r0 - b1 * b1 / (4 * a2) then
          some ⟨m, ⟨r0 - b1 * b1 / (4 * a2),
            [(a2, CompPoly.CPolynomial.X + CompPoly.CPolynomial.C (b1 / (2 * a2)))]⟩, []⟩
        else none
      | _ => none

def nzWHOf (p : Poly ℚ) (b : ℚ) (up : Bool) : Option NzWH :=
  match posWHOf p b up with
  | some w => some ⟨false, w⟩
  | none => (posWHOf (-p) b up).map fun w => ⟨true, w⟩

def condWHOf (b : ℚ) (up : Bool) : Expr.Cond → Option NzWH
  | .nonzero a => (polyOf a).bind fun p => nzWHOf p b up
  | .logArg a => ((polyOf a).bind fun p => posWHOf p b up).map fun w => ⟨false, w⟩
  | .expArg _ => some ⟨false, ⟨0, ⟨1, []⟩, []⟩⟩

/-- **The producer** (untrusted): `produceQL`'s roots and chains, half-line witnesses. -/
def produceQH (e : Expr) {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (b : ℚ) (up : Bool) :
    Option RiobooCertQH := do
  let v ← quotN n c.v
  let logs ← c.logs.mapM fun cu => quotN n cu.2
  let dRoots ← c.roots.mapM fun rs => rootsQd rs.R
  let d := (dRoots.find? (fun p => p.2.any (·.2 ≠ 0))).map (·.1) |>.getD 1
  let rootW ← (c.roots.zip dRoots).mapM fun (rs, dr) => do
    let qs ← (List.range (rs.S.natDegree + 1)).mapM fun k =>
      (quotN n (rs.S.coeff k)).bind fun qd =>
        if qd.2.natDegree = 0 ∧ qd.2.coeff 0 ≠ 0 then some (CompPoly.CPolynomial.C (1 / qd.2.coeff 0) * qd.1)
        else none
    let rts := dr.2
    if dr.1 ≠ d ∧ rts.any (·.2 ≠ 0) then none
    let chains ← rts.mapM fun r =>
      if r.2 = 0 then some (ChainWQ.div 0) else
        let A := partAQ d qs r
        let B := partBQ d qs r
        if B.natDegree = 0 ∧ B.coeff 0 ≠ 0 then
          some (ChainWQ.div (0, CompPoly.CPolynomial.C (1 / (d * B.coeff 0)) * A))
        else none
    pure (⟨qs, rts, chains⟩ : RootWQ)
  let nzW ← (nonzeroPolysQ d v logs rootW).mapM fun p => nzWHOf p b up
  let condW ← e.conditions.mapM (condWHOf b up)
  pure ⟨d, v, logs, rootW, up, b, nzW, condW⟩

/-- The producer followed by the checker. -/
def checkedQH (e : Expr) {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (b : ℚ) (up : Bool) :
    Option RiobooCertQH :=
  (produceQH e c b up).bind fun cert => if checkRiobooQH e c cert then some cert else none

end Risch.Analytic.A6r
