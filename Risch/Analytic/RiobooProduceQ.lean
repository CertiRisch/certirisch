import Risch.Analytic.RiobooCheckQ

/-!
# ADR 0069 stage R2-Q: an untrusted producer for whole-line certificates

`produceQL e c` proposes a `RiobooCertQL` for an `integral` answer `c` of `integrateExpr e` on `ℚ(x)` (generator `x`):
roots of quadratic root sums in `ℚ(√−d)` (`d = −disc`), one `div` chain step when `B′` is a nonzero constant, and
positivity witnesses by completing the square (constants and quadratics with negative discriminant). It is **not**
trusted: every certificate it returns must be accepted by `checkRiobooQL` before anything is claimed (R2Q-L, R2Q-T),
and it refuses (`none`) outside its reach. For the friendly tool's checked output (U4).
-/

namespace Risch.Analytic.A6r

open Risch Risch.Build

/-- A rational square root, if any. -/
def ratSqrtQ? (q : ℚ) : Option ℚ :=
  let r := mkRat (Int.sqrt q.num) (Nat.sqrt q.den)
  if 0 ≤ q ∧ r * r = q then some r else none

/-- Roots of a quadratic (`ℚ(√−d)`, `d = −disc`) or linear `R`; `none` otherwise. -/
def rootsQd (R : Poly ℚ) : Option (ℚ × List (ℚ × ℚ)) :=
  match R.natDegree with
  | 1 => some (1, [(-(R.coeff 0) / R.coeff 1, 0)])
  | 2 =>
    let a := R.coeff 2; let b := R.coeff 1; let c := R.coeff 0
    let disc := b * b - 4 * a * c
    if disc < 0 then some (-disc, [(-b / (2 * a), 1 / (2 * a)), (-b / (2 * a), -1 / (2 * a))]) else
      (ratSqrtQ? disc).map fun s => (1, [((-b + s) / (2 * a), 0), ((-b - s) / (2 * a), 0)])
  | _ => none

/-- A positivity witness by completing the square: a positive constant, or `a·x² + b·x + c` with `a > 0` and
`4ac > b²` as `(c − b²/4a) + a·(x + b/2a)²`. -/
def posWOf (p : Poly ℚ) : Option PosW :=
  match p.natDegree with
  | 0 => if 0 < p.coeff 0 then some ⟨p.coeff 0, []⟩ else none
  | 2 =>
    let a := p.coeff 2; let b := p.coeff 1; let c := p.coeff 0
    if 0 < a ∧ 0 < c - b * b / (4 * a) then
      some ⟨c - b * b / (4 * a), [(a, CompPoly.CPolynomial.X + CompPoly.CPolynomial.C (b / (2 * a)))]⟩
    else none
  | _ => none

/-- A nonvanishing witness: for `p` or for `−p`. -/
def nzWOf (p : Poly ℚ) : Option NzW :=
  match posWOf p with
  | some w => some ⟨false, w⟩
  | none => (posWOf (-p)).map fun w => ⟨true, w⟩

/-- A witness for one condition of `e`. -/
def condWOf : Expr.Cond → Option NzW
  | .nonzero a => (polyOf a).bind nzWOf
  | .logArg a => ((polyOf a).bind posWOf).map fun w => ⟨false, w⟩
  | .expArg _ => some ⟨false, ⟨1, []⟩⟩

/-- An element of `ℚ(x)` as a numerator and denominator (level `0` only; `none` above). -/
def quotN : (n : ℕ) → Lvl n → Option (Poly ℚ × Poly ℚ)
  | 0, z =>
    let f : Frac ℚ := z
    some (f.1.num, f.1.den)
  | _ + 1, _ => none

/-- **The producer** (untrusted), for level-`0` answers (`none` at higher levels). -/
def produceQL (e : Expr) {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) : Option RiobooCertQL := do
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
  let nzW ← (nonzeroPolysQ d v logs rootW).mapM nzWOf
  let condW ← e.conditions.mapM condWOf
  pure ⟨d, v, logs, rootW, nzW, condW⟩

/-- The producer followed by the checker: a certificate only if `checkRiobooQL` accepts it. -/
def checkedQL (e : Expr) {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) : Option RiobooCertQL :=
  (produceQL e c).bind fun cert => if checkRiobooQL e c cert then some cert else none

end Risch.Analytic.A6r
