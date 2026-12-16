import Risch.Analytic.RiobooCheckK
import Risch.Analytic.RiobooProduceH

/-!
# ADR 0069 stage R2-K: an untrusted producer for certificates with roots in `ℚ(√d, i)`

`produceKL e c` proposes a `RiobooCertKL` for an `integral` answer on `ℚ(x)`: roots of linear and quadratic `R`
(as R2-Q's producer, re-expressed in `ℚ(√d, i)`) and of `R = a(z⁴ + κ)` with `κ = μ⁴` (roots `(μ/2)√2·(±1 ± i)`,
`d = 2`) or `κ = 4μ⁴` (roots `μ(±1 ± i)`); one `div` chain step when `B` is a nonzero constant in `ℚ(√d)`; positivity
witnesses for constants, positive-definite quadratics and even polynomials with nonnegative coefficients. **Not**
trusted: `checkedKL` returns a certificate only if `checkRiobooKL` accepts it.
-/

namespace Risch.Analytic.A6r

open Risch Risch.Build

/-- A rational fourth root, if any. -/
def ratRoot4? (q : ℚ) : Option ℚ :=
  let r := Rat.sqrt (Rat.sqrt q)
  if 0 ≤ q ∧ r * r * r * r = q then some r else none

/-- Roots of `R` in `ℚ(√d, i)` with the `d` they need (`none`: any non-square works), or `none`. -/
def rootsK (R : Poly ℚ) : Option (Option ℚ × List KE) :=
  match R.natDegree with
  | 1 => some (none, [((-(R.coeff 0) / R.coeff 1, 0), (0, 0))])
  | 2 =>
    let a := R.coeff 2; let b := R.coeff 1; let c := R.coeff 0
    let disc := b * b - 4 * a * c
    let re := -b / (2 * a)
    if disc < 0 then
      match ratSqrtQ? (-disc) with
      | some s => some (none, [((re, 0), (s / (2 * a), 0)), ((re, 0), (-s / (2 * a), 0))])
      | none => some (some (-disc), [((re, 0), (0, 1 / (2 * a))), ((re, 0), (0, -1 / (2 * a)))])
    else
      match ratSqrtQ? disc with
      | some s => some (none, [(((-b + s) / (2 * a), 0), (0, 0)), (((-b - s) / (2 * a), 0), (0, 0))])
      | none => some (some disc, [((re, 1 / (2 * a)), (0, 0)), ((re, -1 / (2 * a)), (0, 0))])
  | 4 =>
    let a := R.coeff 4
    if R.coeff 3 = 0 ∧ R.coeff 2 = 0 ∧ R.coeff 1 = 0 then
      let κ := R.coeff 0 / a
      match ratRoot4? κ with
      | some μ =>
        let h := μ / 2
        some (some 2, [((0, h), (0, h)), ((0, h), (0, -h)), ((0, -h), (0, h)), ((0, -h), (0, -h))])
      | none => match ratRoot4? (κ / 4) with
        | some μ => some (none, [((μ, 0), (μ, 0)), ((μ, 0), (-μ, 0)), ((-μ, 0), (μ, 0)), ((-μ, 0), (-μ, 0))])
        | none => none
    else none
  | _ => none

/-- A positivity witness: R2-Q's, or an even polynomial with nonnegative coefficients and a positive constant. -/
def posWOfK (p : Poly ℚ) : Option PosW :=
  match posWOf p with
  | some w => some w
  | none =>
    let cs := (List.range (p.natDegree + 1)).map p.coeff
    if 0 < p.coeff 0 ∧ (List.range cs.length).all (fun k => k % 2 = 0 ∨ p.coeff k = 0) ∧ cs.all (0 ≤ ·) then
      some ⟨p.coeff 0, ((List.range cs.length).filterMap fun k =>
        if 0 < k ∧ k % 2 = 0 ∧ p.coeff k ≠ 0 then some (p.coeff k, CompPoly.CPolynomial.X ^ (k / 2)) else none)⟩
    else none

def nzWOfK (p : Poly ℚ) : Option NzW :=
  match posWOfK p with
  | some w => some ⟨false, w⟩
  | none => (posWOfK (-p)).map fun w => ⟨true, w⟩

def condWOfK : Expr.Cond → Option NzW
  | .nonzero a => (polyOf a).bind nzWOfK
  | .logArg a => ((polyOf a).bind posWOfK).map fun w => ⟨false, w⟩
  | .expArg _ => some ⟨false, ⟨1, []⟩⟩

/-- The inverse of a nonzero constant of `ℚ(√d)`. -/
def sinv (d : ℚ) (b : ℚ × ℚ) : ℚ × ℚ :=
  let N := b.1 * b.1 - d * (b.2 * b.2)
  (b.1 / N, -b.2 / N)

/-- **The producer** (untrusted), level `0` only. -/
def produceKL (e : Expr) {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) : Option RiobooCertKL := do
  let v ← quotN n c.v
  let logs ← c.logs.mapM fun cu => quotN n cu.2
  let dRoots ← c.roots.mapM fun rs => rootsK rs.R
  let ds := dRoots.filterMap (·.1)
  let d := ds.headD 2
  if ds.any (· ≠ d) then none
  let rootW ← (c.roots.zip dRoots).mapM fun (rs, dr) => do
    let qs ← (List.range (rs.S.natDegree + 1)).mapM fun k =>
      (quotN n (rs.S.coeff k)).bind fun qd =>
        if qd.2.natDegree = 0 ∧ qd.2.coeff 0 ≠ 0 then some (CompPoly.CPolynomial.C (1 / qd.2.coeff 0) * qd.1)
        else none
    let chains ← dr.2.mapM fun r =>
      if r.2 = (0, 0) then some (ChainWQ.div 0) else
        let A := partAK d qs r
        let B := partBK d qs r
        if B.1.natDegree = 0 ∧ B.2.natDegree = 0 ∧ (B.1.coeff 0, B.2.coeff 0) ≠ (0, 0) then
          let bi := sinv d (B.1.coeff 0, B.2.coeff 0)
          some (ChainWQ.div (qmul d A (CompPoly.CPolynomial.C bi.1, CompPoly.CPolynomial.C bi.2)))
        else none
    pure (⟨qs, dr.2, chains⟩ : RootWK)
  let nzW ← (nonzeroPolysK d v logs rootW).mapM nzWOfK
  let condW ← e.conditions.mapM condWOfK
  pure ⟨d, v, logs, rootW, nzW, condW⟩

def checkedKL (e : Expr) {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) : Option RiobooCertKL :=
  (produceKL e c).bind fun cert => if checkRiobooKL e c cert then some cert else none

end Risch.Analytic.A6r
