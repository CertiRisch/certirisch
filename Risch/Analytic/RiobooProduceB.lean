import Risch.Analytic.RiobooBoundedQ
import Risch.Analytic.RiobooProduceH

/-!
# ADR 0069 §25 (U4) R2-B: an untrusted producer for bounded-interval certificates

`produceQB e c b1 b2`: `produceQL`'s roots and chains, and R2-H's half-line witnesses for the Möbius transform of
each polynomial. **Not** trusted: `checkedQB` returns a certificate only if `checkRiobooQB` accepts it.
-/

namespace Risch.Analytic.A6r

open Risch Risch.Build

def posWBOf (p : Poly ℚ) (b1 b2 : ℚ) : Option PosWH := posWHOf (moebP p b1 b2) 0 true

def nzWBOf (p : Poly ℚ) (b1 b2 : ℚ) : Option NzWH :=
  match posWBOf p b1 b2 with
  | some w => some ⟨false, w⟩
  | none => (posWBOf (-p) b1 b2).map fun w => ⟨true, w⟩

def condWBOf (b1 b2 : ℚ) : Expr.Cond → Option NzWH
  | .nonzero a => (polyOf a).bind fun p => nzWBOf p b1 b2
  | .logArg a => ((polyOf a).bind fun p => posWBOf p b1 b2).map fun w => ⟨false, w⟩
  | .expArg _ => some ⟨false, ⟨0, ⟨1, []⟩, []⟩⟩

/-- **The producer** (untrusted). -/
def produceQB (e : Expr) {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (b1 b2 : ℚ) :
    Option RiobooCertQB := do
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
  let nzW ← (nonzeroPolysQ d v logs rootW).mapM fun p => nzWBOf p b1 b2
  let condW ← e.conditions.mapM (condWBOf b1 b2)
  pure ⟨d, v, logs, rootW, b1, b2, nzW, condW⟩

def checkedQB (e : Expr) {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (b1 b2 : ℚ) :
    Option RiobooCertQB :=
  (produceQB e c b1 b2).bind fun cert => if checkRiobooQB e c cert then some cert else none

end Risch.Analytic.A6r
