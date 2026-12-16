import Risch.Analytic.RiobooCheckQ

/-!
# ADR 0069 R2-Q: corpus measurement (untrusted producer; every certificate is re-checked by `checkRiobooQ`)

As `CorpusR2.lean` (R2's measurement), with roots of a quadratic `R` in `ℚ(√−d)` (`d = −disc`, roots
`−b/2a ± (1/2a)·√d·i`) and chains over `ℚ(√d)[x]` (one `div` step when `B′` is a nonzero constant; otherwise the
producer refuses). Correctness run (`lake env lean`, no lock).
-/

open Risch Risch.Build Risch.Analytic Risch.Analytic.A6r

namespace Risch.Analytic.A6r.CorpusR2Q

/-- A level-`n` element that is a rational constant. -/
def ratOf? : (n : ℕ) → Lvl n → Option ℚ
  | 0, z =>
    let f : Frac ℚ := z
    if f.1.num.natDegree = 0 ∧ f.1.den.natDegree = 0 ∧ f.1.den.coeff 0 ≠ 0 then
      some (f.1.num.coeff 0 / f.1.den.coeff 0) else none
  | n + 1, z =>
    let f : Frac (Lvl n) := z
    if f.1.num.natDegree = 0 ∧ f.1.den.natDegree = 0 ∧ f.1.den.coeff 0 ≠ 0 then
      ratOf? n (f.1.num.coeff 0 / f.1.den.coeff 0) else none

/-- A polynomial with rational coefficients, from a list of level-`n` coefficients. -/
def polyOfCoeffs {n : ℕ} (cs : List (Lvl n)) : Option (Poly ℚ) := do
  let qs ← cs.mapM (ratOf? n)
  pure ((qs.zipIdx.map fun (q, k) => CompPoly.CPolynomial.C q * CompPoly.CPolynomial.X ^ k).sum)

/-- An element as a quotient of polynomials (rational coefficients) in the top generator (`x` at level 0). -/
def quotOf? : (n : ℕ) → Lvl n → Option (Poly ℚ × Poly ℚ)
  | 0, z =>
    let f : Frac ℚ := z
    some (f.1.num, f.1.den)
  | n + 1, z => do
    let f : Frac (Lvl n) := z
    let a ← polyOfCoeffs ((List.range (f.1.num.natDegree + 1)).map f.1.num.coeff)
    let b ← polyOfCoeffs ((List.range (f.1.den.natDegree + 1)).map f.1.den.coeff)
    pure (a, b)

/-- The top generator of level `n` (`x` at level 0). -/
def topGen : (n : ℕ) → Lvl n
  | 0 => Lvl.x 0
  | n + 1 => Lvl.t n

/-- A rational square root, if any. -/
def ratSqrt? (q : ℚ) : Option ℚ :=
  let r := mkRat (Int.sqrt q.num) (Nat.sqrt q.den)
  if 0 ≤ q ∧ r * r = q then some r else none

/-- The roots of a quadratic `R` with negative discriminant in `ℚ(√−d)`, `d = −disc`; rational roots otherwise. -/
def rootsQd? (R : Poly ℚ) : Option (ℚ × List (ℚ × ℚ)) :=
  match R.natDegree with
  | 1 => some (1, [(-(R.coeff 0) / R.coeff 1, 0)])
  | 2 =>
    let a := R.coeff 2; let b := R.coeff 1; let c := R.coeff 0
    let disc := b * b - 4 * a * c
    if disc < 0 then some (-disc, [(-b / (2 * a), 1 / (2 * a)), (-b / (2 * a), -1 / (2 * a))]) else
      (ratSqrt? disc).map fun s => (1, [((-b + s) / (2 * a), 0), ((-b - s) / (2 * a), 0)])
  | _ => none

def ptsN (l u : ℚ) (N : ℕ) : List ℚ := (List.range (N + 1)).map fun i => l + (u - l) * i / N

def notTop : String := "generator is not the top generator"

def build (_e : Expr) {n : ℕ} (vals : List (ℕ × Lvl n)) {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f)
    (gen : Option ℕ) (l u : ℚ) (N : ℕ) : Except String RiobooCertQ := do
  let θ := genElt vals gen
  unless decide (θ = topGen n) do throw notTop
  let v ← (quotOf? n c.v).elim (throw "v not rational in the generator") pure
  let logs ← c.logs.mapM fun cu => (quotOf? n cu.2).elim (throw "log argument not rational in the generator") pure
  let dRoots ← c.roots.mapM fun rs => (rootsQd? rs.R).elim (throw s!"R of degree {rs.R.natDegree}") pure
  let d := (dRoots.head?.map (·.1)).getD 1
  unless dRoots.all (fun p => p.1 = d || p.2.all (·.2 = 0)) do throw "root sums in different quadratic fields"
  let rootW ← (c.roots.zip dRoots).mapM fun (rs, dr) => do
    let qs ← (List.range (rs.S.natDegree + 1)).mapM fun k =>
      match quotOf? n (rs.S.coeff k) with
      | some (q, dd) =>
          if dd.natDegree = 0 ∧ dd.coeff 0 ≠ 0 then pure (CompPoly.CPolynomial.C (1 / dd.coeff 0) * q)
          else throw "S coefficient not polynomial in the generator"
      | none => throw "S coefficient not polynomial in the generator"
    let rts := dr.2
    let chains ← rts.mapM fun r =>
      if r.2 = 0 then pure (ChainWQ.div 0) else
        let A := partAQ d qs r
        let B := partBQ d qs r
        if B.natDegree = 0 ∧ B.coeff 0 ≠ 0 then
          pure (ChainWQ.div (0, CompPoly.CPolynomial.C (1 / (d * B.coeff 0)) * A))
        else throw "B' not constant (no chain from this producer)"
    pure ⟨qs, rts, chains⟩
  pure ⟨d, gen, v, logs, rootW, l, u, ptsN l u N, 30⟩

def measure (id : String) (e : Expr) (a b l u : ℚ) : String :=
  match integrateExpr e with
  | .ran _ o _ (.integral c _) =>
    let gens : List (Option ℕ) := none :: (List.range o.vals.length).map some
    let tries := gens.filterMap fun gen => match build e o.vals c gen l u 16 with
      | .ok cert => some (gen, cert)
      | .error _ => none
    let reasons := gens.map fun gen => match build e o.vals c gen l u 16 with
      | .ok _ => "ok" | .error r => r
    match tries.head? with
    | none =>
      let r := (reasons.filter (· ≠ notTop)).head?.getD "no generator names the top generator"
      s!"{id}: n={o.n} refused by the producer: {r}"
    | some (gen, cert) =>
      match ([16, 64, 256, 1024] : List ℕ).find? (fun N => checkRiobooQ e o.vals c { cert with pts := ptsN l u N } a b) with
      | some N => s!"{id}: n={o.n} ACCEPTED (d = {cert.d}, gen {gen}, {N} pieces of [{l}, {u}], integral over [{a}, {b}])"
      | none => s!"{id}: n={o.n} producer certificate refused by checkRiobooQ at up to 1024 pieces"
  | _ => s!"{id}: not an integral answer"

def X : Expr := .x
def q (r : ℚ) : Expr := .rat r
def ex (a : Expr) : Expr := .exp a
def lg (a : Expr) : Expr := .log a
def mu (a b : Expr) : Expr := .mul a b
def ad (a b : Expr) : Expr := .add a b
def iv (a : Expr) : Expr := .inv a
def pw (a : Expr) (k : ℤ) : Expr := .zpow a k



#eval measure "R-exp-81" (mu (ex X) (iv (ad (ex (mu (q 2) X)) (q 1)))) (-1) 1 (-3/2) (3/2)
#eval measure "R-exp-1048" (mu (ex X) (iv (ad (ex (mu (q 2) X)) (q 4)))) (-1) 1 (-3/2) (3/2)
#eval measure "R-exp-1066" (mu (ex (mu (q 2) X)) (iv (ad (ex (mu (q 4) X)) (q 1)))) (-1) 1 (-3/2) (3/2)
#eval measure "R-exp-1076" (mu (ex X) (iv (ad (ex (mu (q 2) X)) (q 1)))) (-1) 1 (-3/2) (3/2)
#eval measure "R-exp-1085" (mu (mu X (ex (pw X 2))) (iv (ad (ex (mu (q 2) (pw X 2))) (q 1)))) (-1) 1 (-3/2) (3/2)
#eval measure "R-exp-1095" (mu (ex (mu (q 5) X)) (iv (ad (ex (mu (q 10) X)) (q 1)))) (-1) 1 (-3/2) (3/2)
#eval measure "R-exp-1128" (mu (ex X) (mu (q 2) (iv (ad (ex (ex X)) (ex (mu (q (-1)) (ex X))))))) (-1) 1 (-3/2) (3/2)
#eval measure "R-exp-1202" (iv (ad (ex X) (ex (mu (q (-1)) X)))) (-1) 1 (-3/2) (3/2)
#eval measure "R-log-274" (iv (mu X (ad (pw (lg X) 2) (q 1)))) 1 2 (1/2) (5/2)
#eval measure "R-exp-803" (iv (ad (ad (ex (mu (q 2) X)) (mu (q 3) (ex X))) (q 3))) (-1) 1 (-3/2) (3/2)
#eval measure "R-log-166" (lg (ad (ad (pw X 2) X) (q 1))) (-1) 1 (-3/2) (3/2)
#eval measure "R-log-278" (iv (mu X (ad (mu (q 3) (pw (lg (mu (q 6) X)) 3)) (q 2)))) 1 2 (1/2) (5/2)
#eval measure "R-log-484" (lg (ad (pw X 3) X)) 1 2 (1/2) (5/2)
#eval measure "R-log-511" (iv (ad (ad (mu X (pw (lg (mu (q 7) X)) 2)) (mu X (lg (mu (q 7) X)))) X)) 1 2 (1/2) (5/2)
#eval measure "R-log-513" (mu (ad (lg (mu (q 3) X)) (q (-1))) (iv (mu X (ad (ad (pw (lg (mu (q 3) X)) 2)
  (mu (q (-1)) (lg (mu (q 3) X)))) (q 1))))) 1 2 (1/2) (5/2)
#eval measure "R-log-514" (mu (ad (pw (lg (mu (q 3) X)) 2) (q (-1))) (iv (ad (mu X (pw (lg (mu (q 3) X)) 3)) X))) 1 2
  (1/2) (5/2)
#eval measure "R-log-515" (mu (ad (pw (lg (mu (q 3) X)) 2) (q (-1))) (iv (ad (ad (mu X (pw (lg (mu (q 3) X)) 2))
  (mu X (lg (mu (q 3) X)))) X))) 1 2 (1/2) (5/2)
#eval measure "R-log-532" (mu (lg (mu (ad (q 1) (mu (q (-1)) (pw (ad X (q (-1))) 2))) (iv (ad (pw (ad X (q (-1))) 2)
  (q 1))))) (iv (pw X 2))) (3/4) (5/4) (1/2) (3/2)
#eval measure "R-log-537" (mu (lg (mu (ad (q 1) (mu (q (-1)) (pw X 2))) (iv (ad (pw X 2) (q 1))))) (iv (pw (ad X (q 1)) 2)))
  (-1/4) (1/4) (-1/2) (1/2)

end Risch.Analytic.A6r.CorpusR2Q
