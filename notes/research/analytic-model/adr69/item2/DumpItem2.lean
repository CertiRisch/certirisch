import Risch.Analytic.RiobooCheck

/-!
# ADR 0069 R2: corpus measurement (untrusted producer; every certificate is re-checked by `checkRioboo`)

The 19 `integrateExpr` answers with non-real root pairs (A6 scoping report §4, `corpus/explog_expr_results.json`):
for each, the run's own certificate, an untrusted producer for a Rioboo certificate (generator search, witnesses in
the top generator, roots of `R` in `ℚ(i)` when they exist, chains by extended Euclid, a uniform subdivision tried at
16, 64, 256, 1024 pieces), and `checkRioboo`'s verdict. Run with `lake env lean` (correctness run, no lock).
-/

open Risch Risch.Build Risch.Analytic Risch.Analytic.A6r

namespace Risch.Analytic.A6r.CorpusR2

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

/-- The roots of `R` in `ℚ(i)` (degree 1 or 2), if they lie there. -/
def rootsQi? (R : Poly ℚ) : Option (List (ℚ × ℚ)) :=
  match R.natDegree with
  | 1 => some [(-(R.coeff 0) / R.coeff 1, 0)]
  | 2 =>
    let a := R.coeff 2; let b := R.coeff 1; let c := R.coeff 0
    let d := b * b - 4 * a * c
    if 0 ≤ d then do let s ← ratSqrt? d; pure [((-b + s) / (2 * a), 0), ((-b - s) / (2 * a), 0)]
    else do let s ← ratSqrt? (-d); pure [(-b / (2 * a), s / (2 * a)), (-b / (2 * a), -s / (2 * a))]
  | _ => none

/-- `LogToAtan` (Bronstein p. 63) with witnesses, by extended Euclid (untrusted; the checker re-checks). -/
def logToAtan : ℕ → Poly ℚ → Poly ℚ → Option ChainW
  | 0, _, _ => none
  | fuel + 1, A, B =>
    if B = 0 then none else
    let q := CompPoly.CPolynomial.divR A B
    if q * B = A then some (.div q) else
    if A.natDegree < B.natDegree then (logToAtan fuel (-B) A).map .swap else
    let w := Risch.Run.gcdWit A B
    let C := -w.s
    let D := w.t
    let P := CompPoly.CPolynomial.divR (A * D + B * C) w.g
    (logToAtan fuel D C).map (.step C D w.g P w.qa w.qb)

def ptsN (l u : ℚ) (N : ℕ) : List ℚ := (List.range (N + 1)).map fun i => l + (u - l) * i / N

/-- The producer for one generator choice; `none` with a reason on failure. -/
def notTop : String := "generator is not the top generator"

def build (_e : Expr) {n : ℕ} (vals : List (ℕ × Lvl n)) {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f)
    (gen : Option ℕ) (l u : ℚ) (N : ℕ) : Except String RiobooCert := do
  let θ := genElt vals gen
  unless decide (θ = topGen n) do throw notTop
  let v ← (quotOf? n c.v).elim (throw "v not rational in the generator") pure
  let logs ← c.logs.mapM fun cu => (quotOf? n cu.2).elim (throw "log argument not rational in the generator") pure
  let rootW ← c.roots.mapM fun rs => do
    let qs ← (List.range (rs.S.natDegree + 1)).mapM fun k =>
      match quotOf? n (rs.S.coeff k) with
      | some (q, d) =>
          if d.natDegree = 0 ∧ d.coeff 0 ≠ 0 then pure (CompPoly.CPolynomial.C (1 / d.coeff 0) * q)
          else throw "S coefficient not polynomial in the generator"
      | none => throw "S coefficient not polynomial in the generator"
    let rts ← (rootsQi? rs.R).elim (throw s!"roots of R (degree {rs.R.natDegree}) not in Q(i)") pure
    let chains ← rts.mapM fun r =>
      if r.2 = 0 then pure (ChainW.div 0) else
        (logToAtan 64 (partA qs r) (partB qs r)).elim (throw "no chain") pure
    pure ⟨qs, rts, chains⟩
  pure ⟨gen, v, logs, rootW, l, u, ptsN l u N, 30⟩

def pl (p : Poly ℚ) : List ℚ := (List.range (p.natDegree + 1)).map p.coeff

/-- Item-2 measurement dump: the generator, and the polynomials `checkRioboo` requires root-free, split into those the
extension drops (type i) and keeps (type ii: `A² + B²`). -/
def dump (id : String) (e : Expr) (l u : ℚ) : String :=
  match integrateExpr e with
  | .ran _ o _ (.integral c _) =>
    let gens : List (Option ℕ) := none :: (List.range o.vals.length).map some
    match (gens.filterMap fun gen => match build e o.vals c gen l u 16 with
      | .ok cert => some (gen, cert) | .error _ => none).head? with
    | none => s!"{id}|none"
    | some (gen, cert) =>
      let g := match gen with | none => "x" | some k => reprStr (genExpr e o.vals (some k))
      let t1 : List (String × List ℚ) := [("vden", pl cert.v.2)] ++
        cert.logs.flatMap (fun w => [("lognum", pl w.1), ("logden", pl w.2)]) ++
        cert.rootW.flatMap fun w => (w.roots.filter (·.2 = 0)).map fun r => ("Sreal", pl (partA w.qs r))
      let t2 : List (String × List ℚ) := cert.rootW.flatMap fun w => (w.roots.filter (·.2 ≠ 0)).map fun r =>
        ("A2B2", pl (partA w.qs r * partA w.qs r + partB w.qs r * partB w.qs r))
      s!"{id}|{g}|{t1}|{t2}"
  | _ => s!"{id}|not integral"

def X : Expr := .x
def q (r : ℚ) : Expr := .rat r
def ex (a : Expr) : Expr := .exp a
def lg (a : Expr) : Expr := .log a
def mu (a b : Expr) : Expr := .mul a b
def ad (a b : Expr) : Expr := .add a b
def iv (a : Expr) : Expr := .inv a
def pw (a : Expr) (k : ℤ) : Expr := .zpow a k


/-- Item-2 measurement for the refused entries: `v`'s denominator and the log arguments, in the top generator where
they are rational there; `S`'s coefficients' denominators. -/
def dump2 (id : String) (e : Expr) : String :=
  match integrateExpr e with
  | .ran _ o _ (.integral c _) =>
    let vq := (quotOf? o.n c.v).map fun p => pl p.2
    let lq := c.logs.map fun cu => (quotOf? o.n cu.2).map fun p => (pl p.1, pl p.2)
    s!"{id}|n={o.n}|vden {vq}|logs {lq}|roots {c.roots.length}"
  | _ => s!"{id}|not integral"

#eval dump2 "R-exp-803" (iv (ad (ad (ex (mu (q 2) X)) (mu (q 3) (ex X))) (q 3)))
#eval dump2 "R-log-166" (lg (ad (ad (pw X 2) X) (q 1)))
#eval dump2 "R-log-278" (iv (mu X (ad (mu (q 3) (pw (lg (mu (q 6) X)) 3)) (q 2))))
#eval dump2 "R-log-484" (lg (ad (pw X 3) X))
#eval dump2 "R-log-511" (iv (ad (ad (mu X (pw (lg (mu (q 7) X)) 2)) (mu X (lg (mu (q 7) X)))) X))
#eval dump2 "R-log-513" (mu (ad (lg (mu (q 3) X)) (q (-1))) (iv (mu X (ad (ad (pw (lg (mu (q 3) X)) 2)
  (mu (q (-1)) (lg (mu (q 3) X)))) (q 1)))))
#eval dump2 "R-log-514" (mu (ad (pw (lg (mu (q 3) X)) 2) (q (-1))) (iv (ad (mu X (pw (lg (mu (q 3) X)) 3)) X))) 1 2
  (1/2) (5/2)
#eval measure "R-log-515" (mu (ad (pw (lg (mu (q 3) X)) 2) (q (-1))) (iv (ad (ad (mu X (pw (lg (mu (q 3) X)) 2))
  (mu X (lg (mu (q 3) X)))) X)))
#eval dump2 "R-log-532" (mu (lg (mu (ad (q 1) (mu (q (-1)) (pw (ad X (q (-1))) 2))) (iv (ad (pw (ad X (q (-1))) 2)
  (q 1))))) (iv (pw X 2)))
#eval dump2 "R-log-537" (mu (lg (mu (ad (q 1) (mu (q (-1)) (pw X 2))) (iv (ad (pw X 2) (q 1))))) (iv (pw (ad X (q 1)) 2)))
 

#eval dump "R-exp-81" (mu (ex X) (iv (ad (ex (mu (q 2) X)) (q 1)))) (-3/2) (3/2)
#eval dump "R-exp-1048" (mu (ex X) (iv (ad (ex (mu (q 2) X)) (q 4)))) (-3/2) (3/2)
#eval dump "R-exp-1066" (mu (ex (mu (q 2) X)) (iv (ad (ex (mu (q 4) X)) (q 1)))) (-3/2) (3/2)
#eval dump "R-exp-1076" (mu (ex X) (iv (ad (ex (mu (q 2) X)) (q 1)))) (-3/2) (3/2)
#eval dump "R-exp-1085" (mu (mu X (ex (pw X 2))) (iv (ad (ex (mu (q 2) (pw X 2))) (q 1)))) (-3/2) (3/2)
#eval dump "R-exp-1095" (mu (ex (mu (q 5) X)) (iv (ad (ex (mu (q 10) X)) (q 1)))) (-3/2) (3/2)
#eval dump "R-exp-1128" (mu (ex X) (mu (q 2) (iv (ad (ex (ex X)) (ex (mu (q (-1)) (ex X))))))) (-3/2) (3/2)
#eval dump "R-exp-1202" (iv (ad (ex X) (ex (mu (q (-1)) X)))) (-3/2) (3/2)
#eval dump "R-log-274" (iv (mu X (ad (pw (lg X) 2) (q 1)))) (1/2) (5/2)

def showL {n : ℕ} (a : Lvl n) : String :=
  match n, a with
  | 0, z => let f : Frac ℚ := z; s!"({pl f.1.num})/({pl f.1.den})"
  | n + 1, z => let f : Frac (Lvl n) := z
      s!"[{(List.range (f.1.num.natDegree + 1)).map fun k => showL (f.1.num.coeff k)}]/[{(List.range (f.1.den.natDegree + 1)).map fun k => showL (f.1.den.coeff k)}]"

def dump3 (id : String) (e : Expr) : String :=
  match integrateExpr e with
  | .ran _ o _ (.integral c _) =>
    s!"{id}|vals {o.vals.map (·.1)}|v {showL c.v}|logs {c.logs.map fun cu => (cu.1, showL cu.2)}"
  | _ => s!"{id}|not integral"

#eval dump2 "R-log-514" (mu (ad (pw (lg (mu (q 3) X)) 2) (q (-1))) (iv (ad (mu X (pw (lg (mu (q 3) X)) 3)) X)))
#eval dump2 "R-log-515" (mu (ad (pw (lg (mu (q 3) X)) 2) (q (-1))) (iv (ad (ad (mu X (pw (lg (mu (q 3) X)) 2))
  (mu X (lg (mu (q 3) X)))) X)))
#eval dump3 "R-log-532" (mu (lg (mu (ad (q 1) (mu (q (-1)) (pw (ad X (q (-1))) 2))) (iv (ad (pw (ad X (q (-1))) 2)
  (q 1))))) (iv (pw X 2)))
#eval dump3 "R-log-537" (mu (lg (mu (ad (q 1) (mu (q (-1)) (pw X 2))) (iv (ad (pw X 2) (q 1))))) (iv (pw (ad X (q 1)) 2)))
#eval dump3 "R-log-515" (mu (ad (pw (lg (mu (q 3) X)) 2) (q (-1))) (iv (ad (ad (mu X (pw (lg (mu (q 3) X)) 2))
  (mu X (lg (mu (q 3) X)))) X)))
#eval dump3 "R-log-166" (lg (ad (ad (pw X 2) X) (q 1)))
#eval dump3 "R-log-484" (lg (ad (pw X 3) X))
#eval dump3 "R-exp-803" (iv (ad (ad (ex (mu (q 2) X)) (mu (q 3) (ex X))) (q 3)))

end Risch.Analytic.A6r.CorpusR2
