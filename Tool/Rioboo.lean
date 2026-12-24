import Risch.Analytic.RiobooProduceQ
import Tool.RootSums

/-!
# ADR 0070 U3: arctangent forms of root sums, checked by the library (untrusted producer, checked display)

For a rational integrand defined on the whole real line, the tool proposes a whole-line Rioboo certificate
(`RiobooCertQL`, ADR 0069 R2-Q) with **full LogToAtan chains** (Bronstein §2.8, over `ℚ(√d)[x]`), and keeps it only
if the library's checker `checkRiobooQL` accepts it. Then `integrateExpr_lineQ` proves that the real form `H` read
off the certificate,

  `H(t) = v(t) + Σ cᵢ·log|uᵢ(t)| + Σ_{α} (Re α·log‖S(α, t)‖ + Im α·Σₖ arctan Pₖ(t))`,

is an antiderivative of the integrand on all of `ℝ`. The display is rendered from the accepted certificate: the
root terms from its roots `α = a + b√d·i` and its checked chains' arguments `Pₖ`, so the printed formula is `H`.

The producer extends R2-Q's `produceQL` (which makes only one-step chains and witnesses of degree ≤ 2):
- chains by LogToAtan with the extended Euclidean algorithm over `ℚ(√d)[x]`;
- positivity witnesses `c + Σ aᵢ·qᵢ²` by repeated square completion (polynomials of any even degree whose
  completion stays positive, e.g. `x⁴ + 1`, `x⁴ + x² + 1`).

Nothing here is trusted: `checkRiobooQL` decides.
-/

namespace Risch.Tool.Rioboo

open Risch Risch.Build Risch.Analytic.A6r

/-! ## `ℚ(√d)[x]` on coefficient arrays (lowest degree first; an element `(a, b)` is `a + b√d`) -/

abbrev QD := ℚ × ℚ
abbrev QP := Array QD

def qdMul (d : ℚ) (u v : QD) : QD := (u.1 * v.1 + d * u.2 * v.2, u.1 * v.2 + u.2 * v.1)
def qdInv (d : ℚ) (u : QD) : QD := let n := u.1 * u.1 - d * u.2 * u.2; (u.1 / n, -u.2 / n)
def qdZero (u : QD) : Bool := u.1 == 0 && u.2 == 0

def trim (p : QP) : QP := Id.run do
  let mut p := p
  while p.size > 0 && qdZero p.back! do p := p.pop
  return p

def deg (p : QP) : Nat := (trim p).size - 1
def isZero (p : QP) : Bool := (trim p).size == 0
def add (p q : QP) : QP :=
  trim ((List.range (max p.size q.size)).toArray.map fun i =>
    let a := p.getD i (0, 0); let b := q.getD i (0, 0); (a.1 + b.1, a.2 + b.2))
def neg (p : QP) : QP := p.map fun u => (-u.1, -u.2)
def sub (p q : QP) : QP := add p (neg q)
def scale (d : ℚ) (c : QD) (p : QP) : QP := trim (p.map (qdMul d c))
def mul (d : ℚ) (p q : QP) : QP := Id.run do
  if p.size == 0 || q.size == 0 then return #[]
  let mut r : QP := Array.replicate (p.size + q.size - 1) (0, 0)
  for i in [0:p.size] do
    for j in [0:q.size] do
      let t := qdMul d p[i]! q[j]!
      let u := r[i + j]!
      r := r.set! (i + j) (u.1 + t.1, u.2 + t.2)
  return trim r

/-- Division with remainder (`q` nonzero). -/
def divmod (d : ℚ) (p q : QP) : QP × QP := Id.run do
  let q := trim q
  let mut r := trim p
  let mut quo : QP := #[]
  if q.size == 0 then return (#[], r)
  let li := qdInv d q.back!
  while r.size ≥ q.size && r.size > 0 do
    let k := r.size - q.size
    let c := qdMul d r.back! li
    let mono : QP := (Array.replicate k ((0 : ℚ), (0 : ℚ))).push c
    quo := add quo mono
    r := trim (sub r (mul d mono q))
  return (quo, r)

/-- Extended Euclid: `(s, t, g)` with `s·a + t·b = g`, `g` monic. -/
partial def extgcd (d : ℚ) (a b : QP) : QP × QP × QP :=
  let rec go (r0 r1 s0 s1 t0 t1 : QP) : QP × QP × QP :=
    if isZero r1 then
      let li := qdInv d (trim r0).back!
      (scale d li s0, scale d li t0, scale d li r0)
    else
      let (q, r) := divmod d r0 r1
      go r1 r (s1) (sub s0 (mul d q s1)) t1 (sub t0 (mul d q t1))
  go (trim a) (trim b) #[(1, 0)] #[] #[] #[(1, 0)]

def toQPoly (p : QP) : QPoly :=
  (((List.range p.size).map fun i => CompPoly.CPolynomial.C p[i]!.1 * CompPoly.CPolynomial.X ^ i).sum,
   ((List.range p.size).map fun i => CompPoly.CPolynomial.C p[i]!.2 * CompPoly.CPolynomial.X ^ i).sum)

def ofQPoly (u : QPoly) : QP :=
  trim ((List.range (max u.1.natDegree u.2.natDegree + 1)).toArray.map fun i => (u.1.coeff i, u.2.coeff i))

/-- **LogToAtan** (Bronstein §2.8): a chain witness for `(A, B)`, in the checker's language. -/
partial def logToAtan (d : ℚ) (A B : QP) (fuel : Nat := 40) : Option ChainWQ := do
  if fuel == 0 || isZero B then none
  let (q, r) := divmod d A B
  if isZero r then return .div (toQPoly q)
  if deg A < deg B then return .swap (← logToAtan d (neg B) A (fuel - 1))
  -- `B·D − A·C = G`: from `s·B + t·A = G`, `D = s`, `C = −t`
  let (s, t, G) := extgcd d B A
  let D := s
  let C := neg t
  let (qa, ra) := divmod d A G
  let (qb, rb) := divmod d B G
  let (P, rp) := divmod d (add (mul d A D) (mul d B C)) G
  if !(isZero ra && isZero rb && isZero rp) then none
  return .step (toQPoly C) (toQPoly D) (toQPoly G) (toQPoly P) (toQPoly qa) (toQPoly qb)
    (← logToAtan d D C (fuel - 1))

/-! ## Positivity witnesses by repeated square completion -/

/-- `p = c + Σ aᵢ·qᵢ²` with `c > 0`, `aᵢ ≥ 0`, or `none`. At each step, with `p` of even degree `2m` and leading
coefficient `a > 0`, `q` is the monic polynomial of degree `m` whose square agrees with `p/a` in degrees `2m … m`;
the remainder `p − a·q²` has degree below `m` and is completed in turn. -/
partial def posW (p : Poly ℚ) (fuel : Nat := 20) : Option PosW := do
  if fuel == 0 then none
  let n := p.natDegree
  if n == 0 then
    if 0 < p.coeff 0 then return ⟨p.coeff 0, []⟩ else none
  if n % 2 == 1 then none
  let a := p.coeff n
  if a ≤ 0 then none
  let m := n / 2
  -- q = x^m + Σ_{j<m} b_j x^j, from the top coefficients of p/a
  let mut b : Array ℚ := Array.replicate (m + 1) 0
  b := b.set! m 1
  for k in [1:m + 1] do
    -- coefficient of x^(2m−k) in q²: 2·b_{m−k} + Σ_{i=1}^{k−1} b_{m−i}·b_{m−k+i}
    let target := p.coeff (n - k) / a
    let mut acc : ℚ := 0
    for i in [1:k] do acc := acc + b[m - i]! * b[m - k + i]!
    b := b.set! (m - k) ((target - acc) / 2)
  let q : Poly ℚ := ((List.range (m + 1)).map fun j => CompPoly.CPolynomial.C b[j]! * CompPoly.CPolynomial.X ^ j).sum
  let r := p - CompPoly.CPolynomial.C a * (q * q)
  if r = 0 then
    -- `p = a·q²` with `q` positive: from `q = c' + s` (`s = Σ aᵢ·qᵢ²`), `q² = c'² + 2c'·s + s²`
    let w ← posW q (fuel - 1)
    let s : Poly ℚ := (w.sq.map fun (ai, qi) => CompPoly.CPolynomial.C ai * (qi * qi)).sum
    return ⟨a * w.c * w.c, (w.sq.map fun (ai, qi) => (2 * a * w.c * ai, qi)) ++ [(a, s)]⟩
  let w ← posW r (fuel - 1)
  return ⟨w.c, (a, q) :: w.sq⟩

def nzW (p : Poly ℚ) : Option NzW :=
  match posW p with
  | some w => some ⟨false, w⟩
  | none => (posW (-p)).map fun w => ⟨true, w⟩

def condW : Expr.Cond → Option NzW
  | .nonzero a => (polyOf a).bind nzW
  | .logArg a => ((polyOf a).bind posW).map fun w => ⟨false, w⟩
  | .expArg _ => some ⟨false, ⟨1, []⟩⟩

/-! ## The producer, then the library's checker -/

/-- The roots of `R` in `ℚ(√−d)` (one `d` for all its factors), through its factorization over `ℚ`. -/
def rootsBy (R : Poly ℚ) : Option (ℚ × List (ℚ × ℚ)) := do
  if R.natDegree ≤ 2 then return ← rootsQd R
  let fs ← (Risch.AlgC.factorQ R).mapM fun (F, _) => rootsQd F
  let ds := (fs.filter fun (_, rs) => rs.any (·.2 ≠ 0)).map (·.1)
  let d := ds.headD 1
  if !ds.all (· == d) then none
  -- a real factor's roots are `(a, 0)` whatever its own `d`
  pure (d, fs.flatMap (·.2))

/-- **The producer** (untrusted): R2-Q's `produceQL` with full chains and the witnesses above. -/
def produce (e : Expr) {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) : Option RiobooCertQL := do
  let v ← quotN n c.v
  let logs ← c.logs.mapM fun cu => quotN n cu.2
  -- roots factor by factor over ℚ (a quartic product of quadratics with roots in the same ℚ(√−d), e.g. x⁴ + 4)
  let dRoots ← c.roots.mapM fun rs => rootsBy rs.R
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
        logToAtan d (ofQPoly (partAQ d qs r, 0)) (ofQPoly (0, partBQ d qs r))
    pure (⟨qs, rts, chains⟩ : RootWQ)
  let nz ← (nonzeroPolysQ d v logs rootW).mapM nzW
  let cw ← e.conditions.mapM condW
  pure ⟨d, v, logs, rootW, nz, cw⟩

/-- The certificate, only if the library's checker accepts it. -/
def checked (e : Expr) {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) : Option RiobooCertQL :=
  (produce e c).bind fun cert => if checkRiobooQL e c cert then some cert else none

/-! ## Rendering `H` from an accepted certificate -/

/-- `√d = s·√k` with `s` rational and `k` a squarefree natural number (`k = 1`: `√d` is rational). -/
def sqrtParts (d : ℚ) : ℚ × ℕ :=
  let (m, k) := RootSums.sqfDecomp (d.num.natAbs * d.den)
  ((m : ℚ) / d.den, k)

/-- `a + b√d` as an `Expr` coefficient (with its sign when it is a single term). -/
def qdExpr (d : ℚ) (u : QD) : Option (Bool × Expr) :=
  let (s, k) := sqrtParts d
  let b := u.2 * s
  if k = 1 then ratCoef (u.1 + b)
  else
    let r : Expr := RootSums.sqrtE k
    if u.2 == 0 then ratCoef u.1
    else if u.1 == 0 then some (b < 0, if |b| = 1 then r else .mul (.rat |b|) r)
    else some (false, sumE ((ratCoef u.1).toList ++ [(decide (b < 0), if |b| = 1 then r else .mul (.rat |b|) r)]))

/-- A polynomial over `ℚ(√d)` as an `Expr` in `x`. -/
def qpExpr (d : ℚ) (p : QP) : Expr :=
  sumE ((List.range p.size).reverse.filterMap fun k =>
    (qdExpr d p[k]!).map fun (n, c) => (n, monoE c k .x))

/-- One displayed term: its sign and absolute value, and what it is (for merging). -/
structure DTerm where
  coef : QD   -- multiplies the function below
  kind : String   -- "log" (of a positive polynomial), "logabs", "atan"
  arg : QP
  deriving Inhabited

/-- The root terms of `H`: for each root `α = a + b√d·i` of each root sum, `a·log‖S(α)‖` and `b√d·Σ arctan Pₖ`,
merged (a conjugate pair's logs into `a·log(A² + d·B²)`, and arctangents of opposite arguments into one). -/
def rootTerms (cert : RiobooCertQL) : List DTerm := Id.run do
  let d := cert.d
  let mut out : List DTerm := []
  for w in cert.rootW do
    for (r, ch) in w.roots.zip w.chains do
      let A := partAQ d w.qs r
      let B := partBQ d w.qs r
      if r.2 = 0 then
        out := out ++ [{ coef := (r.1, 0), kind := "logabs", arg := ofQPoly (A, 0) }]
      else
        -- ½·log(A² + d·B²) for this root; its conjugate adds the other half
        let N := A * A + CompPoly.CPolynomial.C d * (B * B)
        out := out ++ [{ coef := (r.1 / 2, 0), kind := "log", arg := ofQPoly (N, 0) }]
        let ps := ((checkChainQ d (A, 0) (0, B) ch).getD []).map ofQPoly
        for P in ps do
          -- arctan is odd: normalize the argument's leading coefficient to be positive
          let Pt := trim P
          let flip := match Pt.back? with | some u => u.1 < 0 || (u.1 == 0 && u.2 < 0) | none => false
          out := out ++ [{ coef := (0, if flip then -r.2 else r.2), kind := "atan", arg := if flip then neg Pt else Pt }]
  -- merge equal (kind, arg)
  let mut merged : List DTerm := []
  for t in out do
    match merged.findIdx? (fun u => u.kind == t.kind && u.arg == t.arg) with
    | some i =>
      let u := merged[i]!
      merged := merged.set i { u with coef := (u.coef.1 + t.coef.1, u.coef.2 + t.coef.2) }
    | none => merged := merged ++ [t]
  return merged.filter fun t => !qdZero t.coef

/-- An arctangent's argument in conventional form: its content taken out, `N/L`, `N/√k` or `N/(L·√k)` with `N` a
primitive integer polynomial (`(x + 1)/2`, `(2x + 1)/√3`; the lead, 2026-12-16). -/
def argExpr (d : ℚ) (P : QP) : Expr := Id.run do
  let (s, k) := sqrtParts d
  -- the coefficients as `rational + rational·√k`
  -- (√d rational when k = 1: fold it into the rational part)
  let cs := P.toList.map fun u => if k = 1 then (u.1 + u.2 * s, 0) else (u.1, u.2 * s)
  let rationalOnly := cs.all (·.2 == 0)
  let surdOnly := k ≠ 1 && cs.all (·.1 == 0)
  if !(rationalOnly || surdOnly) then return qpExpr d P
  let qs := cs.map fun u => if rationalOnly then u.1 else u.2
  -- qs = κ·N with N primitive integer
  let L : ℕ := qs.foldl (fun a (x : ℚ) => Nat.lcm a x.den) 1
  let G : ℕ := qs.foldl (fun a (x : ℚ) => Nat.gcd a (x * (L : ℚ)).num.natAbs) 0
  let G := if G = 0 then 1 else G
  let N : Expr := sumE ((List.range qs.length).reverse.filterMap fun i =>
    (ratCoef (qs[i]! * (L : ℚ) / G)).map fun (n, c) => (n, monoE c i .x))
  -- the argument is (G/L)·N (rational) or (G/L)·√k·N = (G·k/L)·N/√k
  if rationalOnly then
    let num : Expr := if G = 1 then N else .mul (.rat G) N
    return if L = 1 then num else .mul num (.inv (.rat L))
  else
    let r : Expr := RootSums.sqrtE k
    let q : ℚ := (G : ℚ) * k / L
    let num : Expr := if q.num.natAbs = 1 then N else .mul (.rat q.num.natAbs) N
    let num : Expr := if q < 0 then .neg num else num
    let den : Expr := if q.den = 1 then r else .mul (.rat q.den) r
    return .mul num (.inv den)

/-- The textbook order: logarithms before arctangents, positive coefficients first (stable otherwise). -/
def ordered (d : ℚ) (ts : List DTerm) : List DTerm :=
  let neg (t : DTerm) : Bool :=
    let fl (q : ℚ) : Float := Float.ofInt q.num / Float.ofNat q.den
    fl t.coef.1 + fl t.coef.2 * Float.sqrt (fl d) < 0
  let key (t : DTerm) : Nat := (if t.kind == "atan" then 2 else 0) + (if neg t then 1 else 0)
  ts.mergeSort fun a b => key a ≤ key b

/-- The root terms (already `ordered`) as text (ASCII, in the variable `v`), each with its sign. -/
def rootTextOf (cert : RiobooCertQL) (ts : List DTerm) (v : String) : List (Bool × String) :=
  ts.filterMap fun t =>
    let argE := if t.kind == "atan" then argExpr cert.d t.arg else qpExpr cert.d t.arg
    let argS := pr (fun _ => false) argE 0 true v
    let fn := match t.kind with
      | "atan" => s!"arctan({argS})"
      | "logabs" => s!"log|{argS}|"
      | _ => s!"log({argS})"
    (qdExpr cert.d t.coef).map fun (neg, c) =>
      (neg, if c == .rat 1 then fn else s!"{pr (fun _ => false) c 2 true v}*{fn}")

/-- The root terms as text (ASCII, in the variable `v`), each with its sign. -/
def rootText (cert : RiobooCertQL) (v : String) : List (Bool × String) :=
  rootTextOf cert (ordered cert.d (rootTerms cert)) v

/-- The root terms as pieces, in `rootText`'s order: sign, coefficient (`none` for 1), kind and argument, for the
final check's tree of the printed form (`Run`, `exprToDAbs`). -/
def rootParts (cert : RiobooCertQL) (ts : List DTerm) : List (Bool × Option Expr × String × Expr) :=
  ts.filterMap fun t =>
    let argE := if t.kind == "atan" then argExpr cert.d t.arg else qpExpr cert.d t.arg
    (qdExpr cert.d t.coef).map fun (neg, c) => (neg, if c == .rat 1 then none else some c, t.kind, argE)

/-! ## Certifiers: one entry per kind of library certificate

`certify` tries them in order. Each one proposes a certificate, has the library's checker accept it, and returns the
real form's root terms (rendered from the accepted certificate) and the theorem that covers it. Today there is one,
the whole-line certificate of R2-Q (`checkRiobooQL`, `integrateExpr_lineQ`). The analytic session's planned
extensions (half-line intervals between real poles; roots in biquadratic fields such as `ℚ(√2, i)`) each become one
more entry here, with no change to the display or the run (the lead, 2026-12-16). -/

/-- What a certifier gives: the root terms as text, with their signs, and the covering theorem's name. -/
structure Certified where
  rootText : List (Bool × String)
  /-- the same terms as pieces (`rootParts`) -/
  rootParts : List (Bool × Option Expr × String × Expr) := []
  theorem_ : String
  /-- a note for `--details` -/
  how : String

/-- **The whole-line certifier** (R2-Q): for an integrand defined on all of `ℝ` (`whole`). -/
def wholeLine (e : Expr) {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (v : String) (whole : Bool) :
    Option Certified :=
  if !whole then none else
  (checked e c).map fun cert =>
    -- the root terms computed once (their arithmetic is the expensive part for large constants)
    let ts := ordered cert.d (rootTerms cert)
    { rootText := rootTextOf cert ts v, rootParts := rootParts cert ts, theorem_ := "Risch.Analytic.A6r.integrateExpr_lineQ",
      -- the field: ℚ when d = 1 (the lead, 2026-12-18: not "Q(sqrt 1)")
      how := s!"whole-line Rioboo certificate over {if cert.d == 1 then "ℚ" else s!"Q(sqrt {cert.d})"} accepted by checkRiobooQL" }

/-- **Certify** a root-sum answer's real form: the first certifier that succeeds. -/
def certify (e : Expr) {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (v : String) (whole : Bool) :
    Option Certified :=
  if c.roots.isEmpty then none else
  [wholeLine e c v whole].findSome? id

/-- `u` with `√d` folded in when `d` is a rational square (`ℚ(√1) = ℚ`: the certificate may use `d = 1`). -/
def foldSq (d : ℚ) (u : QD) : QD :=
  let r := mkRat (Int.sqrt d.num) (Nat.sqrt d.den)
  if 0 ≤ d && r * r == d then (u.1 + u.2 * r, 0) else u

/-- **The period over `π`** (U4): the change of the real form `H` from `t = −∞` to `t = +∞`, divided by `π`. Only
the arctangents change (`trig_period_rioboo`): `c·arctan P` changes by `c·π·oddSign P` (the sign of `P`'s leading
coefficient when its degree is odd, else `0`). With the field's `d`. -/
def periodOverPi (e : Expr) {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) : Option (ℚ × QD) :=
  (checked e c).map fun cert =>
    let fl (q : ℚ) : Float := Float.ofInt q.num / Float.ofNat q.den
    let sgn (u : QD) : ℚ := let v := fl u.1 + fl u.2 * Float.sqrt (fl cert.d); if v > 0 then 1 else if v < 0 then -1 else 0
    let tot := (rootTerms cert).foldl (fun acc t =>
      if t.kind != "atan" then acc else
      let P := trim t.arg
      if P.size % 2 == 0 then   -- odd degree (size = degree + 1)
        let s := sgn P[P.size - 1]!
        (acc.1 + s * t.coef.1, acc.2 + s * t.coef.2)
      else acc) ((0 : ℚ), (0 : ℚ))
    (cert.d, foldSq cert.d tot)

/-- The term `c·arctan(t)` of the real form (argument exactly the variable, `c` rational), if there is one: `c` and
the term's text as `rootText` prints it in `ŧ` (U4's simplification `c·arctan(tan y) + c·π·⌊…⌋ = c·y`). -/
def rationalAtanT (e : Expr) {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) : Option (ℚ × String) :=
  (checked e c).bind fun cert =>
    let ts := ordered cert.d (rootTerms cert)
    let txts := rootText cert "ŧ"
    ((ts.zip txts).find? fun (t, _) => t.kind == "atan" && trim (t.arg.map (foldSq cert.d)) == #[(0, 0), (1, 0)] &&
        (foldSq cert.d t.coef).2 == 0).map
      fun (t, (neg, txt)) => ((foldSq cert.d t.coef).1, (if neg then "- " else "+ ") ++ txt)

end Risch.Tool.Rioboo
