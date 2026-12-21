import Tool.Routed
import Tool.DispCheck
import Tool.Prod.G0
import Risch.Const.Quadratic
import Risch.HypK.LogCert

/-!
# ADR 0070 U6 (§14.9, item 2): routed radical answers in textbook shape

A routed answer is a certificate in the coordinate `t`. Printed by `t ↦ Σ coordᵢ·yⁱ` (`Tool/Routed.lean`) it is correct
but long (`sqrt(1-x^2)` came out as a rational function of `(√(1 − x²) − 1)/x` plus an arctangent). Here every piece is
rewritten **in the function field** `ℚ(u)(√d, y)`, `y² = a`, by general rules (not per-shape cases), and printed from
there. Untrusted display code: the whole printed formula still passes DispCheck (its derivative against the input) and
the round trip before it is shown, and otherwise the plain substitution is printed (`Tool/Run.lean`).

**The rules** (each an identity up to a constant on each interval; listed for U12 to prove, ADR 0070 §14.10):
- **RD1, the algebraic part in the function field.** `v(t)` with `t = Σ coordᵢ·yⁱ` is evaluated in
  `ℚ(u)[ω, y]/(ω² − d, y² − a)` and printed in its normal form `A + B·y` (`+ √d·(…)` over `ℚ(√d)`, `d > 0`).
- **RD2, logarithms.** `c·log w` with `w = A + B·y`: denominators cleared and split off (`log(N/D) = log N − log D`),
  the common polynomial factor of `A` and `B` split off, constant factors dropped (`log|k·w| = log|w| + const`), the
  sign dropped (`log|−w| = log|w|`), and when the norm `A² − B²·a` is a constant, a negative coefficient moved to the
  conjugate (`−c·log|A + By| = c·log|A − By| + const`). Equal arguments are combined.
- **RD3, arctangents.** `arctan z = −arctan(1/z) + const` (reciprocal), `c·arctan z = (c/2)·arctan(2z/(1 − z²)) +
  const` (double angle), `arctan(−z) = −arctan z`; the shortest form reached in two steps is kept.
- **RD4, arcsine.** `arctan z = arcsin L + const` when `L² = z²/(1 + z²)` is a square `R²` in `ℚ(u)` (`L = ±R`, the sign of
  `z`) or a polynomial (`L = ±√(L²)`).
- **RD5, `ℚ(√d)` with `d < 0` (G0K).** `c·log w`, `c = c₀ + c₁ω`, `w = W₀ + ω·W₁`, `ω = i√|d|`: the real part
  `(c₀/2)·log(W₀² − d·W₁²) − c₁√|d|·arctan(√|d|·W₁/W₀)`; the algebraic part's real part `p + r·y` (the antiderivative is
  real up to a constant, so its real part is one).
-/

namespace Risch.Tool.RadDisplay

open Risch Risch.Build Risch.Tool

abbrev Q0 := Lvl 0

/-- `p + q·ω + (r + s·ω)·y` over `ℚ(u)`: `ω² = d`, `y² = a`. -/
structure E where
  p : Q0 := 0
  q : Q0 := 0
  r : Q0 := 0
  s : Q0 := 0

/-- The field: `ω² = d` (`d = 0` when there is no `ω`), `y² = a`. -/
structure Ctx where
  d : ℚ := 0
  a : Q0

namespace E

def c (v : Q0) : E := { p := v }
def zero : E := {}
def one : E := c 1
def yE : E := { r := 1 }
def beq (x z : E) : Bool := decide (x.p = z.p ∧ x.q = z.q ∧ x.r = z.r ∧ x.s = z.s)
def isZero (x : E) : Bool := x.beq zero
def add (x z : E) : E := ⟨x.p + z.p, x.q + z.q, x.r + z.r, x.s + z.s⟩
def neg (x : E) : E := ⟨-x.p, -x.q, -x.r, -x.s⟩
def smul (k : Q0) (x : E) : E := ⟨k * x.p, k * x.q, k * x.r, k * x.s⟩
def conjY (x : E) : E := ⟨x.p, x.q, -x.r, -x.s⟩
/-- `ω`-free (a real element of `ℚ(u)(y)`). -/
def wFree (x : E) : Bool := decide (x.q = 0 ∧ x.s = 0)
/-- In `ℚ(u)`. -/
def isRat (x : E) : Bool := decide (x.q = 0 ∧ x.r = 0 ∧ x.s = 0)

def mul (C : Ctx) (x z : E) : E :=
  let d : Q0 := (C.d : Q0)
  let a := C.a
  ⟨x.p * z.p + d * x.q * z.q + a * x.r * z.r + a * d * x.s * z.s,
   x.p * z.q + x.q * z.p + a * (x.r * z.s + x.s * z.r),
   x.p * z.r + x.r * z.p + d * (x.q * z.s + x.s * z.q),
   x.p * z.s + x.s * z.p + x.q * z.r + x.r * z.q⟩

/-- `x⁻¹ = conj_y(x)·(P − Qω)/(P² − dQ²)`, `x·conj_y(x) = P + Qω`. -/
def inv (C : Ctx) (x : E) : Option E :=
  let d : Q0 := (C.d : Q0)
  let a := C.a
  let P := x.p * x.p + d * x.q * x.q - a * x.r * x.r - a * d * x.s * x.s
  let Q := 2 * x.p * x.q - 2 * a * x.r * x.s
  let N := P * P - d * Q * Q
  if N = 0 then none else some (mul C (conjY x) ⟨P / N, -Q / N, 0, 0⟩)

def pow (C : Ctx) (x : E) : ℕ → E
  | 0 => one
  | k + 1 => mul C (pow C x k) x

end E

/-- `√σ·w`, `σ` a squarefree natural number (`1`: rational). -/
structure SE where
  σ : ℕ := 1
  w : E

/-- `√(num/den)` = `(m/den)·√σ'` with `σ'` squarefree. -/
def sqrtSplit (q : ℚ) : ℚ × ℕ :=
  let (m, d) := RootSums.sqfDecomp (q.num.toNat * q.den)
  ((m : ℚ) / q.den, d)

def SE.mul (C : Ctx) (x z : SE) : SE :=
  let (k, σ) := sqrtSplit ((x.σ : ℚ) * z.σ)
  ⟨σ, E.smul (k : Q0) (E.mul C x.w z.w)⟩

def SE.inv (C : Ctx) (x : SE) : Option SE :=
  (E.inv C (E.smul ((x.σ : ℚ) : Q0) x.w)).map fun w => ⟨x.σ, w⟩

/-- A constant (rational) `SE`. -/
def SE.const? (x : SE) : Option ℚ :=
  if x.w.isRat then
    let f := (show Frac ℚ from x.w.p).1
    if f.num.natDegree = 0 && f.den.natDegree = 0 then some (f.num.coeff 0 / f.den.coeff 0) else none
  else none

/-- An expression in `t` (constants may hold `√c`) as `√σ·w`, `t ↦ tE`. `none` for `exp`/`log` other than `√c`. -/
partial def ofExpr (C : Ctx) (tE : E) : Expr → Option SE
  | .x => some ⟨1, tE⟩
  | .rat q => some ⟨1, E.c (q : Q0)⟩
  | .add a b => do
    let A ← ofExpr C tE a
    let B ← ofExpr C tE b
    if A.σ = B.σ then pure ⟨A.σ, E.add A.w B.w⟩
    else if A.w.isZero then pure B else if B.w.isZero then pure A else none
  | .neg a => do let A ← ofExpr C tE a; pure ⟨A.σ, E.neg A.w⟩
  | .mul a b => do pure (SE.mul C (← ofExpr C tE a) (← ofExpr C tE b))
  | .inv a => do SE.inv C (← ofExpr C tE a)
  | .zpow a k => do
    let A ← ofExpr C tE a
    let P : SE := (List.range k.natAbs).foldl (fun acc _ => SE.mul C acc A) ⟨1, E.one⟩
    if k ≥ 0 then pure P else SE.inv C P
  | .exp (.mul (.rat h) (.log (.rat c))) =>
    if h = 1 / 2 && c > 0 then
      let (k, σ) := sqrtSplit c
      some ⟨σ, E.c (k : Q0)⟩
    else none
  | _ => none

/-! ## Printing -/

/-- **RD6.** A rational function of `u` as an expression in `x` (`u = x`, `θ₀ = exp(q·x)` or `log x`), its denominator
written as a product of powers of primitive integer polynomials (`(2x + 3)⁷`, not its expansion). -/
def exprOf (u : Expr) (v : Q0) : Expr :=
  let F := (show Frac ℚ from v).1
  -- only denominators of degree ≤ 12 are factored (a degree-24 one with large coefficients took minutes, §14.12)
  if F.den.natDegree = 0 || F.den.natDegree > 12 then Routed.substX u (toExpr 0 #[] v) else
  let fs := Risch.AlgC.factorQ F.den
  -- each factor primitive with integer coefficients and a positive leading coefficient: `f = κ·f̂`
  let prim (f : Poly ℚ) : ℚ × Poly ℚ :=
    let cs := (List.range (f.natDegree + 1)).map f.coeff
    let L : ℕ := cs.foldl (fun a (x : ℚ) => Nat.lcm a x.den) 1
    let G : ℕ := cs.foldl (fun a (x : ℚ) => Nat.gcd a (x * (L : ℚ)).num.natAbs) 0
    let k : ℚ := (if G = 0 then 1 else (G : ℚ)) / L * (if f.leadingCoeff < 0 then -1 else 1)
    (k, f * CompPoly.CPolynomial.C (1 / k))
  let ps := fs.map fun (f, e) => (prim f, e)
  let κ : ℚ := (F.den.leadingCoeff / fs.foldl (fun acc (f, e) => acc * f.leadingCoeff ^ e) 1) *
    ps.foldl (fun acc ((k, _), e) => acc * k ^ e) 1
  let numE := polyE ratCoef .x (F.num * CompPoly.CPolynomial.C (1 / κ))
  let denE : Expr := match ps.map (fun ((_, f), e) => monoE (.rat 1) e (polyE ratCoef .x f)) with
    | [] => .rat 1
    | d :: ds => ds.foldl (fun acc t => .mul acc t) d
  Routed.substX u (.mul numE (.inv denE))

def mulE (a b : Expr) : Expr := if a = .rat 1 then b else if b = .rat 1 then a else .mul a b

/-- The terms `±k·e` of `k·e` (`k` an expression in `x`). -/
def termOf (k : Expr) (e : Expr) : Option (Bool × Expr) :=
  (exprCoef k).map fun (n, a) => (n, mulE a e)

def numQ (v : Q0) : Poly ℚ := (show Frac ℚ from v).1.num
def denQ (v : Q0) : Poly ℚ := (show Frac ℚ from v).1.den
def ofPQ (p : Poly ℚ) : Q0 := (Frac.ofP p : Frac ℚ)

/-- The display length (what the reader sees). -/
def dsize (e : Expr) : ℕ := (printFamiliar e).length

/-- **RD1b.** `B·y` (`y² = a`), printed in the shortest of: `B·y`; `(B·a)/y`; and, for a polynomial radicand `ℓ` and a
polynomial `B` whose `ℓ`-adic digits are constants, `Σ bₖ·yᵏ` with odd `k` (`(2/5)·√(x + 1)⁵ − (2/3)·√(x + 1)³`). -/
def yTerms (a : Q0) (u y : Expr) (B : Q0) : List (Bool × Expr) :=
  let plain := (termOf (exprOf u B) y).toList
  let overY : List (Bool × Expr) :=
    if a = 0 then [] else (termOf (exprOf u (B * a)) (.inv y)).toList
  let adic : List (Bool × Expr) := Id.run do
    let ℓ := numQ a
    if (denQ a).natDegree ≠ 0 || ℓ.natDegree = 0 || (denQ B).natDegree ≠ 0 then return []
    let mut q := numQ B
    let mut out : List (Bool × Expr) := []
    let mut k := 0
    for _ in [0:(numQ B).natDegree + 1] do
      if q = 0 then break
      let qq := q / ℓ
      let rem := q - qq * ℓ
      if rem.natDegree ≠ 0 then return []
      let c := rem.coeff 0
      if c ≠ 0 then
        out := (c < 0, mulE (.rat |c|) (.zpow y (2 * k + 1 : ℕ))) :: out
      q := qq
      k := k + 1
    if q ≠ 0 then return []
    return out
  -- the display length plus 4 per term (counted from the coefficients, not the text, whose radicands have `+` too):
  -- fewer terms read better (`(2/5)·√(x + 1)⁵ − (2/3)·√(x + 1)³` over `((2/5)·x² + (2/15)·x − 4/15)·√(x + 1)`)
  let nz (p : Poly ℚ) : ℕ := ((List.range (p.natDegree + 1)).filter (fun i => p.coeff i ≠ 0)).length
  let nt (v : Q0) : ℕ := nz (numQ v) + nz (denQ v) - 1
  let cands : List (List (Bool × Expr) × ℕ) :=
    [(plain, nt B), (overY, nt (B * a)), (adic, adic.length)].filter (!·.1.isEmpty)
  let sz (c : List (Bool × Expr) × ℕ) : ℕ := dsize (sumE c.1) + 4 * c.2
  ((cands.foldl (fun best c => match best with
    | none => some c
    | some b => if sz c < sz b then some c else some b) none).map (·.1)).getD []

/-- An `ω`-free element `A + B·y`, printed with `y` the given expression (`y² = a`); `dropConst`: a constant `A` is
dropped (**RD1c**, the constant of integration; the algebraic part only). -/
def eExpr (a : Q0) (u y : Expr) (x : E) (dropConst : Bool := false) : Expr :=
  let isConst := (numQ x.p).natDegree = 0 && (denQ x.p).natDegree = 0
  let aT := if dropConst && isConst then [] else (termOf (exprOf u x.p) (.rat 1)).toList
  sumE (aT ++ yTerms a u y x.r)

/-- `√σ` as an expression. -/
def sqrtσ (σ : ℕ) : Expr := if σ = 1 then .rat 1 else RootSums.sqrtE σ

def seExpr (a : Q0) (u y : Expr) (x : SE) : Expr :=
  match exprCoef (eExpr a u y x.w) with
  | some (n, .rat q) => let e := mulE (.rat q) (sqrtσ x.σ); if n then .neg e else e
  | some (n, a) => let e := mulE (sqrtσ x.σ) a; if n then .neg e else e
  | none => .rat 0

/-- A numerical value of an expression in `x` (through the printed text, as DispCheck reads it). -/
def evalExpr (e : Expr) (x : Float) : Option Float :=
  match parse (DispCheck.prep (printExpr e)) with
  | .ok s => DispCheck.evalSrc "x" s x
  | .error _ => none

def size (e : Expr) : ℕ := (printExpr e).length

/-! ## RD2: logarithms -/


/-- `p` made primitive with a positive leading coefficient: `(k, p/k)`. -/
def primPart (p : Poly ℚ) : ℚ × Poly ℚ :=
  let cs := (List.range (p.natDegree + 1)).map p.coeff
  let L : ℕ := cs.foldl (fun a (x : ℚ) => Nat.lcm a x.den) 1
  let G : ℕ := cs.foldl (fun a (x : ℚ) => Nat.gcd a (x * (L : ℚ)).num.natAbs) 0
  let k : ℚ := (if G = 0 then 1 else (G : ℚ)) / L * (if p.leadingCoeff < 0 then -1 else 1)
  (k, p * CompPoly.CPolynomial.C (1 / k))

/-- A log term: `coef·log|arg|`; `arg` an `ω`-free element (`isRat` for a rational one). -/
structure LogT where
  coef : SE
  arg : E

/-- **RD2** on one `c·log|w|` (`w` `ω`-free): the pieces. -/
def normLog (C : Ctx) (c : SE) (w : E) : Option (List LogT) := do
  if w.isZero then none
  -- clear denominators: m = lcm(den A, den B)
  let m : Poly ℚ := denQ w.p * denQ w.r / CompPoly.CPolynomial.gcdMonic (denQ w.p) (denQ w.r)
  let A : Poly ℚ := numQ (w.p * ofPQ m)
  let B : Poly ℚ := numQ (w.r * ofPQ m)
  let G : Poly ℚ := if B = 0 then A else if A = 0 then B else CompPoly.CPolynomial.gcdMonic A B
  let (_, Gp) := primPart G
  let A1 := A / Gp
  let B1 := B / Gp
  -- a rational log argument factored over ℚ (degree ≤ 12: factoring is the display's costly step): `c·log|∏ fᵢ^eᵢ| = Σ c·eᵢ·log|fᵢ|` (`log|x|`, not
  -- `(1/8)·log|x⁸|`), so that equal factors combine
  let rat (p : Poly ℚ) (k : SE) : List LogT :=
    if p.natDegree = 0 then [] else
    if p.natDegree > 12 then [⟨k, E.c (ofPQ (primPart p).2)⟩] else
    (Risch.AlgC.factorQ p).filterMap fun (f, e) =>
      if f.natDegree = 0 then none else some ⟨⟨k.σ, E.smul ((e : ℚ) : Q0) k.w⟩, E.c (ofPQ (primPart f).2)⟩
  let negC : SE := ⟨c.σ, E.neg c.w⟩
  let main : List LogT :=
    if B1 = 0 then [] else
    let lead := if A1 = 0 then B1 else A1
    let (k, _) := primPart lead
    let A2 := A1 * CompPoly.CPolynomial.C (1 / k)
    let B2 := B1 * CompPoly.CPolynomial.C (1 / k)
    -- RD2 (§14.12): the canonical conjugate. With the norm N = A² − B²·a, `log|A + By| = log|N| − log|A − By|`; the
    -- argument is written with A's and B's leading coefficients of the same sign (`x + √(x² + 1)`, not
    -- `√(x² + 1) − x`), which also avoids the cancellation of `1 − √(1 + x⁸)` near 0 in the numerical check. The
    -- rational log of N is split off (a constant N drops out).
    let N : Q0 := ofPQ A2 * ofPQ A2 - ofPQ B2 * ofPQ B2 * C.a
    if A2 ≠ 0 && N ≠ 0 && (A2.leadingCoeff > 0) != (B2.leadingCoeff > 0) then
      ⟨negC, ⟨ofPQ A2, 0, -(ofPQ B2), 0⟩⟩ :: (rat (numQ N) c ++ rat (denQ N) negC)
    else [⟨c, ⟨ofPQ A2, 0, ofPQ B2, 0⟩⟩]
  let ratMain : List LogT := if B1 = 0 then rat A1 c else []
  pure (main ++ ratMain ++ rat Gp c ++ rat m negC)

/-- Combine equal arguments (same `σ` in the coefficient). -/
def combine (ls : List LogT) : List LogT :=
  ls.foldl (fun acc l =>
    match acc.findIdx? (fun m => m.arg.beq l.arg && m.coef.σ == l.coef.σ) with
    | some i => acc.modify i (fun m => { m with coef := ⟨m.coef.σ, E.add m.coef.w l.coef.w⟩ })
    | none => acc ++ [l]) []
  |>.filter (fun l => !l.coef.w.isZero)

/-! ## RD3–RD4: arctangents and arcsine -/

/-- An inverse-trigonometric term `coef·fn(arg)` (`fn` = `arctan` or `arcsin`); `argX` the printed argument. -/
structure TrigT where
  coef : SE
  fn : String := "arctan"
  arg : SE
  argX : Option Expr := none

/-- The square root of an element of `ℚ(u)`, if it is one (`factorQ`; the leading coefficient a rational square). -/
def sqrtQ0? (v : Q0) : Option Q0 := do
  let half (p : Poly ℚ) : Option Q0 := do
    let fs := Risch.AlgC.factorQ p
    let lc ← Prod.ratSqrt? (p.leadingCoeff / (fs.foldl (fun acc (f, e) => acc * f.leadingCoeff ^ e) 1))
    if fs.any (fun (_, e) => e % 2 != 0) then none
    pure ((lc : Q0) * fs.foldl (fun acc (f, e) => acc * ofPQ f ^ (e / 2)) 1)
  let n ← half (numQ v)
  let d ← half (denQ v)
  pure (n / d)

/-- `v = κ·R²` with `κ > 0` a constant and `R` in `ℚ(u)`: `√v = k·√σ·R` as `(k, σ, R)`. -/
def sqrtQ0κ? (v : Q0) : Option (ℚ × ℕ × Q0) := do
  let half (p : Poly ℚ) : Option (ℚ × Q0) := do
    let fs := Risch.AlgC.factorQ p
    if fs.any (fun (_, e) => e % 2 != 0) then none
    let R : Q0 := fs.foldl (fun acc (f, e) => acc * (ofPQ f * ((1 / f.leadingCoeff : ℚ) : Q0)) ^ (e / 2)) 1
    pure (p.leadingCoeff, R)
  let (cn, Rn) ← half (numQ v)
  let (cd, Rd) ← half (denQ v)
  let κ := cn / cd
  if κ ≤ 0 then none
  let (k, σ) := sqrtSplit κ
  pure (k, σ, Rn / Rd)

/-- Sample points for signs (inside short domains too). -/
def signPts : List Float := [-2.7, -1.6, -0.93, -0.71, -0.42, -0.17, 0.08, 0.21, 0.46, 0.58, 0.69, 0.94, 1.12, 1.73, 3.1]

/-- The sign `L = ±R` takes so that `L` has the sign of `z` at every sample point where both are defined (at least
two), or `none`. -/
def signOf (z R : Expr) : Option Bool := Id.run do
  let mut pos := 0
  let mut neg := 0
  for x in signPts do
    match evalExpr z x, evalExpr R x with
    | some a, some b =>
      if a != 0 && b != 0 then
        if (a > 0) == (b > 0) then pos := pos + 1 else neg := neg + 1
    | _, _ => pure ()
  if pos ≥ 2 && neg = 0 then return some false
  if neg ≥ 2 && pos = 0 then return some true
  return none

def halfSE (x : SE) : SE := ⟨x.σ, E.smul ((1 / 2 : ℚ) : Q0) x.w⟩
def negSE (x : SE) : SE := ⟨x.σ, E.neg x.w⟩

/-- RD4: `arctan z` as `arcsin L`, if `L² = z²/(1 + z²)` is in `ℚ(u)` and has a square root there or is a
polynomial. -/
def asArcsin (C : Ctx) (u y : Expr) (t : TrigT) : Option TrigT := do
  let z := t.arg
  let z2 := SE.mul C z z
  if z2.σ != 1 then none
  let den ← E.inv C (E.add E.one z2.w)
  let L2 := E.mul C z2.w den
  if !L2.isRat then none
  let zx := seExpr C.a u y z
  match sqrtQ0κ? L2.p with
  | some (k, σ, R) =>
    let Re := mulE (.rat k) (mulE (sqrtσ σ) (exprOf u R))
    let neg ← signOf zx Re
    pure { t with fn := "arcsin", argX := some (if neg then .neg Re else Re) }
  | none =>
    if (denQ L2.p).natDegree ≠ 0 then none
    let Re : Expr := Routed.rootE 2 (exprOf u L2.p)
    let neg ← signOf zx Re
    pure { t with fn := "arcsin", argX := some (if neg then .neg Re else Re) }

/-- A printed formula's value at `x` (as DispCheck reads it). -/
def evalText (t : String) (x : Float) : Option Float :=
  match parse (DispCheck.prep t) with
  | .ok s => DispCheck.evalSrc "x" s x
  | .error _ => none

/-- `T₁ − T₀` has derivative `0` (central differences) at every sample point where both are defined, at least three. -/
def sameDeriv (t0 t1 : String) : Bool := Id.run do
  let mut good := 0
  for x in signPts do
    let h := 1e-5 * (1 + Float.abs x)
    match evalText t0 (x + h), evalText t0 (x - h), evalText t1 (x + h), evalText t1 (x - h) with
    | some a, some b, some c, some e =>
      let d0 := (a - b) / (2 * h)
      let d1 := (c - e) / (2 * h)
      if Float.abs d0 < 1e4 then
        if Float.abs (d1 - d0) > 1e-5 * (1 + Float.abs d0) then return false
        good := good + 1
    | _, _, _, _ => pure ()
  return good ≥ 3

/-- The derivative of an `ω`-free element: `(p + r·y)′ = p′ + (r′ + r·a′/(2a))·y`. -/
def derivE (C : Ctx) (x : E) : E :=
  let D := fun (v : Q0) => (Tower.base : Tower 0).D v
  ⟨D x.p, 0, D x.r + x.r * D C.a / (2 * C.a), 0⟩

/-- **RD4b, completing the square.** For `y² = a = (s/q)²·r`, `r = αx² + βx + γ` with `α < 0` and `Δ = β² − 4αγ > 0`:
when `(c·arctan z)′ = κ'·y/a`-shaped, i.e. a constant times `1/√r`, the term is `K·arcsin((2αx + β)/√Δ)` up to a
constant, `K` computed exactly (`(arcsin L)′ = −√(−α)/√r`). Each such rewrite is also checked numerically (`sameDeriv`)
before it is offered (the sign of `√r = q·y/s`). -/
def asArcsinSq (C : Ctx) (u y : Expr) (t : TrigT) : Option TrigT := do
  if C.a = 0 || C.d ≠ 0 then none
  let (sv, qv, r) ← Prod.split2 C.a
  if r.natDegree ≠ 2 then none
  let α := r.coeff 2
  let β := r.coeff 1
  let γ := r.coeff 0
  let Δ := β * β - 4 * α * γ
  if α ≥ 0 || Δ ≤ 0 then none
  let ck ← t.coef.const?
  let z := t.arg
  if !z.w.wFree then none
  -- G = w′/(1 + σw²), (c·arctan z)′ = ck·√(cσ·σ)·G
  let den ← E.inv C (E.add E.one (E.smul ((z.σ : ℚ) : Q0) (E.mul C z.w z.w)))
  let G := E.mul C (derivE C z.w) den
  if G.p ≠ 0 then none
  let κv := G.r * C.a * qv / sv
  let κ ← (SE.const? ⟨1, E.c κv⟩)
  let (m, σ') := sqrtSplit ((t.coef.σ : ℚ) * z.σ * (-α))
  let K : ℚ := -(ck * κ * m / α)
  -- `L = (2αx + β)/√Δ = ((2αx + β)/m)/√σ` (`√Δ = m·√σ`): `−3x/√21`, not `−6x/(2√21)`
  let (mΔ, σΔ) := sqrtSplit Δ
  -- `α < 0`: written as `−arcsin(−L)`, so the argument leads with a positive coefficient (`arcsin(3x/√21)`)
  let Lnum : Expr := Routed.substX u (polyE ratCoef .x (CompPoly.CPolynomial.C (-2 * α / mΔ) * CompPoly.CPolynomial.X +
    CompPoly.CPolynomial.C (-β / mΔ)))
  let L : Expr := if σΔ = 1 then Lnum else .mul Lnum (.inv (sqrtσ σΔ))
  let t1 : TrigT := { coef := ⟨σ', E.c (K : Q0)⟩, fn := "arcsin", arg := t.arg, argX := some L }
  let txt (tt : TrigT) : String :=
    s!"({printExpr (seExpr C.a u y tt.coef)})*{tt.fn}({printExpr (tt.argX.getD (seExpr C.a u y tt.arg))})"
  if sameDeriv (txt t) (txt t1) then some t1 else
  -- the other sign of √r
  let t2 := { t1 with coef := ⟨σ', E.c ((-K : ℚ) : Q0)⟩ }
  if sameDeriv (txt t) (txt t2) then some t2 else none

/-- RD3: one step (reciprocal, double angle, sign). -/
def steps (C : Ctx) (t : TrigT) : List TrigT :=
  let z := t.arg
  let recip : List TrigT := match SE.inv C z with
    | some w => [{ t with coef := negSE t.coef, arg := w }]
    | none => []
  let dbl : List TrigT :=
    let z2 := SE.mul C z z
    if z2.σ != 1 then [] else
    match E.inv C (E.add E.one (E.neg z2.w)) with
    | some den => [{ t with coef := halfSE t.coef, arg := ⟨z.σ, E.mul C (E.smul (2 : Q0) z.w) den⟩ }]
    | none => []
  recip ++ dbl ++ [{ t with coef := negSE t.coef, arg := negSE z }]

def trigArg (C : Ctx) (u y : Expr) (t : TrigT) : Expr := t.argX.getD (seExpr C.a u y t.arg)

/-- The largest degree in an argument's four components (numerators and denominators): a cheap size. -/
def wdeg (t : TrigT) : ℕ :=
  let w := t.arg.w
  [w.p, w.q, w.r, w.s].foldl (fun m v => max m (max (numQ v).natDegree (denQ v).natDegree)) 0

/-- RD3–RD4: the best form within three steps: the shortest of the arcsines and arctangents reached. -/
def bestTrig (C : Ctx) (u y : Expr) (t0 : TrigT) : TrigT :=
  -- a bounded search (U6 timing, §14.12): only candidates at most about twice the original's degree are expanded
  -- further, and the arcsine tests (which factor over ℚ) only up to degree 16. Without the bound, repeated double
  -- angles on a HypK answer over ℚ(i) grew past the tool's 300 s limit.
  let small (t : TrigT) : Bool := wdeg t ≤ 2 * wdeg t0 + 2
  let l1 := (steps C t0).filter small
  let l2 := (l1.flatMap (steps C)).filter small
  let l3 := (l2.flatMap (steps C)).filter small
  let all := t0 :: l1 ++ l2 ++ l3
  let asins := (all.filter (wdeg · ≤ 16)).filterMap (asArcsin C u y) ++
    (if wdeg t0 ≤ 16 then (asArcsinSq C u y t0).toList else [])
  -- the displayed length of the argument and of the coefficient's absolute value (a sign is not length)
  let sz (t : TrigT) : ℕ :=
    dsize (trigArg C u y t) + (match exprCoef (seExpr C.a u y t.coef) with | some (_, k) => dsize k | none => 0)
  -- ties: fewer minus signs
  let negs (t : TrigT) : ℕ := ((printFamiliar (trigArg C u y t)).splitOn "-").length +
    (match exprCoef (seExpr C.a u y t.coef) with | some (true, _) => 1 | _ => 0)
  let better (a b : TrigT) : Bool := sz a < sz b || (sz a == sz b && negs a < negs b)
  ((asins ++ all).foldl (fun best t => match best with
      | none => some t
      | some b => if better t b then some t else some b) none).getD t0

/-! ## Assembly -/

/-- The pieces of an answer in the function field: the algebraic part, the logarithms, the inverse trigonometric
terms; `y` the radical's expression, `u` the variable of `ℚ(u)` as an expression in `x`. -/
structure Pieces where
  alg : E
  logs : List LogT
  trigs : List TrigT
  /-- Over `ℚ(√d)` with `d > 0`: the algebraic part's `√d` component (`√d·(q + s·y)`, printed as is). -/
  algω : E := E.zero
  /-- Over `ℚ(√d)`, `d > 0`: logarithms whose argument or coefficient involves `√d`, printed as they are:
  `(c₀ + c₁√d)·log|W₀ + √d·W₁|` as `((c₀, c₁), W₀, W₁)`. -/
  rawLogs : List ((ℚ × ℚ) × E × E) := []

/-- Equal inverse-trigonometric terms combined (same argument, coefficients with the same `σ`). -/
def mergeTrigs (ts : List TrigT) : List TrigT :=
  (ts.foldl (fun acc t =>
    match acc.findIdx? (fun u => u.fn == t.fn && u.argX.isNone && t.argX.isNone && u.arg.σ == t.arg.σ &&
        u.arg.w.beq t.arg.w && u.coef.σ == t.coef.σ) with
    | some i => acc.modify i (fun u => { u with coef := ⟨u.coef.σ, E.add u.coef.w t.coef.w⟩ })
    | none => acc ++ [t]) []).filter (fun t => !t.coef.w.isZero)

/-- Equal `√d`-logarithms combined. -/
def mergeRaw (ls : List ((ℚ × ℚ) × E × E)) : List ((ℚ × ℚ) × E × E) :=
  (ls.foldl (fun acc l =>
    match acc.findIdx? (fun m => m.2.1.beq l.2.1 && m.2.2.beq l.2.2) with
    | some i => acc.modify i (fun m => ((m.1.1 + l.1.1, m.1.2 + l.1.2), m.2))
    | none => acc ++ [l]) []).filter (fun l => l.1 != (0, 0))

/-- **The display step's size budget** (the lead, 2026-12-18; §14.12): the largest degree in any piece (the algebraic
part, the log and inverse-trigonometric arguments, the `√d`-logs). Above `budget` the rewriting is not attempted:
a HypK answer with arguments of degree 24–26 (`(3x² + 2)·√(x⁴ + 5x² + 3)/x⁷`) did not print within 300 s (known
debt `2026-12-18-raddisplay-budget`). -/
def piecesDeg (pc : Pieces) : ℕ :=
  let d (v : Q0) : ℕ := max (numQ v).natDegree (denQ v).natDegree
  let dE (x : E) : ℕ := max (max (d x.p) (d x.q)) (max (d x.r) (d x.s))
  ([dE pc.alg, dE pc.algω] ++ pc.logs.map (fun l => dE l.arg) ++ pc.trigs.map (fun t => dE t.arg.w) ++
    pc.rawLogs.map (fun l => max (dE l.2.1) (dE l.2.2))).foldl max 0

def budget : ℕ := 20

/-- The pieces, if within the budget. -/
def withinBudget (pc : Pieces) : Option Pieces := if piecesDeg pc ≤ budget then some pc else none

/-- **The printed answer**: display (real logs `log|…|`), exact and ASCII forms. -/
def render (C : Ctx) (u y : Expr) (pc : Pieces) (v : String) : String × String × String :=
  let pc := { pc with trigs := mergeTrigs pc.trigs, rawLogs := mergeRaw pc.rawLogs }
  let algTs : List (Bool × Expr) := match exprCoef (eExpr C.a u y pc.alg true) with
    | some t => (match eExpr C.a u y pc.alg true with
        | .add _ _ => [(false, eExpr C.a u y pc.alg true)]
        | _ => [t])
    | none => []
  let logTs : List (Bool × Expr) := pc.logs.filterMap fun l =>
    (exprCoef (seExpr C.a u y l.coef)).map fun (n, k) => (n, mulE k (.log (eExpr C.a u y l.arg)))
  let (mω, σω) := sqrtSplit C.d
  -- `√d·B` = `mω·√σω·B`, the sign and a rational factor of `B` in front
  let ωTerm (B : Expr) : Option (Bool × Expr) :=
    (exprCoef B).map fun (n, b) => match b with
      | .rat q => (n, mulE (.rat (q * mω)) (sqrtσ σω))
      | .mul (.rat q) r => (n, mulE (.rat (q * mω)) (mulE (sqrtσ σω) r))
      | _ => (n, mulE (.rat mω) (mulE (sqrtσ σω) b))
  let ωTs : List (Bool × Expr) :=
    if pc.algω.isZero then [] else (ωTerm (eExpr C.a u y pc.algω true)).toList
  let withω (A B : Expr) : Expr := sumE ((exprCoef A).toList ++ (ωTerm B).toList)
  let rawArg (l : (ℚ × ℚ) × E × E) : Expr := withω (eExpr C.a u y l.2.1) (eExpr C.a u y l.2.2)
  let rawTs : List (Bool × Expr) := pc.rawLogs.filterMap fun l =>
    let k := withω (.rat l.1.1) (.rat l.1.2)
    (exprCoef k).map fun (n, k) =>
      (n, mulE (match k with | .add .. => k | _ => k) (.log (rawArg l)))
  let G := sumE (algTs ++ ωTs ++ logTs ++ rawTs)
  let absArgs := ((pc.logs.map fun l => eExpr C.a u y l.arg) ++ pc.rawLogs.map rawArg).filter fun a => !alwaysPos a
  -- arcsin and arctan are odd: a leading minus sign of the argument goes to the coefficient
  let trigs := pc.trigs.map fun t =>
    let b := bestTrig C u y t
    match b.argX with
    | some (.neg e) => { b with coef := negSE b.coef, argX := some e }
    | _ => b
  -- terms equal after the rewrites (same function and printed argument) combined
  let trigs : List TrigT := (trigs.foldl (fun acc t =>
    match acc.findIdx? (fun w => w.fn == t.fn && w.coef.σ == t.coef.σ &&
        printExpr (trigArg C u y w) == printExpr (trigArg C u y t)) with
    | some i => acc.modify i (fun w => { w with coef := ⟨w.coef.σ, E.add w.coef.w t.coef.w⟩ })
    | none => acc ++ [t]) []).filter (fun t => !t.coef.w.isZero)
  let trigText (disp : Bool) (t : TrigT) : Bool × String :=
    let argT := if disp then printFamiliar (trigArg C u y t) v else pr (fun _ => false) (trigArg C u y t) 0 false v
    match exprCoef (seExpr C.a u y t.coef) with
    | some (n, .rat 1) => (n, s!"{t.fn}({argT})")
    | some (n, k) => (n, s!"{pr (fun _ => false) k 2 disp v}*{t.fn}({argT})")
    | none => (false, "")
  let join (base : String) (disp : Bool) : String := Id.run do
    let mut out := if G = .rat 0 then "" else base
    for t in trigs do
      let (n, tx) := trigText disp t
      if tx != "" then
        out := if out = "" then (if n then "-" ++ tx else tx) else out ++ (if n then " - " else " + ") ++ tx
    return if out = "" then "0" else out
  -- the exact form in the user's variable, as the display
  (join (printReal absArgs G v) true, join (pr (fun _ => false) G 0 false v) false,
   join (pr (fun _ => false) G 0 false v) false)

/-- Lower an element of level `m` that does not involve the tower's generators to `ℚ(t)`. -/
def lower : (m : ℕ) → Lvl m → Option Q0
  | 0, v => some v
  | m + 1, v =>
    let f := (show Frac (Lvl m) from v).1
    if f.num.natDegree = 0 && f.den.natDegree = 0 then lower m (f.num.coeff 0 / f.den.coeff 0) else none

/-- A rational function of `t` (as an element of `ℚ(t)`) at `tE`. -/
def evalQ0 (C : Ctx) (f : Q0) (tE : E) : Option E :=
  let F := (show Frac ℚ from f).1
  let ev (P : Poly ℚ) : E :=
    (List.range (P.natDegree + 1)).reverse.foldl (fun acc i => E.add (E.mul C acc tE) (E.c (P.coeff i : Q0))) E.zero
  (E.inv C (ev F.den)).map (E.mul C (ev F.num))

/-- The coordinate `t = Σ coordᵢ·yⁱ` (coefficients in `ℚ(u)`). -/
def coordE (C : Ctx) (coord : List Q0) : E :=
  coord.zipIdx.foldl (fun acc (c, i) => E.add acc (E.smul c (E.pow C E.yE i))) E.zero

/-- **The pieces of a routed certificate over `ℚ`** (G0, G0.Sub, Sq's components): `v` and the logs lowered to `ℚ(t)`
and evaluated at the coordinate; the root sums written out (`RootSums.expand`) and read back as `√σ·w`. `none` when a
piece is not in the function field (a generator, a compact root sum). -/
def piecesQ {n : ℕ} (C : Ctx) (tE : E) (T : Tower n) (f : Lvl n) (c : TowerIntegralCert T f) : Option Pieces := do
  let g := gensOf T
  let v ← lower n c.v
  let alg ← evalQ0 C v tE
  let logs ← c.logs.mapM fun (q, u) => do
    let u0 ← lower n u
    let w ← evalQ0 C u0 tE
    normLog C ⟨1, E.c (q : Q0)⟩ w
  let ex := c.roots.map (RootSums.expand g)
  if ex.any (fun e => !e.compact.isEmpty) then none
  let rlogs ← (ex.flatMap (·.terms)).mapM fun t => do
    let (k, arg) ← match t.term with
      | .log a => some (Expr.rat 1, a)
      | .mul k (.log a) => some (k, a)
      | _ => none
    let k ← ofExpr C tE k
    let k := if t.neg then negSE k else k
    let w ← ofExpr C tE arg
    normLog C k w.w
  let trigs ← (ex.flatMap (·.atans)).mapM fun a => do
    let k ← ofExpr C tE (a.coef.getD (.rat 1))
    let z ← ofExpr C tE a.arg
    if !z.w.wFree then none
    pure ({ coef := if a.neg then negSE k else k, arg := z } : TrigT)
  pure { alg := alg, logs := combine (logs.flatten ++ rlogs.flatten), trigs := trigs }

/-! ## G0K: certificates over `ℚ(√d)` (RD5) -/

section K
variable {d : ℚ} [Fact (¬ IsSquare d)]

def qfE (c : QF d) : E := ⟨((c.re : ℚ) : Q0), ((c.im : ℚ) : Q0), 0, 0⟩

/-- A rational function over `ℚ(√d)` at `z` (`ω` read as `√d`, the context's `d`). -/
def evalRatK (C : Ctx) (f : RatFn (QF d)) (z : E) : Option E :=
  let ev (P : Poly (QF d)) : E :=
    (List.range (P.natDegree + 1)).reverse.foldl (fun acc i => E.add (E.mul C acc z) (qfE (P.coeff i))) E.zero
  (E.inv C (ev f.den)).map (E.mul C (ev f.num))

/-- G0K's coordinate `t = Σ coordᵢ(x)·yⁱ` over `ℚ(√d)`. -/
def coordEK (C : Ctx) (coord : List (LvlK (QF d) 0)) : Option E :=
  coord.zipIdx.foldlM (fun acc (c, i) => do
    let ce ← evalRatK C (show Frac (QF d) from c).1 (E.c Prod.T0)
    pure (E.add acc (E.mul C ce (E.pow C E.yE i)))) E.zero

/-- The `ω`-free parts of `p + qω + (r + sω)y`: `(p + r·y, q + s·y)`. -/
def splitω (x : E) : E × E := (⟨x.p, 0, x.r, 0⟩, ⟨x.q, 0, x.s, 0⟩)

/-- **RD5 and RD2 over `ℚ(√d)`**: the pieces of `alg + Σ c·log w` (`alg`, `w` in `ℚ(x)[ω, y]`, `c ∈ ℚ(√d)`). -/
def piecesOfK (C : Ctx) (alg : E) (ws : List (QF d × E)) : Option Pieces := do
  if d < 0 then
    let (m, σ) := sqrtSplit (-d)
    let C0 : Ctx := { C with d := 0 }
    let parts ← ws.mapM fun (c, w) => do
      let (W0, W1) := splitω w
      let N := E.add (E.mul C0 W0 W0) (E.smul ((-d : ℚ) : Q0) (E.mul C0 W1 W1))
      let ls ← if c.re = 0 then some [] else normLog C0 ⟨1, E.c ((c.re / 2 : ℚ) : Q0)⟩ N
      let ts : List TrigT :=
        if c.im = 0 || W1.isZero || W0.isZero then [] else
        match E.inv C0 W0 with
        | some i0 => [{ coef := ⟨σ, E.c ((-(c.im) * m : ℚ) : Q0)⟩, arg := ⟨σ, E.smul (m : Q0) (E.mul C0 W1 i0)⟩ }]
        | none => []
      pure (ls, ts)
    pure { alg := (splitω alg).1, logs := combine (parts.flatMap (·.1)), trigs := parts.flatMap (·.2) }
  else
    let C0 : Ctx := { C with d := 0 }
    let parts ← ws.mapM fun (c, w) => do
      if c.im = 0 && (splitω w).2.isZero then
        normLog C0 ⟨1, E.c ((c.re : ℚ) : Q0)⟩ (splitω w).1 |>.map Sum.inl
      else pure (Sum.inr (c, w))
    let logs := parts.flatMap fun | .inl l => l | .inr _ => []
    let raws := parts.filterMap fun | .inr cw => some cw | .inl _ => none
    let (mω, σω) := sqrtSplit d
    -- RD2 over `ℚ(√d)`: denominators cleared (split off as a rational log when the coefficient is `c₀` or `c₁√d`),
    -- the rational content dropped, and a negative coefficient moved to the `√d`-conjugate when the norm
    -- `W₀² − d·W₁²` is a constant
    let norm1 (cw : QF d × E) : List LogT × ((ℚ × ℚ) × E × E) :=
      let (c, w) := cw
      let (W0, W1) := splitω w
      let dens := [W0.p, W0.r, W1.p, W1.r].map denQ
      let m : Poly ℚ := dens.foldl (fun acc q => acc * q / CompPoly.CPolynomial.gcdMonic acc q) 1
      let cs : Option SE :=
        if c.im = 0 then some ⟨1, E.c ((c.re : ℚ) : Q0)⟩
        else if c.re = 0 then some ⟨σω, E.c ((c.im * mω : ℚ) : Q0)⟩ else none
      let (W0, W1, ratL) : E × E × List LogT := match cs with
        | some k =>
          if m.natDegree = 0 then (W0, W1, []) else
          (E.smul (ofPQ m) W0, E.smul (ofPQ m) W1, [⟨⟨k.σ, E.neg k.w⟩, E.c (ofPQ (primPart m).2)⟩])
        | none => (W0, W1, [])
      -- the rational content of the four polynomial parts
      let comps := [W0.p, W0.r, W1.p, W1.r].map numQ
      let cont : ℚ := comps.foldl (fun acc p => if p = 0 then acc else
        let (k, _) := primPart p
        if acc = 0 then |k| else
          let g := Nat.gcd (acc.num.natAbs * k.den) (k.num.natAbs * acc.den)
          (g : ℚ) / (acc.den * k.den)) 0
      let (W0, W1) := if cont = 0 then (W0, W1) else
        (E.smul ((1 / cont : ℚ) : Q0) W0, E.smul ((1 / cont : ℚ) : Q0) W1)
      let N := E.add (E.mul C0 W0 W0) (E.neg (E.smul ((d : ℚ) : Q0) (E.mul C0 W1 W1)))
      let nConst := N.isRat && (numQ N.p).natDegree = 0 && (denQ N.p).natDegree = 0 && N.p ≠ 0
      -- the sign of `a + b·√σ`, exactly
      let a : ℚ := c.re
      let b : ℚ := c.im * mω
      let negative : Bool :=
        if a ≤ 0 && b ≤ 0 then (a < 0 || b < 0) else if a ≥ 0 && b ≥ 0 then false
        else if a < 0 then a * a > b * b * σω else b * b * σω > a * a
      if nConst && negative then (ratL, ((-c.re, -c.im), W0, E.neg W1)) else (ratL, ((c.re, c.im), W0, W1))
    let rs := raws.map norm1
    pure { alg := (splitω alg).1, algω := (splitω alg).2, logs := combine (logs ++ rs.flatMap (·.1)), trigs := [],
           rawLogs := rs.map (·.2) }


/-- **The pieces of a G0K certificate** (RD5). `d < 0`: the real part (`ω = i√|d|`): the algebraic part `p + r·y`, and
`c·log w` as `(c₀/2)·log|W₀² − d·W₁²| − c₁√|d|·arctan(√|d|·W₁/W₀)` (a constant term, `W₀ = 0` or `W₁ = 0`, dropped).
`d > 0`: the `√d` parts are printed as they are. -/
def piecesK (C : Ctx) (tE : E) (ic : IntegralCert (QF d)) : Option Pieces := do
  let alg ← evalRatK C ic.v tE
  let ws ← ic.logs.mapM fun (c, P) => do
    let w ← evalRatK C ⟨P, 1, one_ne_zero⟩ tE
    pure (c, w)
  piecesOfK C alg ws

/-- **The Hyp family over `ℚ(√d)`** (`hypK`): `∫A + w·y + Σ c·(log(a + b·y) − log(a − b·y))`, `c ∈ ℚ(√d)`,
`w, a, b ∈ ℚ(√d)(x)`. -/
def piecesHypK {A : Lvl 0} (C : Ctx) (base : TowerIntegralCert Tower.base A) (w : LvlK (QF d) 0)
    (logs : List (Risch.HypK.LogTermK (QF d))) : Option Pieces := do
  let x := E.c Prod.T0
  let bp ← piecesQ { C with d := 0 } x Tower.base A base
  let ew ← evalRatK C (show Frac (QF d) from w).1 x
  let ws ← logs.flatMapM fun l => do
    let ea ← evalRatK C (show Frac (QF d) from l.a).1 x
    let eb ← evalRatK C (show Frac (QF d) from l.b).1 x
    let by_ := E.mul C eb E.yE
    pure [(l.c, E.add ea by_), (-l.c, E.add ea (E.neg by_))]
  let pk ← piecesOfK C (E.mul C ew E.yE) ws
  pure { pk with alg := E.add pk.alg bp.alg, logs := combine (bp.logs ++ pk.logs), trigs := bp.trigs ++ pk.trigs }

end K

/-- **The Hyp family over `ℚ`** (`hyp`, `hypB`): `∫A + w·y + Σ c·(log|a + b·y| − log|a − b·y|)` (`hyp`: no log terms,
`w = h + b`). `C.a` is the curve's `P`. -/
def piecesHyp {A : Lvl 0} (C : Ctx) (base : TowerIntegralCert Tower.base A) (w : Lvl 0)
    (logs : List Risch.Hyp.LogTerm) : Option Pieces := do
  let bp ← piecesQ C (E.c Prod.T0) Tower.base A base
  let ls ← logs.flatMapM fun l => do
    let p1 ← normLog C ⟨1, E.c (l.c : Q0)⟩ ⟨l.a, 0, l.b, 0⟩
    let p2 ← normLog C ⟨1, E.c ((-l.c : ℚ) : Q0)⟩ ⟨l.a, 0, -l.b, 0⟩
    pure (p1 ++ p2)
  pure { bp with alg := E.add bp.alg ⟨0, 0, w, 0⟩, logs := combine (bp.logs ++ ls) }

end Risch.Tool.RadDisplay
