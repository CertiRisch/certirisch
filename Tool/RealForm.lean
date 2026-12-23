import Risch.Display.Core
import Risch.Const.LogK

/-!
# ADR 0076 Q3a: `RealForm.ofTower`, the real form of a tower answer (untrusted display, shared with plan A)

One function for both users (ADR 0076 §3, the joint printing plan's A):
- the ℚ(i) transcendental run (ADR 0076), whose answers live in `K(x)(t₁, …, tᵣ)`, the `tᵢ` exponentials and
  logarithms, with `K = ℚ(i)`;
- plan A, which pulls a trig answer back from `t = tan(qx/2)` to `E = e^{iqx}` and calls this with `r = 1`.

**Input.** A tower `T : TowerK K n`, conjugation data on `K` (`ConjK`), and an answer `v + Σ cⱼ·log uⱼ` (the shape
of `TowerIntegralCertK`; root sums are refused here, they wait for plan B's constants function).

**Conjugation.** `σ` is complex conjugation on `K`, fixes `x`, and acts on each generator as the reading does:
`σ(e^b) = e^{σb}` and `σ(log u) = log(σu)`. A generator is *real* when `σb = b` (resp. `σu = u`), and *circular*
when `σb = −b` (then `b = i·w` with `w` real, `t = e^{iw}`, `σt = 1/t`). Any other generator is refused.

**Output: a formula tree** (`Risch.Printed.DForm`, ADR 0072), never text, so that ADR 0074's checker can judge it:
1. **Rational part:** `Re v = (v + σv)/2`, written with a real denominator. Over a circular generator a Laurent
   polynomial `Σ cₖ·tᵏ` fixed by `σ` is `c₀ + Σ_{k>0} 2·(Re cₖ·cos(k·w) − Im cₖ·sin(k·w))` (multiples, not powers).
2. **Log part:** `Re(c·log u) = Re c·log|u| − Im c·arg u`. `log|u|` is `log|u|` when `σu = u`, else `½·log(u·σu)`.
   `arg u` is a continuous argument, up to a constant:
   - over a real generator (and over `x`), by Rioboo's algorithm on `A + iB`, `A, B` real polynomials in the
     generator (ADR 0069 R1: continuous wherever `A` and `B` have no common zero);
   - over a circular generator `E = e^{iw}`: `arg Eʲ = j·w` (the linear term), and a linear factor `a·E + b` with
     constant coefficients and `|b/a| ≠ 1` is `w + arg(1 − r/E)` (`|r| < 1`) or `arg(1 − E/r)` (`|r| > 1`),
     `r = −b/a`: both have positive real part, so their principal argument is one arctangent with no jump.
     Other factors over a circular generator are refused (reported as a gap, not guessed).

Nothing here is trusted: the caller checks the display (ADR 0074's `checkT` where its encoding covers it, DispCheck
otherwise) and falls back to the proved form when the check fails or this function refuses.
-/

namespace Risch.Tool.RealForm

open Risch Risch.Printed CompPoly

/-! ## Refusals (typed, so that the caller words its fallback without reading strings) -/

/-- Why the display was not built. In every case the caller shows the proved form instead (ADR 0076 Q3a). -/
inductive Refuse where
  /-- An exponential `e^{a+ib}` with both parts nonzero: neither real nor circular. -/
  | mixedExp
  /-- A logarithm of a non-real argument as a generator. -/
  | complexLog
  /-- A constant whose real and imaginary parts are not rational (`ConjK.reIm` gave `none`). -/
  | nonRatConst
  /-- A constant with a nonzero imaginary part where a real one was expected (an internal inconsistency). -/
  | imagConst
  /-- A Laurent polynomial was expected (an internal inconsistency). -/
  | notLaurent
  /-- A linear factor over a circular generator whose root is not a constant. -/
  | nonConstRoot
  /-- A root on the unit circle: the integrand has a real singularity there. -/
  | unitCircleRoot
  /-- The argument of a factor of degree `≥ 2` over a circular generator: no jump-free method yet (the lead,
  2026-12-22: refused for now, measured once ADR 0076 Q1+Q2 is on main). -/
  | circDeg2
  /-- A root sum whose roots are not all simple and in `K` (roots outside `K` wait for plan B's constants). -/
  | rootSum
  deriving BEq, Repr, Inhabited

/-! ## Conjugation data on the constants -/

/-- Conjugation on the constants `K`: `conj`, a square root of `−1` with `conj ι = −ι`, and the real and imaginary
parts of a constant as rationals, when they are rational (`none` refuses the display). -/
structure ConjK (K : Type) [Field K] where
  conj : K → K
  iota : K
  reIm : K → Option (ℚ × ℚ)
  /-- The roots of `R`, when they are all simple and in `K` (`none` otherwise, or when not provided). -/
  roots : CPolynomial K → Option (List K) := fun _ => none

/-- `ℚ(i)` as T0 writes it (`QF (−1)`). -/
def conjQI : ConjK Trig.QI where
  conj z := ⟨z.re, -z.im⟩
  iota := Trig.ι
  reIm z := some (z.re, z.im)

/-! ## Formula trees: smart constructors (light folding of rationals, so `linX` reads trig arguments) -/

namespace D

def isZero : DExpr → Bool
  | .rat q => q == 0
  | _ => false

def isOne : DExpr → Bool
  | .rat q => q == 1
  | _ => false

def add (a b : DExpr) : DExpr :=
  match a, b with
  | .rat p, .rat q => .rat (p + q)
  | a, b => if isZero a then b else if isZero b then a else .add a b

def neg : DExpr → DExpr
  | .rat q => .rat (-q)
  | .neg a => a
  | .mul (.rat c) a => if c == -1 then a else .mul (.rat (-c)) a
  | a => .mul (.rat (-1)) a

def mul (a b : DExpr) : DExpr :=
  match a, b with
  | .rat p, .rat q => .rat (p * q)
  | .rat p, .mul (.rat q) c => if p * q == 0 then .rat 0 else if p * q == 1 then c else .mul (.rat (p * q)) c
  | .rat p, c => if p == 0 then .rat 0 else if p == 1 then c else .mul (.rat p) c
  | c, .rat p => if p == 0 then .rat 0 else if p == 1 then c else .mul (.rat p) c
  | a, b => .mul a b

def sub (a b : DExpr) : DExpr := add a (neg b)

def div (a b : DExpr) : DExpr :=
  match b with
  | .rat q => if q == 0 then .rat 0 else mul (.rat q⁻¹) a
  | b => if isOne b then a else mul a (.inv b)

def pow (a : DExpr) (k : ℕ) : DExpr :=
  if k == 0 then .rat 1 else if k == 1 then a else .zpow a k

def sum (l : List DExpr) : DExpr := l.foldl add (.rat 0)

end D

/-! ## Normal form: flattened sums of `c·(factors)`, like terms combined, rational content pulled out of sum
factors, `arctan(−y) = −arctan y`, constant factors dropped inside `log` (they change only the constant). Factor
equality is by `key`, an internal string key (not a printer), which is enough for an untrusted display that the caller checks. -/

namespace D

/-- The debug format, used as the key for like terms. -/
partial def key : DExpr → String
  | .x => "x"
  | .rat q => s!"({q})"
  | .pi => "pi"
  | .add a b => s!"({key a}+{key b})"
  | .mul a b => s!"({key a}*{key b})"
  | .neg a => s!"(-{key a})"
  | .inv a => s!"inv({key a})"
  | .zpow a k => s!"({key a}^{k})"
  | .exp a => s!"exp({key a})"
  | .log a => s!"log({key a})"
  | .abs a => s!"abs({key a})"
  | .sin a => s!"sin({key a})"
  | .cos a => s!"cos({key a})"
  | .tan a => s!"tan({key a})"
  | .arctan a => s!"arctan({key a})"
  -- their own keys (the shared "?" would make two inverse functions, or y and another unkeyed factor, compare
  -- equal in the normal form; arcsin's was a catch-all before: the analytic session's §16 file, main's draft)
  | .arcsin a => s!"arcsin({key a})"
  | .arccos a => s!"arccos({key a})"
  | .y => "y"
  | .rpow a q => s!"({key a}^^{q})"
  | .floor a => s!"floor({key a})"
  | _ => "?"

def prodOf (c : ℚ) (fs : List DExpr) : DExpr :=
  let isInv : DExpr → Bool := fun | .inv _ => true | _ => false
  let fs := fs.mergeSort (fun a b => (isInv a, key a) ≤ (isInv b, key b))
  match fs with
  | [] => .rat c
  | f :: rest =>
    let m := rest.foldl .mul f
    if c == 0 then .rat 0 else if c == 1 then m else .mul (.rat c) m

/-- `gcd` of the numerators over `lcm` of the denominators, with the sign of the first. -/
def content (cs : List ℚ) : ℚ :=
  match cs.filter (· != 0) with
  | [] => 1
  | c :: _ =>
    let cs := cs.filter (· != 0)
    let g := cs.foldl (fun acc q => Nat.gcd acc q.num.natAbs) 0
    let l := cs.foldl (fun acc q => Nat.lcm acc q.den) 1
    let k : ℚ := (g : ℚ) / l
    if c < 0 then -k else k

mutual

/-- A product as a coefficient and its non-rational factors. -/
partial def factorize : DExpr → ℚ × List DExpr
  | .rat q => (q, [])
  | .neg a => let (c, fs) := factorize a; (-c, fs)
  | .mul a b => let (c, fs) := factorize a; let (d, gs) := factorize b; (c * d, fs ++ gs)
  | .inv a => match terms a with
    | [(c, fs)] => if c == 0 then (0, []) else if fs.isEmpty then (c⁻¹, []) else (c⁻¹, [.inv (prodOf 1 fs)])
    | ts => let k := content (ts.map (·.1)); (k⁻¹, [.inv (sumOf (ts.map fun (c, fs) => (c / k, fs)))])
  | .add a b =>
    let ts := terms (.add a b)
    match ts with
    | [(c, fs)] => (c, fs)
    | ts => let k := content (ts.map (·.1)); (k, [sumOf (ts.map fun (c, fs) => (c / k, fs))])
  | e => (1, [e])

/-- A sum as its terms (scalars distributed over sum factors). -/
partial def terms : DExpr → List (ℚ × List DExpr)
  | .add a b => terms a ++ terms b
  | e =>
    let (c, fs) := factorize e
    match fs with
    | [s@(.add _ _)] => (terms s).map fun (d, gs) => (c * d, gs)
    | _ => [(c, fs)]

/-- Combine like terms and rebuild. -/
partial def sumOf (ts : List (ℚ × List DExpr)) : DExpr :=
  let ts := ts.map fun (c, fs) => (c, fs.mergeSort (fun a b => key a ≤ key b))
  let keys := (ts.map fun (_, fs) => key (prodOf 1 fs)).eraseDups
  let combined := keys.filterMap fun k =>
    let mine := ts.filter fun (_, fs) => key (prodOf 1 fs) == k
    let c := (mine.map (·.1)).sum
    if c == 0 then none else some (prodOf c (mine.headD (0, [])).2)
  match combined with
  | [] => .rat 0
  | t :: rest => rest.foldl .add t

end

/-- The normal form. -/
partial def simp : DExpr → DExpr
  | .add a b => sumOf (terms (.add (simp a) (simp b)))
  | .mul a b => let (c, fs) := factorize (.mul (simp a) (simp b)); match fs with
    | [s@(.add _ _)] => sumOf ((terms s).map fun (d, gs) => (c * d, gs))
    | _ => prodOf c fs
  | .neg a => let (c, fs) := factorize (simp a); prodOf (-c) fs
  | .inv a => let (c, fs) := factorize (.inv (simp a)); prodOf c fs
  | .zpow a k => .zpow (simp a) k
  | .exp a => .exp (simp a)
  | .log a => .log (simp a)
  | .sin a => .sin (simp a)
  | .cos a => .cos (simp a)
  | .arctan a =>
    let (c, fs) := factorize (simp a)
    if c < 0 then prodOf (-1) [.arctan (prodOf (-c) fs)] else .arctan (prodOf c fs)
  | e => e

/-- Drop a constant factor inside a log. Valid only for a log that is a whole term of the antiderivative (constant
coefficient): `c·log|k·a| = c·log|a| + const`. Inside another function, or times a non-constant, it is wrong. -/
def dropC (a : DExpr) : DExpr :=
  let (_, fs) := factorize a
  if fs.isEmpty then a else prodOf 1 fs

/-- The normal form of an antiderivative: `simp`, then constant factors dropped inside the top-level log terms only. -/
def simpTop (d : DExpr) : DExpr :=
  sumOf ((terms (simp d)).map fun (c, fs) => match fs with
    | [.log (.abs a)] => (c, [.log (.abs (dropC a))])
    | [.log a] => (c, [.log (dropC a)])
    | _ => (c, fs))

end D

/-! ## Polynomials over a field, as coefficient lists (lowest degree first, no trailing zeros) -/

section Poly

variable {L : Type} [Field L] [DecidableEq L]

def trim (p : List L) : List L := (p.reverse.dropWhile (· == 0)).reverse

def padd (p q : List L) : List L :=
  trim <| (List.range (max p.length q.length)).map fun i => p.getD i 0 + q.getD i 0

def pscale (c : L) (p : List L) : List L := trim (p.map (c * ·))

def pneg (p : List L) : List L := p.map (- ·)

def psub (p q : List L) : List L := padd p (pneg q)

def pmul (p q : List L) : List L :=
  if p.isEmpty || q.isEmpty then [] else
  trim <| (List.range (p.length + q.length - 1)).map fun k =>
    ((List.range (k + 1)).map fun i => p.getD i 0 * q.getD (k - i) 0).sum

def pdeg (p : List L) : ℕ := p.length - 1

/-- Division with remainder (`q ≠ []`). Fuel: the degree of `p`. -/
def pdivmod (p q : List L) : List L × List L := Id.run do
  let q := trim q
  if q.isEmpty then return ([], p)
  let lc := q.getLastD 1
  let mut r := trim p
  let mut quo : List L := []
  for _ in [0:p.length + 1] do
    if r.length < q.length then break
    let c := r.getLastD 0 / lc
    let s := r.length - q.length
    let m := List.replicate s 0 ++ [c]
    quo := padd quo m
    r := psub r (pmul m q)
  return (quo, r)

/-- Extended Euclid: `(g, s, t)` with `s·a + t·b = g`, `g` a gcd (not normalized). -/
def pxgcd (a b : List L) : List L × List L × List L := Id.run do
  let mut r0 := trim a; let mut r1 := trim b
  let mut s0 : List L := [1]; let mut s1 : List L := []
  let mut t0 : List L := []; let mut t1 : List L := [1]
  for _ in [0:a.length + b.length + 2] do
    if r1.isEmpty then break
    let (qq, rr) := pdivmod r0 r1
    (r0, r1) := (r1, rr)
    (s0, s1) := (s1, psub s0 (pmul qq s1))
    (t0, t1) := (t1, psub t0 (pmul qq t1))
  return (r0, s0, t0)

/-- **Rioboo's algorithm** for a continuous argument: polynomials `Pₖ` with
`arg(A + iB) = −Σ arctan Pₖ + const` wherever `A` and `B` have no common zero (Bronstein §2.8, LogToAtan:
`(A + iB)(D − iC) = G·(P + i)` with `BD − AC = G = gcd(A, B)`, `P = (AD + BC)/G`). Fuel bounds the recursion. -/
def rioboo : ℕ → List L → List L → List (List L)
  | 0, _, _ => []
  | fuel + 1, A, B =>
    let A := trim A; let B := trim B
    if B.isEmpty then []
    else
      let (P, R) := pdivmod A B
      if R.isEmpty then [P]
      else if A.length < B.length then rioboo fuel (pneg B) A |>.map id
      else
        -- B·D − A·C = G: from s·B + t·A = G take D = s, C = −t.
        let (G, s, t) := pxgcd B A
        let D := s; let C := pneg t
        let P := (pdivmod (padd (pmul A D) (pmul B C)) G).1
        P :: rioboo fuel D C

end Poly

/-! ## Generators and the conjugation on the tower -/

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- A generator as the display sees it. -/
inductive Gen where
  /-- `σt = t`; `disp` is the generator itself (`exp w` or `log w`). -/
  | real (disp : DExpr)
  /-- `t = e^{iw}`, `σt = 1/t`; `w` is the real angle. -/
  | circ (w : DExpr)
  deriving Inhabited

def Gen.isCirc : Gen → Bool
  | .circ _ => true
  | _ => false

/-- The coefficients of a `CPolynomial` (lowest first). -/
def coeffsOf {L : Type} [Field L] [DecidableEq L] (p : CPolynomial L) : List L :=
  trim ((List.range (p.natDegree + 1)).map p.coeff)

/-- Numerator and denominator coefficients at level `0` (over `K`) and at level `n + 1` (over level `n`). -/
def num0 (f : LvlK K 0) : List K := coeffsOf (show Frac K from f).1.num
def den0 (f : LvlK K 0) : List K := coeffsOf (show Frac K from f).1.den
def numS {n : ℕ} (f : LvlK K (n + 1)) : List (LvlK K n) := coeffsOf (show Frac (LvlK K n) from f).1.num
def denS {n : ℕ} (f : LvlK K (n + 1)) : List (LvlK K n) := coeffsOf (show Frac (LvlK K n) from f).1.den

/-- Evaluate a coefficient list at `g` after mapping its coefficients by `φ`. -/
def evalMap {L M : Type} [Field M] (φ : L → M) (g : M) (p : List L) : M :=
  p.foldr (fun c acc => φ c + g * acc) 0

/-- `σ` on level `n`, given the kinds of `t₁, …, tₙ` (`gs[k]` for `t_{k+1}`). -/
def sig (c : ConjK K) (gs : Array Gen) : (n : ℕ) → LvlK K n → LvlK K n
  | 0 => fun f =>
    evalMap (fun a => LvlK.const (c.conj a)) (LvlK.x 0) (num0 f) /
      evalMap (fun a => LvlK.const (c.conj a)) (LvlK.x 0) (den0 f)
  | n + 1 => fun f =>
    let g : LvlK K (n + 1) := if (gs.getD n default).isCirc then (LvlK.t n)⁻¹ else LvlK.t n
    let φ := fun a => LvlK.up (sig c gs n a)
    evalMap φ g (numS f) / evalMap φ g (denS f)

/-- `ι` at level `n`. -/
def iotaL (c : ConjK K) (n : ℕ) : LvlK K n := LvlK.cst n c.iota

/-- The real part `(y + σy)/2`. -/
def reL (c : ConjK K) (gs : Array Gen) (n : ℕ) (y : LvlK K n) : LvlK K n := (y + sig c gs n y) / 2

/-- The imaginary part `(y − σy)/(2i)`. -/
def imL (c : ConjK K) (gs : Array Gen) (n : ℕ) (y : LvlK K n) : LvlK K n :=
  (y - sig c gs n y) / (2 * iotaL c n)

/-- The constant `k` when `y = k` (numerator and denominator of degree `0` at every level). -/
def constOf : (n : ℕ) → LvlK K n → Option K
  | 0, f => match num0 f, den0 f with
    | [], _ => some 0
    | [a], [b] => some (a / b)
    | _, _ => none
  | n + 1, f => match numS f, denS f with
    | [], _ => some 0
    | [a], [b] => constOf n (a / b)
    | _, _ => none

/-! ## Display of a `σ`-fixed element -/

/-- A real rational constant (`reIm` with imaginary part `0`). -/
def constD (c : ConjK K) (a : K) : Except Refuse DExpr :=
  match c.reIm a with
  | some (r, i) => if i == 0 then pure (.rat r) else throw .imagConst
  | none => throw .nonRatConst

/-- `Σ aₖ·Tᵏ` from the displays of the coefficients. -/
def polyD (T : DExpr) (cs : List DExpr) : DExpr :=
  D.sum ((cs.zipIdx).map fun (a, k) => D.mul a (D.pow T k))

/-- Split `p = tʲ·p₀` with `p₀(0) ≠ 0`. -/
def splitT {L : Type} [Field L] [DecidableEq L] (p : List L) : ℕ × List L :=
  let j := (p.takeWhile (· == 0)).length
  (j, p.drop j)

mutual

/-- The display of a `σ`-fixed element of level `n` (its real form). Refuses what it cannot write. -/
partial def realD (c : ConjK K) (gs : Array Gen) : (n : ℕ) → LvlK K n → Except Refuse DExpr
  | 0, f => do
    -- the polynomial part kept separate from the fraction (the lead, 2026-12-22: −x + tan(3x)/3, not one quotient)
    let (quo, rem) := pdivmod (num0 f) (den0 f)
    let q ← quo.mapM (constD c)
    let r ← rem.mapM (constD c)
    let den ← (den0 f).mapM (constD c)
    pure (D.add (polyD .x q) (if rem.isEmpty then .rat 0 else D.div (polyD .x r) (polyD .x den)))
  | n + 1, f => do
    match gs.getD n default with
    | .real T => do
      let (quo, rem) := pdivmod (numS f) (denS f)
      let q ← quo.mapM (realD c gs n)
      let r ← rem.mapM (realD c gs n)
      let den ← (denS f).mapM (realD c gs n)
      pure (D.add (polyD T q) (if rem.isEmpty then .rat 0 else D.div (polyD T r) (polyD T den)))
    | .circ w => do
      let t : LvlK K (n + 1) := LvlK.t n
      let (j, d0) := splitT (denS f)
      if pdeg d0 == 0 then laurentD c gs n w f else
      -- f = A/tʲ + R/(tʲ·D₀): the Laurent part and the proper fraction, each by its real part (f is real, so
      -- Re f = Re(A/tʲ) + Re(R/(tʲ·D₀)))
      let (quo, rem) := pdivmod (numS f) d0
      if quo.isEmpty then circFrac c gs n w f else
      let A : LvlK K (n + 1) := evalMap LvlK.up t quo / t ^ j
      let B := f - A
      let pa ← laurentD c gs n w (reL c gs (n + 1) A)
      let pb ← if rem.isEmpty then pure (.rat 0) else circFrac c gs n w (reL c gs (n + 1) B)
      pure (D.add pa pb)

/-- A real fraction over a circular generator, with a real denominator: `Q = μ·t^{−d/2}·D₀` when `D₀` is
self-reciprocal of even degree, else `D₀·σD₀`. -/
partial def circFrac (c : ConjK K) (gs : Array Gen) (n : ℕ) (w : DExpr) (f : LvlK K (n + 1)) :
    Except Refuse DExpr := do
  let t : LvlK K (n + 1) := LvlK.t n
  let (_, d0) := splitT (denS f)
  let d := pdeg d0
  let Q : LvlK K (n + 1) :=
    if d == 0 then 1 else
    let D0 := evalMap LvlK.up t d0
    let sD0 := sig c gs (n + 1) D0
    let lam := sD0 * t ^ d / D0
    if d % 2 == 0 && (constOf (n + 1) lam).isSome then
      let μ := if lam = -1 then iotaL c (n + 1) * (1 - lam) else 1 + lam
      μ * D0 * (t ^ (d / 2))⁻¹
    else D0 * sD0
  pure (D.div (← laurentD c gs n w (f * Q)) (← laurentD c gs n w Q))

/-- A `σ`-fixed Laurent polynomial in a circular generator `t = e^{iw}`:
`c₀ + Σ_{k>0} 2·(Re cₖ·cos(k·w) − Im cₖ·sin(k·w))`. -/
partial def laurentD (c : ConjK K) (gs : Array Gen) (n : ℕ) (w : DExpr) (P : LvlK K (n + 1)) :
    Except Refuse DExpr := do
  let (j, d0) := splitT (denS P)
  unless d0.length == 1 do throw .notLaurent
  let num := (numS P).map (· / d0.headD 1)
  -- the coefficient of `tᵏ` is `num[k + j]`
  let co := fun (k : ℕ) => num.getD (k + j) 0
  let m := max j (num.length - j)
  let mut terms : List DExpr := [← realD c gs n (reL c gs n (num.getD j 0))]
  for k in List.range (m + 1) do
    if k == 0 then continue
    let ck := co k
    if ck == 0 then continue
    let re ← realD c gs n (reL c gs n ck)
    let im ← realD c gs n (imL c gs n ck)
    let kw := D.mul (.rat k) w
    terms := terms ++ [D.mul (.rat 2) (D.mul re (.cos kw)), D.neg (D.mul (.rat 2) (D.mul im (.sin kw)))]
  pure (D.sum terms)

end

/-! ## Generators from the tower -/

/-- How a complex log generator `log(1 + ιw)` (`w` real) is made real (ADR 0076 §13), by
`log(1 + ιw) = ½·log(1 + w²) + ι·arctan w` (principal logs, real part `1`):
- `one k j`: generator `j < k` is already `log(1 + w²)`; generator `k`'s top is reread as `arctan w`;
- `pair m`: generators `m, m + 1` are `log(1 + ιw)`, `log(1 − ιw)`; their tops are reread as `log(1 + w²)`, `arctan w`;
- `pairB m`: generator `m` is `log(1 + ιw)`, generator `m + 1` is `log(1 + w²)`; `m`'s top is reread as `arctan w`. -/
inductive Sub where
  | one (k j : ℕ) (σ : Int)
  | pair (m : ℕ) (σ : Int)
  | pairB (m : ℕ) (σ : Int)
  deriving BEq, Inhabited

/-- The sign `σ` of `Sub`: the generator is `log(1 + σ·ι·w)`, with `w` chosen so its display does not lead with a minus
(`arctan(x)`, not `−arctan(−x)`; cosmetic, the display is checked). -/
def negLead : DExpr → Bool
  | .neg _ => true
  | .rat q => q < 0
  | .mul a _ => negLead a
  | .add a _ => negLead a
  | _ => false

/-- The sub of level `m + 2`'s two-level kinds, with its sign. -/
def Sub.twoAt (m : ℕ) : Sub → Option (Bool × Int)
  | .pair k σ => if k == m then some (true, σ) else none
  | .pairB k σ => if k == m then some (false, σ) else none
  | _ => none

/-- Generator `j` (the top of level `j + 1`) as an element of level `n`. -/
def genAt (j : ℕ) : (n : ℕ) → LvlK K n
  | 0 => 0
  | n + 1 => if j = n then LvlK.t n else LvlK.up (genAt j n)

/-- **The change of variables** (`Sub`): every element of the tower rewritten in the new, real generators. On reals
it is the identity. -/
partial def substL (c : ConjK K) (subs : List Sub) : (m : ℕ) → LvlK K m → LvlK K m
  | 0, f => f
  | 1, f =>
    let φ := fun a => LvlK.up (substL c subs 0 a)
    evalMap φ (LvlK.t 0) (numS f) / evalMap φ (LvlK.t 0) (denS f)
  | m + 2, f =>
    let tl : LvlK K (m + 2) := LvlK.up (LvlK.t m)
    let th : LvlK K (m + 2) := LvlK.t (m + 1)
    let io : LvlK K (m + 2) := iotaL c (m + 2)
    let two (gLo gHi : LvlK K (m + 2)) : LvlK K (m + 2) :=
      let ψ : LvlK K (m + 1) → LvlK K (m + 2) := fun a =>
        let φ := fun d => LvlK.up (LvlK.up (substL c subs m d))
        evalMap φ gLo (numS a) / evalMap φ gLo (denS a)
      evalMap ψ gHi (numS f) / evalMap ψ gHi (denS f)
    match subs.findSome? (Sub.twoAt m) with
    | some (true, σ) => two (tl / 2 + (σ : LvlK K (m + 2)) * io * th) (tl / 2 - (σ : LvlK K (m + 2)) * io * th)
    | some (false, σ) => two (th / 2 + (σ : LvlK K (m + 2)) * io * tl) th
    | none =>
      let φ := fun a => LvlK.up (substL c subs (m + 1) a)
      let g : LvlK K (m + 2) := match subs.find? (fun x => match x with | .one k _ _ => k == m + 1 | _ => false) with
        | some (.one _ j σ) => genAt j (m + 2) / 2 + (σ : LvlK K (m + 2)) * io * th
        | _ => th
      evalMap φ g (numS f) / evalMap φ g (denS f)

/-- The element of level `n` that `y` (of level `n + 1`) is, when it does not involve the top generator. -/
def downOf {n : ℕ} (y : LvlK K (n + 1)) : Option (LvlK K n) :=
  match numS y, denS y with
  | [], _ => some 0
  | [a], [b] => some (a / b)
  | _, _ => none

/-- The upper generator of a two-level `Sub` (`pair` or `pairB`): generator `m + 1` is `log u`, generator `m`
(pending) is `log u'` with `Re u' = 1`, `w = Im u'`. -/
def pairUp (c : ConjK K) (gs : Array Gen) (subs : List Sub) (pend : List ℕ) (m : ℕ) (T : TowerK K (m + 1))
    (u : LvlK K (m + 1)) : Except Refuse (Array Gen × List Sub × List ℕ) :=
  match T with
  | .snoc _ (.log u' _) => do
    let some ud := downOf u | throw .complexLog
    let u' := substL c subs m u'
    let g0 := gs.pop
    unless reL c g0 m u' = 1 do throw .complexLog
    let w0 := imL c g0 m u'
    let (w, σ) := if negLead (← realD c g0 m w0) then (-w0, (-1 : Int)) else (w0, 1)
    let wd ← realD c g0 m w
    let ell : Gen := .real (.log (D.add (.rat 1) (.zpow wd 2)))
    if ud = sig c g0 m u' && !(ud = u') then
      return ((g0.push ell).push (.real (.arctan wd)), .pair m σ :: subs, pend.erase m)
    else if ud = 1 + w * w then
      return ((g0.push (.real (.arctan wd))).push ell, .pairB m σ :: subs, pend.erase m)
    else throw .complexLog
  | _ => throw .complexLog

/-- `pairUp` at level `n ≥ 1`. -/
def pairUpN (c : ConjK K) (gs : Array Gen) (subs : List Sub) (pend : List ℕ) :
    (n : ℕ) → TowerK K n → LvlK K n → Except Refuse (Array Gen × List Sub × List ℕ)
  | 0, _, _ => throw .complexLog
  | m + 1, T, u => pairUp c gs subs pend m T u

/-- The generators' kinds and displays, bottom up, the changes of variables (`Sub`), the pending lower halves, and
the real log generators' arguments (lifted to level `n`). A complex log is taken only when it is `log(1 + ιw)` with
`w` real and `log(1 + w²)` is an earlier generator (`one`) or the next one, or the next is `log(1 − ιw)`. -/
def gensOfP (c : ConjK K) : (n : ℕ) → TowerK K n →
    Except Refuse (Array Gen × List Sub × List ℕ × List (ℕ × LvlK K n))
  | 0, .base => pure (#[], [], [], [])
  | n + 1, .snoc T s => do
    let (gs, subs, pend, args) ← gensOfP c n T
    let args' := args.map fun (j, a) => (j, LvlK.up a)
    let pending := n ≥ 1 && pend.contains (n - 1)
    match s with
    | .exp b =>
      if pending then throw .complexLog
      let b := substL c subs n b
      let sb := sig c gs n b
      if sb = b then return (gs.push (.real (.exp (← realD c gs n b))), subs, pend, args')
      else if sb = -b then return (gs.push (.circ (← realD c gs n (b / iotaL c n))), subs, pend, args')
      else throw .mixedExp
    | .log u _ =>
      let u := substL c subs n u
      if pending then
        let (gs2, subs2, pend2) ← pairUpN c gs subs pend n T u
        let isB := subs2.any fun x => match x with | .pairB k _ => k == n - 1 | _ => false
        let args2 := if isB then (n, LvlK.up u) :: args' else args'
        return (gs2, subs2, pend2, args2)
      if sig c gs n u = u then
        return (gs.push (.real (.log (← realD c gs n u))), subs, pend, (n, LvlK.up u) :: args')
      -- a complex log: `log(1 + ιw)`, `w` real
      if reL c gs n u = 1 then
        let w0 := imL c gs n u
        let (w, σ) := if negLead (← realD c gs n w0) then (-w0, (-1 : Int)) else (w0, 1)
        match args.find? (fun (_, a) => a = 1 + w * w) with
        | some (j, _) =>
          return (gs.push (.real (.arctan (← realD c gs n w))), .one n j σ :: subs, pend, args')
        | none => return (gs.push (.real (.rat 0)), subs, n :: pend, args')
      else throw .complexLog

/-- The generators' kinds and displays, bottom up. -/
def gensOf (c : ConjK K) (n : ℕ) (T : TowerK K n) : Except Refuse (Array Gen) := do
  let (gs, _, pend, _) ← gensOfP c n T
  unless pend.isEmpty do throw .complexLog
  pure gs

/-! ## The argument of an element -/

/-- Rioboo over `ℚ[x]`: the argument of a polynomial in `x` with constant coefficients. -/
def argPoly0 (c : ConjK K) (p : List K) : Except Refuse DExpr := do
  let ab ← p.mapM fun a => match c.reIm a with
    | some ri => pure ri
    | none => throw .nonRatConst
  let A := ab.map (·.1); let B := ab.map (·.2)
  let Ps := rioboo (A.length + B.length + 2) A B
  pure (D.neg (D.sum (Ps.map fun P => .arctan (polyD .x (P.map DExpr.rat)))))

mutual

/-- A continuous argument of `u` (up to a constant), as a formula. -/
partial def argD (c : ConjK K) (gs : Array Gen) : (n : ℕ) → LvlK K n → Except Refuse DExpr
  | 0, u => do pure (D.sub (← argPoly0 c (num0 u)) (← argPoly0 c (den0 u)))
  | n + 1, u => do pure (D.sub (← argPolyS c gs n (numS u)) (← argPolyS c gs n (denS u)))

/-- The argument of a polynomial in the top generator `t_{n+1}` of level `n + 1`. -/
partial def argPolyS (c : ConjK K) (gs : Array Gen) (n : ℕ) (p : List (LvlK K n)) : Except Refuse DExpr := do
  match gs.getD n default with
  | .real T =>
    if p.length ≤ 1 then argD c gs n (p.headD 0)
    else
      let A := p.map (reL c gs n); let B := p.map (imL c gs n)
      let Ps := rioboo (A.length + B.length + 2) A B
      let ds ← Ps.mapM fun P => do pure (DExpr.arctan (polyD T (← P.mapM (realD c gs n))))
      pure (D.neg (D.sum ds))
  | .circ w =>
    let (j, p0) := splitT p
    let lin := D.mul (.rat j) w
    match p0 with
    | [b] => pure (D.add lin (← argD c gs n b))
    | [b, a] => do
      -- `a·E + b = a·(E − r)`, `r = −b/a` a constant
      let r := -b / a
      let some rc := constOf n r | throw .nonConstRoot
      let some (re, im) := c.reIm rc | throw .nonRatConst
      let m2 := re * re + im * im
      if m2 == 1 then throw .unitCircleRoot
      let t : LvlK K (n + 1) := LvlK.t n
      let z : LvlK K (n + 1) := if m2 < 1 then 1 - LvlK.up r * t⁻¹ else 1 - t / LvlK.up r
      let reZ ← realD c gs (n + 1) (reL c gs (n + 1) z)
      let imZ ← realD c gs (n + 1) (imL c gs (n + 1) z)
      let base := D.add (← argD c gs n a) (.arctan (D.div imZ reZ))
      pure (D.add lin (if m2 < 1 then D.add w base else base))
    | _ => throw .circDeg2

end

/-! ## The entry point -/

mutual
/-- **Provably positive on ℝ, by syntax** (the lead, 2026-12-23: one form, `log(1 + x²)`, not also `log|1 + x²|`):
a positive rational, an exponential, and sums and products of these with nonnegative terms (even powers). Sound,
not complete; used only to drop `|·|` in `log|u|` (the display is checked, and `log u`'s condition `u > 0` then holds
everywhere `log|u|`'s did). -/
partial def posD : DExpr → Bool
  | .rat q => 0 < q
  | .exp _ => true
  | .add a b => (posD a && nonnegD b) || (nonnegD a && posD b)
  | .mul a b => posD a && posD b
  | .zpow a _ => posD a
  | .inv a => posD a
  | _ => false
/-- Nonnegative on ℝ, by syntax: positive, or an even power, or sums and products of nonnegative terms. -/
partial def nonnegD : DExpr → Bool
  | .zpow _ k => k % 2 == 0 && 0 ≤ k
  | .add a b => nonnegD a && nonnegD b
  | .mul a b => (nonnegD a && nonnegD b) || (posD a && posD b)
  | d => posD d
end

/-- `log|u|`: `log|u|` when `σu = u` (`log u` when `u` is provably positive), else `½·log(u·σu)`. -/
def logAbsD (c : ConjK K) (gs : Array Gen) (n : ℕ) (u : LvlK K n) : Except Refuse DExpr := do
  let su := sig c gs n u
  if su = u then
    let d ← realD c gs n u
    pure (if posD d then .log d else .log (.abs d))
  else pure (D.mul (.rat (1 / 2)) (.log (← realD c gs n (u * su))))

/-- A root sum `Σ_{R(α)=0} α·log S(α)` whose roots are all simple and in `K`, as log terms `(α, S(α))`. -/
def rootLogs (c : ConjK K) {n : ℕ} (rs : S2.RootSumC K (LvlK K n)) : Except Refuse (List (K × LvlK K n)) := do
  let some αs := c.roots rs.R | throw .rootSum
  pure (αs.map fun α => (α, evalMap id (LvlK.cst n α) (coeffsOf rs.S)))

/-- **`RealForm.ofTower`.** The real form of `v + Σ cⱼ·log uⱼ + Σ root sums` over the tower `T`, as a formula tree.
Root sums are taken when all their roots are simple and in `K` (`ConjK.roots`); otherwise `Refuse.rootSum`.
Untrusted: the caller checks it. -/
def ofTower (c : ConjK K) {n : ℕ} (T : TowerK K n) (v : LvlK K n) (logs : List (K × LvlK K n))
    (roots : List (S2.RootSumC K (LvlK K n)) := []) : Except Refuse DForm := do
  let (gs, ps, pend, _) ← gensOfP c n T
  unless pend.isEmpty do throw .complexLog
  let v := substL c ps n v
  let logs := logs.map fun (a, u) => (a, substL c ps n u)
  let main ← realD c gs n (reL c gs n v)
  let mut terms : List DExpr := [main]
  let extra := (← roots.mapM (rootLogs c)).map (·.map fun (a, u) => (a, substL c ps n u))
  for (a, u) in logs ++ extra.flatten do
    let some (re, im) := c.reIm a | throw .nonRatConst
    if re != 0 then terms := terms ++ [D.mul (.rat re) (← logAbsD c gs n u)]
    if im != 0 then terms := terms ++ [D.mul (.rat (-im)) (← argD c gs n u)]
  pure ⟨D.simpTop (D.sum terms), []⟩

/-! ## Numeric evaluation (tests, DispCheck-style sampling) -/

/-- The value at `t` in floating point (`none` off the domain or for constructs it does not read). -/
partial def evalF (t : Float) : DExpr → Option Float
  | .x => some t
  | .rat q => some (Float.ofInt q.num / Float.ofNat q.den)
  | .pi => some 3.141592653589793
  | .add a b => do pure ((← evalF t a) + (← evalF t b))
  | .mul a b => do pure ((← evalF t a) * (← evalF t b))
  | .neg a => do pure (-(← evalF t a))
  | .inv a => do let y ← evalF t a; if y == 0 then none else pure (1 / y)
  | .zpow a k => do
    let y ← evalF t a
    if k ≥ 0 then pure (y ^ Float.ofInt k) else if y == 0 then none else pure (1 / y ^ Float.ofInt (-k))
  | .rpow a q => do
    let y ← evalF t a
    if y > 0 then pure (y ^ (Float.ofInt q.num / Float.ofNat q.den)) else none
  | .exp a => do pure (Float.exp (← evalF t a))
  | .log a => do let y ← evalF t a; if y == 0 then none else pure (Float.log y.abs)
  | .abs a => do pure (← evalF t a).abs
  | .sin a => do pure (Float.sin (← evalF t a))
  | .cos a => do pure (Float.cos (← evalF t a))
  | .tan a => do pure (Float.tan (← evalF t a))
  | .cot a => do let y ← evalF t a; if y.sin == 0 then none else pure (y.cos / y.sin)
  | .sec a => do let y ← evalF t a; if y.cos == 0 then none else pure (1 / y.cos)
  | .csc a => do let y ← evalF t a; if y.sin == 0 then none else pure (1 / y.sin)
  | .arctan a => do pure (Float.atan (← evalF t a))
  | .arcsin a => do pure (Float.asin (← evalF t a))
  | .arccos a => do pure (Float.acos (← evalF t a))
  | _ => none

end Risch.Tool.RealForm
