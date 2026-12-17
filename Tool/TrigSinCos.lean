import Tool.TrigBack
import Tool.Special

/-!
# ADR 0070 U4b: interval trig answers back in sin and cos (untrusted display rewrite, checked by DispCheck)

An answer `R(t) + Σ aᵢ·log|uᵢ(t)|` in `t = tan y`, `y = qx/2`, with no root sums, rewritten in sin and cos of `qx`
through the half-angle identities (the lead, 2026-12-16). With `s = sin y`, `c = cos y`, a polynomial `p(t)` of
degree `d` is `P(s, c)/cᵈ`, where `P` is `p` homogenized; an even-degree `P` is a trig polynomial in `qx`
(`TrigBack.back`).

* **Logs.** `log|p(t)| = log|P(s, c)| − d·log|c|`. For odd `d`, `log|P| = ½·log(P²)`. A monomial `k·tʲ` stays
  as `j·log|tan y|`. The `log|c|` terms collect into `½·log(1 + cos qx)` (`c² = (1 + cos qx)/2`, the constant
  joins `C`).
* **Rational part.** `N(t)/D(t) = N_h/D_h` (homogenized to one degree). Unless `D_h` is already even in `s`, top
  and bottom are multiplied by `D_h(−s, c)`, which makes the bottom a polynomial in `cos qx`. A bottom
  `A·cos(qx)` splits into `tan(qx)` and `sec(qx)` terms (the constant joins `C`).

Targets: `tan x → −log|cos x|`, `sec²x → tan x`, `1/(1 + sin x) → tan x − sec x`; `1/sin x` keeps
`log|tan(x/2)|`. The caller checks the result with `DispCheck` and keeps the `t`-form if the check fails.
-/

namespace Risch.Tool.TrigSinCos

open Risch Risch.Build TrigBack Special

/-- Coefficients, lowest degree first. -/
def coeffs (p : Poly ℚ) : List ℚ := (List.range (p.natDegree + 1)).map p.coeff

def toPoly (l : List ℚ) : Poly ℚ :=
  l.zipIdx.foldl (fun acc (a, j) => acc + CompPoly.CPolynomial.C a * CompPoly.CPolynomial.X ^ j) 0

/-- A homogeneous polynomial of even degree `2k` in `(s, c)` (coefficient of `sʲc^{2k−j}` at `j`) as a trig
polynomial in `2y`. -/
def four (h : List ℚ) : Option Fourier :=
  if h.length % 2 != 1 then none else
  let k := h.length / 2
  TrigBack.back (toPoly h) ((CompPoly.CPolynomial.C 1 + CompPoly.CPolynomial.X ^ 2) ^ k)

def fscale (σ : ℚ) (f : Fourier) : Fourier :=
  ⟨σ * f.const, f.terms.map fun (r, A, B) => (r, σ * A, σ * B)⟩

/-- Scale by a positive constant so that the constant term, or else the first coefficient, is ±1. -/
def leadOf (f : Fourier) : ℚ :=
  if f.const != 0 then f.const else
    match f.terms with
    | (_, A, B) :: _ => if A != 0 then A else B
    | [] => 1

/-- Scale so the leading coefficient is ±1 (`signed`: exactly 1, for an argument inside |…|, where the sign is free). -/
def fnorm (f : Fourier) (signed : Bool := false) : Fourier :=
  let lead := leadOf f
  if lead == 0 then f else fscale (1 / (if signed then lead else |lead|)) f

/-- Scale to coprime integer coefficients, leading coefficient positive (inside |…| or a square, where only the
ratio matters up to a constant). -/
def fint (f : Fourier) : Fourier :=
  let cs : List ℚ := f.const :: f.terms.flatMap fun (_, A, B) => [A, B]
  let nz := cs.filter (· != 0)
  let l : Nat := nz.foldl (fun acc q => Nat.lcm acc q.den) 1
  let g : Nat := nz.foldl (fun acc q => Nat.gcd acc q.num.natAbs) 0
  if g == 0 then f else
  let σ : ℚ := (l : ℚ) / (g : ℚ)
  let f := fscale σ f
  if leadOf f < 0 then fscale (-1) f else f

/-- Positive everywhere: the constant exceeds the sum of the other coefficients' sizes. -/
def alwaysPos (f : Fourier) : Bool :=
  f.const > f.terms.foldl (fun acc (_, A, B) => acc + |A| + |B|) 0

def qText (q : ℚ) : String := if q.den == 1 then s!"{q.num.natAbs}" else s!"{q.num.natAbs}/{q.den}"

/-- Signed parts joined: `a − b + c`. -/
def joinParts (parts : List (Bool × String)) : String :=
  match parts with
  | [] => "0"
  | (n0, t0) :: rest =>
    (if n0 then "−" else "") ++ t0 ++ String.join (rest.map fun (n, t) => (if n then " − " else " + ") ++ t)

/-- The trig polynomial with its constant, e.g. `1 + sin(x)`. -/
def ftext (f : Fourier) (lin : ℚ → String) (q : ℚ) : String :=
  let cpart : List (Bool × String) := if f.const == 0 then [] else [(decide (f.const < 0), qText f.const)]
  let tparts : List (Bool × String) := f.terms.flatMap fun (r, A, B) =>
    (if A != 0 then [(decide (A < 0), coefText |A| ++ s!"cos({lin (r * q)})")] else []) ++
    (if B != 0 then [(decide (B < 0), coefText |B| ++ s!"sin({lin (r * q)})")] else [])
  joinParts (cpart ++ tparts)

/-- The log part, collected: `log|tan y|`'s coefficient, `log|cos y|`'s, and `(coefficient, bars, argument)`. -/
structure Logs where
  tanC : ℚ := 0
  cosC : ℚ := 0
  terms : List (ℚ × Bool × String) := []

def Logs.add (L : Logs) (a : ℚ) (bars : Bool) (arg : String) : Logs :=
  match L.terms.find? (fun (_, b, t) => b == bars && t == arg) with
  | some _ => { L with terms := L.terms.map fun (c, b, t) => if b == bars && t == arg then (c + a, b, t) else (c, b, t) }
  | none => { L with terms := L.terms ++ [(a, bars, arg)] }

/-- `a·log|p(t)|` into the collection. -/
def logPoly (lin : ℚ → String) (q : ℚ) (a : ℚ) (p0 : List ℚ) (L : Logs) : Option Logs :=
  let p := trim p0
  if p.length ≤ 1 then some L else
  let d := p.length - 1
  match monomial p with
  | some (_, j) => some { L with tanC := L.tanC + a * j }
  | none =>
    let L := { L with cosC := L.cosC - a * d }
    if d % 2 == 0 then do
      let f := fint (← four p)
      if f.terms.isEmpty then pure L else pure (L.add a (!alwaysPos f) (ftext f lin q))
    else do
      let f := fint (← four (pmul p p))
      if f.terms.isEmpty then pure L else pure (L.add (a / 2) false (ftext f lin q))

/-- The rational part `N/D` as signed text parts, or `none` (outside the rewrite). -/
def ratParts (lin : ℚ → String) (q : ℚ) (N D : Poly ℚ) : Option (List (Bool × String)) := do
  let n := trim (coeffs N)
  let d := trim (coeffs D)
  if n.isEmpty then return []
  if d.isEmpty then none
  let M := max n.length d.length - 1
  let pad (l : List ℚ) (k : Nat) : List ℚ := l ++ List.replicate (k + 1 - l.length) 0
  let evenS (l : List ℚ) : Bool := l.zipIdx.all fun (a, j) => j % 2 == 0 || a == 0
  let (nh, dh) :=
    if evenS d then
      if M % 2 == 0 then (pad n M, pad d M) else (pad n (M + 1), pad d (M + 1))
    else
      let conj := (pad d M).zipIdx.map fun (a, j) => if j % 2 == 1 then -a else a
      (pmul (pad n M) conj, pmul (pad d M) conj)
  let Nf ← four nh
  let Df ← four dh
  match Df.const, Df.terms with
  | c0, [] =>
    if c0 == 0 then none else
    let f := fscale (1 / c0) Nf
    let tp : List (Bool × String) := f.terms.flatMap fun (r, A, B) =>
      (if A != 0 then [(decide (A < 0), coefText |A| ++ s!"cos({lin (r * q)})")] else []) ++
      (if B != 0 then [(decide (B < 0), coefText |B| ++ s!"sin({lin (r * q)})")] else [])
    return tp
  | 0, [(1, A, 0)] =>
    if A == 0 then none else
    -- (k₀ + a·cos qx + b·sin qx)/(A·cos qx) = (k₀/A)·sec qx + a/A + (b/A)·tan qx; higher harmonics: none
    if Nf.terms.any (fun (r, _, _) => r != 1) then none else
    let b := (Nf.terms.foldl (fun acc (_, _, B) => acc + B) 0) / A
    let k := Nf.const / A
    return (if b != 0 then [(decide (b < 0), coefText |b| ++ s!"tan({lin q})")] else []) ++
      (if k != 0 then [(decide (k < 0), coefText |k| ++ s!"sec({lin q})")] else [])
  | k, [(2, B, 0)] =>
    -- `k(1 ± cos 2qx)` = `2k·cos²qx` or `2k·sin²qx`, over a numerator `α + β·cos 2qx + γ·sin 2qx`:
    -- `(α − β)/(2k)·tan² + (γ/k)·tan` or `(α + β)/(2k)·cot² + (γ/k)·cot` (constants join C)
    -- first harmonics `a·cos qx + b·sin qx` over `2k·cos²qx`: `(a/2k)·sec + (b/2k)·tan·sec`; over `2k·sin²qx`:
    -- `(a/2k)·cot·csc + (b/2k)·csc`
    if k == 0 || (B != k && B != -k) || Nf.terms.any (fun (r, _, _) => r != 2 && r != 1) then none else
    let sumR (r : Nat) (sel : ℚ × ℚ → ℚ) : ℚ :=
      Nf.terms.foldl (fun acc (r', A, C) => if r' == r then acc + sel (A, C) else acc) 0
    let α := Nf.const
    let β := sumR 2 (·.1)
    let γ := sumR 2 (·.2)
    let a1 := sumR 1 (·.1) / (2 * k)
    let b1 := sumR 1 (·.2) / (2 * k)
    let tanCase := B == k
    let (f, sq) := if tanCase then ("tan", (α - β) / (2 * k)) else ("cot", (α + β) / (2 * k))
    let lin1 := γ / k
    let (fa, fb) := if tanCase then (s!"sec({lin q})", s!"tan({lin q})·sec({lin q})")
      else (s!"cot({lin q})·csc({lin q})", s!"csc({lin q})")
    let one (c : ℚ) (t : String) : List (Bool × String) := if c != 0 then [(decide (c < 0), coefText |c| ++ t)] else []
    return one sq s!"{f}({lin q})²" ++ one lin1 s!"{f}({lin q})" ++ one a1 fa ++ one b1 fb
  | _, _ =>
    -- a general quotient; the denominator's leading coefficient made 1
    let σ : ℚ := 1 / leadOf Df
    let nt := ftext (fscale σ Nf) lin q
    let dt := ftext (fscale σ Df) lin q
    let single := !((nt.drop 1).toString.contains " + " || (nt.drop 1).toString.contains " − ")
    if single then
      let neg := nt.startsWith "−"
      return [(neg, s!"{if neg then (nt.drop 1).toString else nt}/({dt})")]
    else return [(false, s!"({nt})/({dt})")]

/-- **The rewrite.** `V` is the rational part, `logs` the `(coefficient, argument)` pairs, both rational functions
in `t` (`.x`); `q` from `y = qx/2`; `lin r` prints `r·x`; `half` is `tan(qx/2)`'s text. -/
def rewrite (lin : ℚ → String) (q : ℚ) (half : String) (V : Poly ℚ × Poly ℚ)
    (logs : List (ℚ × Poly ℚ × Poly ℚ)) : Option String := do
  let rat ← ratParts lin q V.1 V.2
  let mut L : Logs := {}
  -- U4c: `c·log|t + 1| − c·log|t − 1|` is `c·log|sec qx + tan qx|`, as `(1 + t)/(1 − t) = sec qx + tan qx`
  let items : List (ℚ × List ℚ) := logs.flatMap fun (a, N, D) => [(a, trim (coeffs N)), (-a, trim (coeffs D))]
  let linAt (p : List ℚ) (b : ℚ) : Bool := p.length == 2 && p.getD 1 0 != 0 && p.getD 0 0 / p.getD 1 0 == b
  let cp := items.foldl (fun acc (a, p) => if linAt p 1 then acc + a else acc) 0
  let cm := items.foldl (fun acc (a, p) => if linAt p (-1) then acc + a else acc) 0
  let pair := cp != 0 && cm == -cp
  let items := if pair then items.filter (fun (_, p) => !(linAt p 1 || linAt p (-1))) else items
  if pair then L := L.add cp true s!"sec({lin q}) + tan({lin q})"
  for (a, p) in items do
    L ← logPoly lin q a p L
  -- `log|tan y| = log|sin y| − log|cos y|`, `log|sin y| = ½·log(1 − cos qx)`, `log|cos y| = ½·log(1 + cos qx)`;
  -- `log|sin y| + log|cos y| = log|sin qx|` (constants join C). A lone `log|tan y|` stays.
  let tC := L.tanC
  let cC := L.cosC
  if tC != 0 && cC == 2 * tC then
    L := { L.add tC true s!"sin({lin q})" with tanC := 0, cosC := 0 }
  else if tC != 0 && cC != 0 then
    L := { (L.add (tC / 2) false (ftext ⟨1, [(1, -1, 0)]⟩ lin q)).add ((cC - tC) / 2) false
      (ftext ⟨1, [(1, 1, 0)]⟩ lin q) with tanC := 0, cosC := 0 }
  else if cC != 0 then
    L := { L.add (cC / 2) false (ftext ⟨1, [(1, 1, 0)]⟩ lin q) with cosC := 0 }
  let logParts : List (Bool × String) := L.terms.filterMap fun (a, bars, arg) =>
    if a == 0 then none else
    some (decide (a < 0), coefText |a| ++ (if bars then s!"log|{arg}|" else s!"log({arg})"))
  let tanPart : List (Bool × String) :=
    if L.tanC == 0 then [] else [(decide (L.tanC < 0), coefText |L.tanC| ++ s!"log|{half}|")]
  let parts := rat ++ logParts ++ tanPart
  if parts.isEmpty then none
  pure (joinParts parts)

end Risch.Tool.TrigSinCos
