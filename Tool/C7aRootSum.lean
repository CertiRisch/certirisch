import Tool.DispCheck
import Tool.Answer
import Tool.RealRoots
import Tool.C7aPrint

/-!
# ADR 0065 C7a, step 2: sums over the roots of `μ` (untrusted display, checked numerically)

A C7a answer is `v + Σ_b Σ_{μ_b(ρ) = 0} Σ_{(c, u)} c(ρ)·log u(ρ)` (A-D2′). `Tool/C7a.lean`'s `answerInT` writes the
blocks with `μ` of degree 1 or 2 out explicitly. A block with `μ` of degree 3 or more is printed here as a sum over the
roots of `μ`, in the tool's root-sum notation (`Σ_{P(α) = 0} …`, as `rootSumText`):

  `Σ_{P(α) = 0} C(α)*log(U(α))`,

with `P` the integer multiple of `μ`, `C` and `U`'s coefficients reduced modulo `μ` (the same values at its roots).

**The check reads the printed text back.** `sumsOf` splits the display into its explicit part and its sums and parses
each piece again (`P` and `C` exactly, as polynomials in `α`; `U` as a source tree). At sample points where the
integrand is finite, the derivative of the explicit part (a central difference, extrapolated), plus `Re Σ_α C(α)·U′(α)/U(α)` over the complex roots
of `P` (Durand–Kerner, `SelfCheck.roots`; `U′` by central differences, so no branch of `log` is involved), must agree
with the integrand, and the imaginary part must vanish. This is a numerical guard on the printed text, not a proof.
-/

namespace Risch.Tool.C7aRootSum

open Risch Risch.Build Risch.Tool SelfCheck

/-! ## Reading a printed sum back -/

/-- `α`'s name while parsing: `DispCheck.prep` (`Display.asciiText`) writes `α` as `a`. -/
def aName : String := "a"

/-- A source tree as a polynomial in `α` over `ℚ` (sums, products, natural powers, rationals); `none` otherwise. -/
partial def srcPoly : Src → Option (Poly ℚ)
  | .num t => (parseNum t).map CompPoly.CPolynomial.C
  | .ident n => if n == aName then some CompPoly.CPolynomial.X else none
  | .paren a => srcPoly a
  | .add a b => do pure ((← srcPoly a) + (← srcPoly b))
  | .sub a b => do pure ((← srcPoly a) - (← srcPoly b))
  | .mul a b => do pure ((← srcPoly a) * (← srcPoly b))
  | .neg a => do pure (-(← srcPoly a))
  | .div a b => do
    let q ← srcPoly b
    if q.natDegree ≠ 0 || q.coeff 0 = 0 then none
    pure ((← srcPoly a) * CompPoly.CPolynomial.C (q.coeff 0)⁻¹)
  | .pow a (.num t) => do
    let k ← t.toNat?
    pure ((← srcPoly a) ^ k)
  | _ => none

/-- `z^k` for an integer `k` (`|k| ≤ 64`). -/
def cpow (z : C) (k : Int) : Option C :=
  if k.natAbs > 64 then none else
  let p := (List.range k.natAbs).foldl (fun acc _ => acc * z) (⟨1, 0⟩ : C)
  if k ≥ 0 then some p else if p.abs == 0 then none else some (C.div ⟨1, 0⟩ p)

/-- A function of the display at a real argument, as `DispCheck.evalSrc` reads it. -/
def realApp (f : String) (y : Float) : Option Float :=
  match f with
  | "exp" => some (Float.exp y)
  | "log" | "ln" => if y > 0 then some (Float.log y) else none
  | "sqrt" => if y ≥ 0 then some (Float.sqrt y) else none
  | "abs" => some (Float.abs y)
  | "arctan" | "atan" => some (Float.atan y)
  | "inv" => if y == 0 then none else some (1 / y)
  | _ => none

/-- A source tree in complex doubles: `v` at the real `x`, `α` at the complex `a`. A real subexpression is evaluated as
`DispCheck.evalSrc` does (so roots and fractional powers are the principal real ones, undefined for a negative base);
a complex one admits only `+ − × ÷`, integer powers and `exp`. `none` where undefined or not finite. -/
partial def evalC (v : String) (a : C) (s : Src) (x : Float) (y : Option Float := none) : Option C := do
  let r ← match s with
    | .num t => (parseNum t).map fun q => C.ofF (Float.ofInt q.num / Float.ofNat q.den)
    | .ident n =>
      if n == aName then some a else
      match y with
      | some yv => if n == "y" then some (C.ofF yv) else (C7aPrint.evalXY (.ident n) x yv).map C.ofF
      | none => (DispCheck.evalSrc v (.ident n) x).map C.ofF
    | .paren b => evalC v a b x y
    | .add b c => return (← evalC v a b x y) + (← evalC v a c x y)
    | .sub b c => return (← evalC v a b x y) - (← evalC v a c x y)
    | .mul b c => return (← evalC v a b x y) * (← evalC v a c x y)
    | .div b c => do
      let d ← evalC v a c x y
      if d.abs == 0 then none else return C.div (← evalC v a b x y) d
    | .neg b => do let z ← evalC v a b x y; return ⟨-z.re, -z.im⟩
    | .pow b e => do
      let ev ← evalC v a e x y
      if ev.im != 0 then none
      let z ← evalC v a b x y
      if z.im == 0 then
        let r := Float.pow z.re ev.re
        if r.isNaN || r.isInf then none else return C.ofF r
      let k := ev.re.round
      if Float.abs (ev.re - k) > 1e-12 then none
      cpow z (if k < 0 then -((-k).toUInt64.toNat : Int) else (k.toUInt64.toNat : Int))
    | .app f b => do
      let z ← evalC v a b x y
      if z.im == 0 then (realApp f z.re).map C.ofF
      else if f == "exp" then
        let m := Float.exp z.re
        some ⟨m * Float.cos z.im, m * Float.sin z.im⟩
      else none
    | .call _ _ => none
  if r.re.isNaN || r.re.isInf || r.im.isNaN || r.im.isInf then none else some r

/-! ## Splitting a display into its explicit part and its sums -/

/-- One printed sum, read back: `P` and `C` exactly, `U` as a source tree. -/
structure Sum where
  P : Poly ℚ
  Cf : Poly ℚ
  U : Src

/-- The text inside the parenthesis that `s` starts with, and what follows it. -/
def inParens (s : String) : Option (String × String) := Id.run do
  let cs := s.toList
  if cs.head? != some '(' then return none
  let mut depth : Nat := 0
  let mut i : Nat := 0
  for c in cs do
    if c == '(' then depth := depth + 1
    if c == ')' then
      depth := depth - 1
      if depth == 0 then
        return some (String.ofList ((cs.drop 1).take (i - 1)), String.ofList (cs.drop (i + 1)))
    i := i + 1
  return none

/-- A piece of the display, as the parser reads it (`α` renamed). -/
def readPiece (t : String) : Option Src :=
  (parse ((DispCheck.prep t).replace "α" aName)).toOption

/-- **Split a display** `E + Σ_{P = 0} (C)*log(U) + …` into the explicit part `E` (`none` when there is none) and the
sums, each read back. `none` if any piece does not read back in this shape. -/
def sumsOf (t : String) : Option (Option Src × List Sum) := do
  let parts := t.splitOn "Σ_{"
  let head := parts.headD ""
  let head := if head.endsWith " + " then (head.dropEnd 3).toString else head
  let expl ← if head.trimAscii.isEmpty then pure none else (readPiece head).map some
  let sums ← (parts.drop 1).mapM fun p => do
    let p := if p.endsWith " + " then (p.dropEnd 3).toString else p
    let [pt, rest] := p.splitOn " = 0} " | none
    let (ct, rest) ← inParens rest
    if !rest.startsWith "*log" then none
    let (ut, rest) ← inParens (rest.drop 4).toString
    if !rest.isEmpty then none
    let P ← srcPoly (← readPiece pt)
    let Cp ← srcPoly (← readPiece ct)
    let U ← readPiece ut
    if P.natDegree < 1 then none
    pure ({ P := P, Cf := Cp, U := U } : Sum)
  if sums.isEmpty then none
  pure (expl, sums)

/-! ## The check -/

/-- `p(z)` in complex doubles. -/
def pqAt (p : Poly ℚ) (z : C) : C :=
  peval ((List.range (p.natDegree + 1)).map fun k => let q := p.coeff k; C.ofF (Float.ofInt q.num / Float.ofNat q.den)) z

/-- The sums' derivative at `x`: `Σ_α C(α)·U′(α)/U(α)` over the complex roots of each `P`. -/
def sumsDeriv (v : String) (ss : List Sum) (x h : Float) : Option C := do
  let mut tot : C := ⟨0, 0⟩
  for s in ss do
    let rs := roots ((List.range (s.P.natDegree + 1)).map fun k =>
      let q := s.P.coeff k; Float.ofInt q.num / Float.ofNat q.den)
    for α in rs do
      let u0 ← evalC v α s.U x
      let up ← evalC v α s.U (x + h)
      let um ← evalC v α s.U (x - h)
      if u0.abs < 1e-12 then none
      tot := tot + pqAt s.Cf α * C.div (C.div (up - um) (C.ofF (2 * h))) u0
  pure tot

/-- The least number of accepted points (well-conditioned and agreeing) for `check` (lead, 2026-12-21: a check that
skips ill-conditioned points must still rest on at least six points spread over the interval; with fewer, the answer
stays proved and is not printed). -/
def minGood : Nat := 6

/-- The spread rule: the accepted points span (largest minus smallest) at least half of what the defined points span
(the points where the integrand and every piece are defined: accepted, failed or skipped). Relative, not absolute, so
that a display defined only on a short interval (`(0, 1)` for 1.1.3.4:880's exact form) can pass, while accepted
points bunched in one part of the interval, the rest skipped, cannot. -/
def spreadOk (good defined : List Float) : Bool :=
  let span (xs : List Float) : Float := xs.foldl max (-1e300) - xs.foldl min 1e300
  !good.isEmpty && 2 * span good ≥ span defined

/-- **The sample points of a display with sums**, classified: `(accepted, failed, skipped)`. At a point where the
integrand is finite (and not huge) and every piece is defined, the derivative of the display (the explicit part's
central difference plus the sums', each extrapolated by Richardson) is taken at two step sizes, `1e-6·(1 + |x|)` and
`1e-4·(1 + |x|)`. If the two disagree by more than `1e-5·(1 + |f|)`, the point is ill-conditioned in doubles (an
argument `U(α)` nearly `0` there, §29.17's 1.73 for 1.1.2.3:244) and is skipped; otherwise it is accepted when the real
part is the integrand and the imaginary part `0` (to the same tolerance), and failed when not. `none` when the display
is not a sum display (`sumsOf`). -/
def classify (disp : String) (integrand : Src) (v : String) (pts : List Float := SelfCheck.candidates) :
    Option (List Float × List Float × List Float) :=
  match sumsOf disp with
  | none => none
  | some (expl, ss) => Id.run do
    let deriv (x h : Float) : Option C := do
      let cd (h : Float) : Option Float := match expl with
        | none => some 0
        | some F => do pure (((← DispCheck.evalSrc v F (x + h)) - (← DispCheck.evalSrc v F (x - h))) / (2 * h))
      let e := (4 * (← cd (h / 2)) - (← cd h)) / 3
      let a ← sumsDeriv v ss x (h / 2)
      let b ← sumsDeriv v ss x h
      pure ⟨e + (4 * a.re - b.re) / 3, (4 * a.im - b.im) / 3⟩
    let mut good : List Float := []
    let mut bad : List Float := []
    let mut skip : List Float := []
    for x in pts do
      match DispCheck.evalSrc v integrand x, deriv x (1e-6 * (1 + Float.abs x)), deriv x (1e-4 * (1 + Float.abs x)) with
      | some f, some d1, some d2 =>
        let tol := 1e-5 * (1 + Float.abs f)
        if Float.abs f < 1e4 then
          if Float.abs (d1.re - d2.re) ≤ tol && Float.abs (d1.im - d2.im) ≤ tol then
            if Float.abs (d1.re - f) > tol || Float.abs d1.im > tol then bad := x :: bad else good := x :: good
          else skip := x :: skip
      | _, _, _ => pure ()
    return some (good.reverse, bad.reverse, skip.reverse)

/-- **The check of a display with sums** (`classify`): no point failed, at least `minGood` points accepted, and the
accepted points spread over the defined ones (`spreadOk`). -/
def check (disp : String) (integrand : Src) (v : String) (pts : List Float := SelfCheck.candidates) : Bool :=
  match classify disp integrand v pts with
  | none => false
  | some (good, bad, skip) =>
    bad.isEmpty && good.length ≥ minGood && spreadOk good (good ++ bad ++ skip)

/-! ## On a typed curve: the check along each real branch -/

/-- **The sample points of a display with sums on a typed curve** (`r where F = 0`, in `x` and `y`), classified as
`classify` does: `(accepted, failed, skipped)`, each by its `x`. The points are `C7aPrint.branchPoints` (the real
roots `y₀` of `F(t, ·)`, Sturm-isolated, away from branch points); `y` is followed along each branch to `t ± h/2` and
`t ± h` by Newton's method (`C7aPrint.newton`), and the derivative of the display along the branch (the explicit
part's central difference plus `Σ_α C(α)·(U(t + h, y₊) − U(t − h, y₋))/(2h·U(t, y₀))`, each extrapolated) is taken at
the two step sizes `1e-6·(1 + |t|)` and `1e-4·(1 + |t|)`. Ill-conditioned points are skipped, the rest accepted or
failed against the integrand `r(t, y₀)`, as in `classify`. `none` when the display is not a sum display. -/
def classifyXY (disp : String) (integrand : Src) (fib : ℚ → Poly ℚ) (fibF : Float → List Float) :
    Option (List Float × List Float × List Float) :=
  match sumsOf disp with
  | none => none
  | some (expl, ss) => Id.run do
    let mut good : List Float := []
    let mut bad : List Float := []
    let mut skip : List Float := []
    for (x, y₀) in C7aPrint.branchPoints fib do
      -- the branch at `x + k` (`k` small), and the display's two pieces' differences along it
      let yAt (k : Float) : Option Float := C7aPrint.newton (fibF (x + k)) y₀ 1e-2
      let deriv (h : Float) : Option C := do
        let cd (h : Float) : Option C := do
          let yp ← yAt h
          let ym ← yAt (-h)
          let e ← match expl with
            | none => some 0
            | some F => do pure (((← C7aPrint.evalXY F (x + h) yp) - (← C7aPrint.evalXY F (x - h) ym)) / (2 * h))
          let mut tot : C := ⟨e, 0⟩
          for s in ss do
            let rs := roots ((List.range (s.P.natDegree + 1)).map fun k =>
              let q := s.P.coeff k; Float.ofInt q.num / Float.ofNat q.den)
            for α in rs do
              let u0 ← evalC "x" α s.U x (some y₀)
              let up ← evalC "x" α s.U (x + h) (some yp)
              let um ← evalC "x" α s.U (x - h) (some ym)
              if u0.abs < 1e-12 then none
              tot := tot + pqAt s.Cf α * C.div (C.div (up - um) (C.ofF (2 * h))) u0
          pure tot
        let a ← cd (h / 2)
        let b ← cd h
        pure ⟨(4 * a.re - b.re) / 3, (4 * a.im - b.im) / 3⟩
      match C7aPrint.evalXY integrand x y₀, deriv (1e-6 * (1 + Float.abs x)), deriv (1e-4 * (1 + Float.abs x)) with
      | some f, some d1, some d2 =>
        let tol := 1e-5 * (1 + Float.abs f)
        if Float.abs f < 1e4 then
          if Float.abs (d1.re - d2.re) ≤ tol && Float.abs (d1.im - d2.im) ≤ tol then
            if Float.abs (d1.re - f) > tol || Float.abs d1.im > tol then bad := x :: bad else good := x :: good
          else skip := x :: skip
      | _, _, _ => pure ()
    return some (good.reverse, bad.reverse, skip.reverse)

/-- **The check of a display with sums on a typed curve** (`classifyXY`): no point failed, at least `minGood` points
accepted, spread over the defined ones in `x` (`spreadOk`). -/
def checkXY (disp : String) (integrand : Src) (fib : ℚ → Poly ℚ) (fibF : Float → List Float) : Bool :=
  match classifyXY disp integrand fib fibF with
  | none => false
  | some (good, bad, skip) =>
    bad.isEmpty && good.length ≥ minGood && spreadOk good (good ++ bad ++ skip)

/-! ## Printing a block as a sum -/

/-- `z` while printing (`exp(7907)`, replaced by `α` in the text). -/
def zTok : Expr := .exp (.rat 7907)
def zTokText : String := "exp(7907)"

/-- `c mod μ` (`μ` monic). -/
def modMu (μ c : Poly ℚ) : (Poly ℚ) := Id.run do
  let d := μ.natDegree
  let mut cs : Array ℚ := ((List.range (c.natDegree + 1)).map c.coeff).toArray
  let mut k := cs.size
  while k > d do
    k := k - 1
    let top := cs[k]!
    for i in [0:d] do
      cs := cs.set! (k - d + i) (cs[k - d + i]! - top * μ.coeff i)
    cs := cs.set! k 0
  return ((List.range (min cs.size d)).map fun i => CompPoly.CPolynomial.C cs[i]! * CompPoly.CPolynomial.X ^ i).sum

/-- A polynomial in `z` as an expression in `zTok`. -/
def pqZ (c : Poly ℚ) : Expr :=
  sumE ((List.range (c.natDegree + 1)).filterMap fun k =>
    let q := c.coeff k
    if q = 0 then none else
    let m : Expr := if k = 0 then .rat 1 else if k = 1 then zTok else .zpow zTok k
    some (decide (q < 0), if k = 0 then .rat |q| else if |q| = 1 then m else .mul (.rat |q|) m))

/-- `coef·mono`, with the sign of a one-term coefficient taken out. -/
def coefMono (c : Poly ℚ) (mono : Option Expr) : Option (Bool × Expr) :=
  let terms := (List.range (c.natDegree + 1)).filter fun k => c.coeff k ≠ 0
  if terms.isEmpty then none else
  match terms with
  | [k] =>
    let q := c.coeff k
    let one : (Poly ℚ) := CompPoly.CPolynomial.C |q| * CompPoly.CPolynomial.X ^ k
    let ce := pqZ one
    some (decide (q < 0), match mono with
      | none => ce
      | some m => if ce = .rat 1 then m else .mul ce m)
  | _ => some (false, match mono with | none => pqZ c | some m => .mul (pqZ c) m)

/-- `xʲ·yⁱ` (`none` for `1`). -/
def monoXY (j i : ℕ) (yE : Expr) : Option Expr :=
  let xs : Option Expr := if j = 0 then none else some (if j = 1 then .x else .zpow .x j)
  let ys : Option Expr := if i = 0 then none else some (if i = 1 then yE else .zpow yE i)
  match xs, ys with
  | none, none => none
  | some a, none => some a
  | none, some b => some b
  | some a, some b => some (.mul a b)

/-- An `AElt` with its coefficients reduced modulo `μ`, as an expression in `x`, `y` (`yE`) and `zTok`. -/
def aeltZ (μ : (Poly ℚ)) (num : List (List (Poly ℚ))) (den : List (Poly ℚ)) (yE : Expr) : Expr :=
  let row (r : List (Poly ℚ)) (i : ℕ) : List (Bool × Expr) :=
    r.zipIdx.filterMap fun (c, j) => coefMono (modMu μ c) (monoXY j i yE)
  let N := sumE (num.zipIdx.flatMap fun (r, i) => row r i)
  let D := sumE (row den 0)
  if D = .rat 1 then N else .mul N (.inv D)

/-- **One block's sum**, as text: `(display, exact)`, both `Σ_{P = 0} (C)*log(U)`. -/
def sumText (μ c : Poly ℚ) (num : List (List (Poly ℚ))) (den : List (Poly ℚ)) (yE : Expr) (v : String) : String × String :=
  let P := polyText ratCoef "α" (intPoly μ) v
  let cE := pqZ (modMu μ c)
  let uE := aeltZ μ num den yE
  let sub (t : String) : String := t.replace zTokText "α"
  let mk (cT uT : String) : String := "Σ_{" ++ P ++ " = 0} (" ++ sub cT ++ ")*log(" ++ sub uT ++ ")"
  (mk (printFamiliar cE v) (printFamiliar uE v), mk (pr (fun _ => false) cE 0 false v) (pr (fun _ => false) uE 0 false v))

end Risch.Tool.C7aRootSum
