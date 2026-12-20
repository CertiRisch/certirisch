import Risch.Route.Run
import Risch.G0.Sub.Defs
import Risch.Fac.Defs

/-!
# ADR 0070 U6 (§14.5–14.6, the middle way): the `g0` producer, ported to Lean

An **untrusted** producer (ADR 0070 §2): for the problem `toXY` computed from the input (`yⁿ = a`, `a ∈ ℚ(x)`), a
parametrization `x = X(t)`, `y = Y(t)` with its coordinate `t = Σ cᵢ(x)·yⁱ`, and the stored tower and integrand in `t`.
**Every offer goes through the signed-off checks** (`checkParam`, `checkSrc`, ADR 0009) inside the route, exactly as
the Python producer's (`scripts/g0q_frontend.py`, whose method this follows): a wrong offer is rejected and the answer
is the run's report. Nothing here is trusted, and the producer can only fail to give an offer.

- `n = 2`: `a = p/q`, `p·q = c·s²·r` with `r` squarefree (factored over `ℚ`, `Risch.AlgC.factorQ`); `z² = r`,
  `y = s·z/q`. A linear `r`: `x = (t² − β)/α`, `z = t`. A quadratic `r` with a square leading coefficient `s₀²`:
  `t = z − s₀x`. Otherwise a rational point `(x₀, z₀)` of the conic, by a small search by height, and the lines through
  it.
- `n ≥ 3`: at most two linear branch factors, with exponents adding to a multiple of `n` (genus 0); `u = L₁` or
  `L₁/L₂`, inverted as a Möbius map.
- The stored part: each source expression written in `t` by the library's own `Risch.G0.toT`, each log step's `u ≠ 0`
  decided at run time (an offer whose step is `0` is not made).
-/

namespace Risch.Tool.Prod

open Risch Risch.G0 Risch.Route

/-- The variable (`x` in the radicand and the coordinate, `t` in the parametrization: one generator). -/
def T0 : Lvl 0 := Lvl.x 0

def ofP (p : Poly ℚ) : Lvl 0 := (Frac.ofP p : Frac ℚ)
def numP (a : Lvl 0) : Poly ℚ := (show Frac ℚ from a).1.num
def denP (a : Lvl 0) : Poly ℚ := (show Frac ℚ from a).1.den

/-- `N = k²·N₀` with `N₀` squarefree (trial division; `N ≥ 1`). -/
def sqfInt (N : ℕ) : ℕ × ℕ := Id.run do
  let mut k := 1
  let mut N0 := 1
  let mut r := N
  let mut p := 2
  while p * p ≤ r do
    let mut e := 0
    while r % p == 0 do
      r := r / p
      e := e + 1
    k := k * p ^ (e / 2)
    N0 := N0 * p ^ (e % 2)
    p := p + 1
  return (k, N0 * r)

/-- The nonnegative rational square root of `q`, if it is one. -/
def ratSqrt? (q : ℚ) : Option ℚ :=
  if q < 0 then none else
  let n := q.num.natAbs
  let d := q.den
  let sn := Nat.sqrt n
  let sd := Nat.sqrt d
  if sn * sn == n && sd * sd == d then some ((sn : ℚ) / sd) else none

/-- A rational `x₀` with `r(x₀)` a rational square `z₀²`, by a search over small heights (as the Python producer's
`_conic_point`, bound 12). -/
def conicPoint? (r : Poly ℚ) (bound : ℕ := 12) : Option (ℚ × ℚ) := Id.run do
  -- candidates a/b, ordered by |a| + b
  let mut cands : Array (ℕ × ℚ) := #[]
  for b in [1:bound + 1] do
    for i in [0:2 * bound * b + 1] do
      let a : ℤ := (i : ℤ) - (bound * b : ℕ)
      if Nat.gcd a.natAbs b == 1 then cands := cands.push (a.natAbs + b, (a : ℚ) / b)
  let sorted := cands.qsort (fun u v => u.1 < v.1 || (u.1 == v.1 && u.2 < v.2))
  for (_, x0) in sorted do
    if let some z0 := ratSqrt? (r.eval x0) then return some (x0, z0)
  return none

/-- `a = p/q`, `p·q = c·s₀²·r₀` (factored over `ℚ`): `(s, q, r)` with `y = s·z/q`, `z² = r`, `r` squarefree with a
squarefree integer content (`none` for `a = 0`). Shared by `g0` (`param2`) and `g0k`. -/
def split2 (a : Lvl 0) : Option (Lvl 0 × Lvl 0 × Poly ℚ) := do
  let p := numP a
  let q := denP a
  let P := p * q
  if P = 0 then none
  let c := P.leadingCoeff
  let fs := Risch.AlgC.factorQ P
  let s0 : Lvl 0 := fs.foldl (fun acc (f, e) => acc * ofP f ^ (e / 2)) 1
  let r0 : Poly ℚ := fs.foldl (fun acc (f, e) => acc * f ^ (e % 2)) 1
  -- the constant: c = sign·N/D, and N·D = k²·N₀
  let sign : ℚ := if c > 0 then 1 else -1
  let (k, N0) := sqfInt (c.num.natAbs * c.den)
  let s : Lvl 0 := s0 * ((k : ℚ) / (c.den : ℚ) : ℚ)
  let r : Poly ℚ := r0 * CompPoly.CPolynomial.C (sign * N0)
  pure (s, ofP q, r)

/-- **The parametrization, `n = 2`.** `(coord, X, Y)`, or `none`. -/
def param2 (a : Lvl 0) : Option (List (Lvl 0) × Lvl 0 × Lvl 0) := do
  let (s, qL, r) ← split2 a
  let t := T0
  let cst (v : ℚ) : Lvl 0 := (v : Lvl 0)
  match r.natDegree with
  | 1 =>
    let α := r.coeff 1
    let β := r.coeff 0
    let X := (t ^ 2 - cst β) / cst α
    let Y := subst X (s / qL) * t
    pure ([0, qL / s], X, Y)
  | 2 =>
    let α := r.coeff 2
    let β := r.coeff 1
    let γ := r.coeff 0
    match ratSqrt? α with
    | some s₀ =>
      let X := (cst γ - t ^ 2) / (cst (2 * s₀) * t - cst β)
      let Z := t + cst s₀ * X
      pure ([-(cst s₀) * t, qL / s], X, subst X (s / qL) * Z)
    | none =>
      let (x0, z0) ← conicPoint? r
      let dr := (2 * α * x0 + β)
      let u := (cst dr - cst (2 * z0) * t) / (t ^ 2 - cst α)
      let X := cst x0 + u
      let Z := cst z0 + t * u
      pure ([-(cst z0) / (t - cst x0), qL / (s * (t - cst x0))], X, subst X (s / qL) * Z)
  | _ => none

/-- **The parametrization, `n ≥ 3`** (two linear branch points at most). `(coord, X, Y)`, or `none`. -/
def paramN (n : ℕ) (a : Lvl 0) : Option (List (Lvl 0) × Lvl 0 × Lvl 0) := do
  let p := numP a
  let q := denP a
  if p = 0 then none
  let c : ℚ := p.leadingCoeff / q.leadingCoeff
  let exps : List (Poly ℚ × ℤ) :=
    (Risch.AlgC.factorQ p).map (fun (f, e) => (f, (e : ℤ))) ++ (Risch.AlgC.factorQ q).map (fun (f, e) => (f, -(e : ℤ)))
  let nZ : ℤ := n
  let s0 : Lvl 0 := exps.foldl (fun acc (f, e) => acc * ofP f ^ (e / nZ)) 1
  let res := exps.filterMap fun (f, e) => if e % nZ == 0 then none else some (f, (e % nZ).toNat)
  if res.any (fun (f, _) => f.natDegree != 1) then none
  let lin (f : Poly ℚ) : ℚ × ℚ := (f.coeff 1, f.coeff 0)
  let t := T0
  let cst (v : ℚ) : Lvl 0 := (v : Lvl 0)
  -- u, its inverse map, the exponent r and the extra factor of s
  let (uL, invU, r, s) ← match res with
    | [(L1, r1)] =>
      let (a1, a0) := lin L1
      some (ofP L1, fun (U : Lvl 0) => (U - cst a0) / cst a1, r1, s0)
    | [(L1, r1), (L2, r2)] =>
      if (r1 + r2) % n != 0 then none else
      let (a1, a0) := lin L1
      let (b1, b0) := lin L2
      some (ofP L1 / ofP L2, fun (U : Lvl 0) => (cst a0 - U * cst b0) / (U * cst b1 - cst a1), r1,
        s0 * ofP L2 ^ ((r1 + r2) / n))
    | _ => none
  if Nat.gcd r n != 1 then none
  -- e = r⁻¹ mod n, m = (e·r − 1)/n; y = s·y₀, y₀ⁿ = c·uʳ; w = y₀ᵉ/uᵐ, wⁿ = cᵉ·u; y₀ = wʳ/cᵐ
  let e := ((List.range n).find? fun e => (e * r) % n == 1).getD 0
  if e == 0 then none
  let m := (e * r - 1) / n
  let U := t ^ n / cst (c ^ e)
  let X := invU U
  let Y := subst X s * t ^ r / cst (c ^ m)
  let coord : List (Lvl 0) := (List.range (e + 1)).map fun i =>
    if i == e then 1 / (s ^ e * uL ^ m) else 0
  pure (coord, X, Y)

/-- **The parametrization, `n = 1`** (the `expPair` route, `y = a`): the trivial one, `t = y`, `X = Y = t` when `a = x`
(ADR 0014's path test for R-exp-1183), else `t = x`, `X = t`, `Y = a(t)` (as the Python glue's `parametrize`). -/
def param1 (a : Lvl 0) : List (Lvl 0) × Lvl 0 × Lvl 0 :=
  if a = T0 then ([0, 1], T0, T0) else ([T0], T0, a)

/-- The parametrization for any index. -/
def paramAny (n : ℕ) (a : Lvl 0) : Option (List (Lvl 0) × Lvl 0 × Lvl 0) :=
  if n == 1 then some (param1 a) else if n == 2 then param2 a else if n ≥ 3 then paramN n a else none

/-- **The stored part**: the source's steps and integrand written in `t` (`toT`), the tower built step by step with
each log argument's `u ≠ 0` decided. -/
def store (c : ParamCert) (src : Source) : Option G0Stored := do
  let rec go : (m : ℕ) → Tower m → List SrcStep → Option (Σ m, Tower m)
    | m, T, [] => some ⟨m, T⟩
    | m, T, st :: rest => do
      let u ← toT c m st.arg
      match st.kind with
      | .exp => go (m + 1) (T.snoc (.exp u)) rest
      | .log => if h : u = 0 then none else go (m + 1) (T.snoc (.log u h)) rest
  let ⟨m, T⟩ ← go 0 .base src.steps
  let f ← toT c m src.f
  pure ⟨[], m, T, f⟩

/-- **The `g0` producer** (`Producers.g0`). -/
def g0 (p : XYProblem) : Option (G0Stored × ParamCert) := do
  if p.kind != .g0 then none
  let (coord, X, Y) ← paramAny p.n p.a
  let c : ParamCert := ⟨X, Y⟩
  let s ← store c p.src
  let s := { s with coord := coord }
  -- the producer's own check (the route checks again, `checkParam`/`checkSrc`); an offer that fails is not made
  if !checkParam (p.toG0 s) c then none
  pure (s, c)

/-! ## The `sub` producer (ADR 0010: through `θ₀ = exp(q·x)` or `log x`) -/

/-- **The stored part for `sub`**: step 0 inverts the substitution (`log X(t)` for `exp(q·x)`, `exp X(t)` for `log x`),
steps `1…` and the integrand are the source's written in `t` by the library's `Risch.G0.Sub.toTS`. -/
def storeSub (k : Risch.G0.Sub.SubKind) (c : ParamCert) (src : Source) : Option G0Stored := do
  let first ← src.steps.head?
  let _ := first
  let T1 : Σ m, Tower m ← match k with
    | .exp _ => if h : c.X = 0 then none else some ⟨1, Tower.base.snoc (.log c.X h)⟩
    | .log => some ⟨1, Tower.base.snoc (.exp c.X)⟩
  let rec go : (m : ℕ) → Tower m → List SrcStep → Option (Σ m, Tower m)
    | m, T, [] => some ⟨m, T⟩
    | m, T, st :: rest => do
      let u ← Risch.G0.Sub.toTS k c m st.arg
      match st.kind with
      | .exp => go (m + 1) (T.snoc (.exp u)) rest
      | .log => if h : u = 0 then none else go (m + 1) (T.snoc (.log u h)) rest
  let ⟨m, T⟩ ← go T1.1 T1.2 src.steps.tail
  let f ← Risch.G0.Sub.toTS k c m src.f
  pure ⟨[], m, T, f⟩

/-- **The `sub` producer** (`Producers.sub`). -/
def sub (p : XYProblem) : Option (G0Stored × ParamCert) := do
  let k ← match p.kind with
    | .sub k => some k
    | .g0 => none
  let (coord, X, Y) ← paramAny p.n p.a
  let c : ParamCert := ⟨X, Y⟩
  let s ← storeSub k c p.src
  let s := { s with coord := coord }
  -- the producer's own checks (the route checks again)
  let inp := p.toSub k s
  if !(Risch.G0.Sub.checkParamS inp c && Risch.G0.Sub.checkSrcS inp c) then none
  pure (s, c)

end Risch.Tool.Prod
