import Tool.Prod.Hyp
import Risch.Hyp.LogCert

/-!
# ADR 0070 U6 (§14.7, approved §14.9): the `hypB` producer (ADR 0013's log certificates), ported to Lean

An **untrusted** producer for `rischHypB` on `y² = P`: an `integralLog` certificate
`B = w′ + w·P′/(2P) + Σ c·logOdd(a + b·y)`, or a log term and stage 2a's inconsistency vector on the remainder
(`notElementaryLog`). Every offer goes through the signed-off checks inside the route (`checkCurve`, `checkSrcH`,
`checkLog`, or `checkRem`), exactly as the Python producer's (`scripts/hyp_log_producer.py`, whose method this
follows):
- **the Pell path** (residues only at infinity, `deg P` even, `lc(P)` a square): a unit `a + b·y` from the polynomial
  continued fraction of `√P` (at most 300 steps), `c` from the residues at infinity, `w` by stage 2a's producer;
- **the general path:** Hermite reduction to simple finite poles, their residues (rational, else no offer), one
  `u = a + b·y` with the divisor `m·E` by linear algebra (`findU`), `c = ±1/(m·M)`, and the remainder by stage 2a's
  producer.

What replaces SymPy (§14.7): `series`/`nsimplify` of `√P` at infinity by the library's exact `sqrtSeries`
(`(1 + e)^(1/2)` over `ℚ`, with `√lc(P)` rational); `nullspace`/`solve` by `linSolve`/`nullVec`; `invert` modulo a
polynomial by the library's Bézout coefficients.
-/

namespace Risch.Tool.Prod

open Risch Risch.Hyp Risch.Route Risch.G0 CompPoly CPolynomial

/-- A nonzero vector of the null space of `A` (`n` columns), or `none` (only `0`). -/
def nullVec (A : Array (Array ℚ)) (n : ℕ) : Option (Array ℚ) := Id.run do
  let m := A.size
  let mut M : Array (Array ℚ) := A.map fun row => (List.range n).toArray.map fun k => row.getD k 0
  let mut pivRow := 0
  let mut pivots : Array (ℕ × ℕ) := #[]
  for col in [0:n] do
    if pivRow < m then
      match (List.range (m - pivRow)).find? (fun k => (M[pivRow + k]!)[col]! != 0) with
      | none => pure ()
      | some k =>
        let i := pivRow + k
        let ri := M[i]!
        M := M.set! i M[pivRow]!
        let pv := ri[col]!
        let rowp := ri.map (· / pv)
        M := M.set! pivRow rowp
        for j in [0:m] do
          if j != pivRow then
            let f := (M[j]!)[col]!
            if f != 0 then
              let rj := M[j]!
              M := M.set! j ((List.range n).toArray.map fun k => rj[k]! - f * rowp[k]!)
        pivots := pivots.push (pivRow, col)
        pivRow := pivRow + 1
  let pivCols := pivots.map (·.2)
  match (List.range n).find? (fun c => !pivCols.contains c) with
  | none => return none
  | some f =>
    let mut v := Array.replicate n (0 : ℚ)
    v := v.set! f 1
    for (i, c) in pivots do
      v := v.set! c (-(M[i]!)[f]!)
    return some v

/-- `p⁻¹ mod q` (`p`, `q` coprime). -/
def invMod (p q : Poly ℚ) : Poly ℚ := pmod (Risch.Poly.bezout (pmod p q) q).1 q

/-- `v` with `v² ≡ P (mod qᵉ)`, `v ≡ v₀ (mod q)` (Hensel lifting, as the Python producer's `sqrt_mod`). -/
def sqrtMod (P q v0 : Poly ℚ) (e : ℕ) : Poly ℚ := Id.run do
  let mut v := v0
  let mut md := q
  for _ in [0:e - 1] do
    md := md * q
    v := pmod (v - (v * v - P) * invMod (C 2 * v) md) md
  return v

/-- The coefficients `σ_k` (`k < n`) of `√(uᵈ·P(1/u))` at `u = 0` (`√P = x^(d/2)·Σ σ_k x^(−k)`), exactly, when
`lc(P)` is a rational square: `√lc·(1 + e)^(1/2)` with the library's `sqrtSeries`. -/
def sqrtInf (P : Lvl 0) (n : ℕ) : Option (List ℚ) := do
  let d := pdeg P
  let lc := pcoeff P d
  let r ← ratSqrt? lc
  let e : ℕ → ℚ := fun k => if k ≤ d then pcoeff P (d - k) / lc else 0
  pure ((sqrtSeries e n).map (r * ·))

/-- The polynomial part of `√P` (`deg P` even, `lc` a square). -/
def sqrtPolyPart (P : Lvl 0) : Option (Poly ℚ) := do
  let d := pdeg P
  let σ ← sqrtInf P (d / 2 + 1)
  pure ((List.range (d / 2 + 1)).foldl (fun acc k => acc + C (σ.getD k 0) * X ^ (d / 2 - k)) 0)

/-- **The Pell path's unit** (as the Python producer's `pell`): `a² − P·b² = const` from the continued fraction of
`√P` over `ℚ((1/x))`, at most `steps` steps.

**Mazur's cap** (known debt 2026-12-19-chebyshev-pell; the lead, 2026-12-19): for a quartic `P` (this path needs `lc(P)` a square, so the two
places at infinity are rational and `∞₊ − ∞₋` is a ℚ-rational divisor class on the elliptic curve), a unit
`a + b·y` has divisor `N·(∞₊ − ∞₋)` with `deg a = N`, the class's order, and Mazur's theorem bounds the order of a
rational torsion point by 12. So the search stops, with no offer, once the convergent's degree passes `cap` (12).
Without it a non-torsion class (Chebyshev's radicand with one constant changed) runs all 300 steps with coefficients
growing about fivefold in cost per 10 steps, past any time limit, and a fallback route (ADR 0065 C7a) would never be
reached. The producer is untrusted: a missed unit costs an answer, never soundness. `Test/Adr70PellCap.lean` checks
units of degree 7, 9, 10 and 12 are still found, and that a cap of 11 would miss the degree-12 one. -/
def pell (P : Lvl 0) (steps : ℕ := 300) (cap : ℕ := 12) : Option (Poly ℚ × Poly ℚ) := do
  let fl ← sqrtPolyPart P
  let Pp := numP P
  let quartic := Pp.natDegree == 4
  let mut r : Poly ℚ := 0
  let mut s : Poly ℚ := 1
  let mut p0 : Poly ℚ := 1
  let mut p1 := fl
  let mut q0 : Poly ℚ := 0
  let mut q1 : Poly ℚ := 1
  let mut a := fl
  for _ in [0:steps] do
    r := a * s - r
    s := (Pp - r * r) / s
    if s = 0 then failure
    if s.natDegree = 0 then return (p1, q1)
    a := (r + fl) / s
    let np := a * p1 + p0
    if quartic && np.natDegree > cap then failure
    p0 := p1
    p1 := np
    let nq := a * q1 + q0
    q0 := q1
    q1 := nq
  none

/-- `logOdd` of `a + b·y`. -/
def gOf (P : Lvl 0) (a b : Lvl 0) : Lvl 0 := logOdd P ⟨1, a, b⟩

/-- The remainder after `cand·g`, through stage 2a's producer: `(h, c_r, lin)`, or `none` (not residue-free). -/
def stage2aOn (P B : Lvl 0) (src : XYExpr) (A : Lvl 0) : Option (Lvl 0 × Lvl 0 × LinWit) := do
  let h ← hermiteH (B * P) P
  let inp : HypInput := ⟨P, src, A, B⟩
  let cr := crOf inp ⟨0, 0, h, .sol 0⟩
  if !isPoly cr then none
  if pdeg P % 2 == 0 && resInfQ P cr != 0 then none
  let lin ← linWit P cr
  pure (h, cr, lin)

/-- An answer: `w` and the log terms, and, for `notElementaryLog`, the remainder's `(h, λ)`. -/
structure LogAns where
  w : Lvl 0
  logs : List LogTerm
  rem : Option (Lvl 0 × List ℚ) := none

/-- From one candidate term `cand·logOdd(a + b·y)`: the remainder by stage 2a; an identity (`integralLog`) or an
inconsistency vector (`notElementaryLog`). -/
def tryTerm (inp : HypInput) (cand : ℚ) (a b : Lvl 0) : Option LogAns := do
  let P := inp.P
  let g := gOf P a b
  let Bres := inp.B - (cand : Lvl 0) * g
  let (h, _, lin) ← stage2aOn P Bres inp.src inp.A
  match lin with
  | .sol wb =>
    let w := h + wb
    let c : HypLogCert := ⟨0, 0, w, [⟨cand, a, b⟩]⟩
    if checkLog inp c then some ⟨w, [⟨cand, a, b⟩], none⟩ else none
  | .incons lam => some ⟨0, [⟨cand, a, b⟩], some (h, lam)⟩

/-- **The Pell path** (as the Python producer's `certify_pell`). -/
def certifyPell (inp : HypInput) : Option LogAns := do
  let P := inp.P
  let (a, b) ← pell P
  let aL := ofP a
  let bL := ofP b
  let g := gOf P aL bL
  let rinf (X : Lvl 0) : Option ℚ := do
    let h ← hermiteH (X * P) P
    let cr := crOf ⟨P, inp.src, 0, X⟩ ⟨0, 0, h, .sol 0⟩
    if !isPoly cr then none
    pure (resInfQ P cr)
  let rB ← rinf inp.B
  let rg ← rinf g
  if rg = 0 then none
  tryTerm inp (rB / rg) aL bL

/-- `u = a + b·y` with `a + b·v_q ≡ 0 (mod q^(m·k))` for each `(q, v, k)` and `K` zeros at one place at infinity (as the
Python producer's `find_u`). -/
def findU (P : Lvl 0) (comps : List (Poly ℚ × Poly ℚ × ℕ)) (K m extra : ℕ) : Option (Lvl 0 × Lvl 0) := do
  let d := pdeg P
  let Dm := (comps.map fun (q, _, k) => q.natDegree * m * k).sum
  let (A, Bd) : ℕ × ℤ ←
    if d % 2 == 0 then
      if (Dm + K) % 2 == 1 then none
      let A := (Dm + K) / 2 + extra
      some (A, (A : ℤ) - (d / 2 : ℕ))
    else
      if K != 0 then none
      some (Dm / 2 + extra, Int.fdiv ((Dm : ℤ) - d) 2 + extra)
  if Bd < 0 then none
  let nb := Bd.toNat + 1
  let n := A + 1 + nb
  let Pp := numP P
  -- the congruences, one row per coefficient of the remainder modulo q^(m·k)
  let mut rows : Array (Array ℚ) := #[]
  for (q, v, k) in comps do
    let md := q ^ (m * k)
    let vv := sqrtMod Pp q v (m * k)
    let colA := (List.range (A + 1)).map fun i => pmod (X ^ i) md
    let colB := (List.range nb).map fun j => pmod (X ^ j * vv) md
    let cols := colA ++ colB
    for i in [0:md.natDegree] do
      rows := rows.push (cols.toArray.map fun c => c.coeff i)
  if d % 2 == 0 && K != 0 then
    let σ ← sqrtInf P (max (A + 2) (K + 1))
    -- a − b·√P: the coefficients of x^j, j = A, …, A − K + 1, vanish
    -- `j = A − t` may be negative (the conditions on `x⁻¹, x⁻², …`): an integer
    for t in [0:K] do
      let j : ℤ := (A : ℤ) - t
      let row := (List.range n).toArray.map fun idx =>
        if idx ≤ A then (if (idx : ℤ) == j then 1 else 0)
        else
          let i := idx - A - 1
          -- b_i·x^i·x^(d/2)·σ_k·x^(−k) at x^j: k = i + d/2 − j
          let k : ℤ := (i : ℤ) + (d / 2 : ℕ) - j
          if k ≥ 0 then -(σ.getD k.toNat 0) else 0
      rows := rows.push row
  if rows.isEmpty then none
  let v ← nullVec rows n
  let a : Lvl 0 := ((List.range (A + 1)).map fun i => ((v[i]! : ℚ) : Lvl 0) * xpow i).sum
  let b : Lvl 0 := ((List.range nb).map fun j => ((v[A + 1 + j]! : ℚ) : Lvl 0) * xpow j).sum
  if a = 0 && b = 0 then none
  pure (a, b)

/-- Hermite reduction to simple poles (as the Python producer's `hermite_simple`): `h` and the squarefree part `D`
coprime to `P`. -/
def hermiteSimple (c P : Lvl 0) : Option (Lvl 0 × Poly ℚ) := do
  let num := numP c
  let den := denP c
  let fs := Risch.AlgC.factorQ den
  let E : Poly ℚ := fs.foldl (fun acc (q, k) => acc * q ^ (if pmod (numP P) q = 0 then k else k - 1)) 1
  let D : Poly ℚ := fs.foldl (fun acc (q, _) => if pmod (numP P) q = 0 then acc else acc * q) 1
  if E.natDegree = 0 then return (0, D)
  let degN := num.natDegree + den.natDegree + pdeg P + 2
  let EL := ofP E
  let DL := ofP D
  let gs : List (Lvl 0) := (List.range (degN + 1)).map fun i => Lop P (xpow i / EL) / 2 * DL
  let cD := c * DL
  let L : Poly ℚ := (denP cD :: gs.map denP).foldl (fun acc q => acc * q / gcdMonic acc q) 1
  let LL := ofP L
  let rows := L.natDegree
  let rem (g : Lvl 0) : Lvl 0 := ofP (pmod (numP (g * LL)) L)
  let rc := coeffs (rem cD) rows
  let cols := gs.map fun g => coeffs (rem g) rows
  let Am : Array (Array ℚ) := (List.range rows).toArray.map fun i => cols.toArray.map fun col => col[i]!
  match linSolve Am rc (degN + 1) with
  | .inl v => pure (((List.range (degN + 1)).map fun i => ((v[i]! : ℚ) : Lvl 0) * xpow i).sum / EL, D)
  | .inr _ => none

/-- **The general path** (as the Python producer's `certify_general`). -/
def certifyGeneral (inp : HypInput) : Option LogAns := do
  let P := inp.P
  let Pp := numP P
  let d := pdeg P
  let c := inp.B * P
  let (h, _) ← hermiteSimple c P
  let cr := c - Lop P h / 2
  let G := numP cr
  let Dn := denP cr
  -- the residues at the places over the roots of each factor q of Dn: ρ with ρ² = s²/P mod q, s = G/Dn′ mod q
  let comps ← (Risch.AlgC.factorQ Dn).filterMap (fun (q, _) => if q.natDegree = 0 then none else some q) |>.mapM
    fun q => do
      let s := pmod (G * invMod (derivative Dn) q) q
      let r2 := pmod (s * s * invMod Pp q) q
      if r2.natDegree ≠ 0 then none
      let ρ ← ratSqrt? (r2.coeff 0)
      if ρ = 0 then none
      pure (q, pmod (s * C (1 / ρ)) q, ρ)
  let rinfVal : ℚ ← if d % 2 == 0 then do
      let polyPart := G / Dn
      let rinf := resInfQ P (ofP polyPart)
      if rinf = 0 then pure 0 else
      let sl ← ratSqrt? (pcoeff P d)
      pure (rinf / sl)
    else pure 0
  let rhos := comps.map (fun (_, _, r) => |r|) ++ (if rinfVal ≠ 0 then [|rinfVal|] else [])
  if rhos.isEmpty then none
  let Mden : ℕ := rhos.foldl (fun acc r => Nat.lcm acc r.den) 1
  let tries : List (ℕ × Int × ℕ) :=
    (List.range 12).flatMap fun m0 => [1, -1].flatMap fun sgn => (List.range 3).map fun ex => (m0 + 1, sgn, ex)
  tries.firstM fun (m, sgn, extra) => do
    let compsK := comps.map fun (q, v0, r) => (q, (if r > 0 then v0 else -v0), (|r| * Mden).num.natAbs)
    let K := if rinfVal ≠ 0 then (|rinfVal| * Mden).num.natAbs * m else 0
    let (a, b) ← findU P compsK K m extra
    let b := if sgn < 0 then -b else b
    let cc : ℚ := 1 / ((m * Mden : ℕ) : ℚ)
    (tryTerm inp cc a b).orElse fun _ => tryTerm inp (-cc) a b

/-- **The `hypB` producer** (`Producers2.hypB`): the stored part, stage 2a's certificate for the remainder (for
`notElementaryLog`), and the log certificate. -/
def hypB (p : XYProblem) : Option (HypStored × Option HypCert × HypLogCert) := do
  if p.kind != .g0 || p.n != 2 then none
  let P := p.a
  if !isPoly P || pdeg P < 3 then none
  let u ← toH P p.src.f
  let (s, t) := Risch.Poly.bezout (numP P) (derivative (numP P))
  let inp : HypInput := ⟨P, p.src.f, u.a, u.b⟩
  if !checkCurve inp ⟨ofP s, ofP t, 0, .sol 0⟩ then none
  let ans ← (if pdeg P % 2 == 0 then certifyPell inp else none).orElse fun _ => certifyGeneral inp
  let cl : HypLogCert := ⟨ofP s, ofP t, ans.w, ans.logs⟩
  let ca : Option HypCert := ans.rem.map fun (h, lam) => ⟨ofP s, ofP t, h, .incons lam⟩
  pure (⟨u.a, u.b⟩, ca, cl)

end Risch.Tool.Prod
