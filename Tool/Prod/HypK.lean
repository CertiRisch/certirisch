import Tool.Prod.HypB
import Tool.Prod.G0K
import Risch.HypK.LogCert

/-!
# ADR 0070 U6 (§14.7, approved §14.9): the `hypK` producer (ADR 0015's log certificates over `ℚ(√d)`), ported

An **untrusted** producer for `rischHypK` on `y² = P`: `B = w′ + w·P′/(2P) + Σ c·logOddK(a + b·y)` with `c ∈ K =
ℚ(√d)` and `w, a, b ∈ K(x)`. Every offer goes through the signed-off checks inside the route (`checkCurve`,
`checkSrcH`, `checkLogK`), as the Python producer's (`scripts/hyp_k_producer.py`, whose method this follows): the
residues of the odd part (Hermite reduction over `ℚ`), their field `ℚ(√d)`, each residue `ρ = r₀ + r₁√d` split into a
divisor fixed by conjugation (`r₀`) and one negated by it (`r₁`), for each a `u = a + b·y` over `K` with `div u = m·E`
by linear algebra over `K` (checked by its norm and its order at infinity), `c = ±1/(m·M)` and `±√d/(m·M)`, the rational
remainder by stage 2a's producer, and the identity checked exactly.

What replaces SymPy (§14.7): linear algebra over `K` by the row reduction here, generic over a field (`QF d`); the
series of `√P` at infinity by the library's `sqrtSeries`; `radsimp`/`nsimplify` by `QF d`'s own arithmetic.
**Not ported:** factoring over `K`. The places are taken over `ℚ`'s factors of the denominator: a factor whose residue
`s²/P mod q` is not a constant (its places' residues differ, so it would need splitting over `K`) gets no offer.
-/

namespace Risch.Tool.Prod

open Risch Risch.Hyp Risch.HypK Risch.G0K Risch.Route Risch.G0 CompPoly CPolynomial

section Generic
variable {F : Type} [Field F] [DecidableEq F]

/-- A basis of the null space of `A` (`n` columns): one vector per free column. -/
def nullBasisF (A : Array (Array F)) (n : ℕ) : List (Array F) := Id.run do
  have : Inhabited F := ⟨0⟩
  let m := A.size
  let mut M : Array (Array F) := A.map fun row => (List.range n).toArray.map fun k => row.getD k 0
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
  return ((List.range n).filter (fun c => !pivCols.contains c)).map fun f => Id.run do
    let mut v := Array.replicate n (0 : F)
    v := v.set! f 1
    for (i, c) in pivots do
      v := v.set! c (-(M[i]!)[f]!)
    return v

def pmodF (p q : Poly F) : Poly F := p - (p / q) * q
def invModF (p q : Poly F) : Poly F := pmodF (Risch.Poly.bezout (pmodF p q) q).1 q

def sqrtModF (P q v0 : Poly F) (e : ℕ) : Poly F := Id.run do
  let mut v := v0
  let mut md := q
  for _ in [0:e - 1] do
    md := md * q
    v := pmodF (v - (v * v - P) * invModF (C 2 * v) md) md
  return v

end Generic

section K
variable {d : ℚ} [Fact (¬ IsSquare d)]

/-- `ℚ[x] → K[x]`. -/
def toK (p : Poly ℚ) : Poly (QF d) :=
  ((List.range (p.natDegree + 1)).map fun i => C (qf (p.coeff i) 0 : QF d) * X ^ i).sum

/-- `√q` in `ℚ(√d)`, if it is there. -/
def sqrtK? (q : ℚ) : Option (QF d) :=
  match ratSqrt? q with
  | some r => some (qf r 0)
  | none => (ratSqrt? (q / d)).map fun k => qf 0 k

/-- `√P`'s coefficients at one place over infinity, over `K` (`√lc(P)` in `K`). -/
def sqrtInfK (P : Lvl 0) (n : ℕ) : Option (List (QF d)) := do
  let dP := pdeg P
  let lc := pcoeff P dP
  let r ← sqrtK? (d := d) lc
  let e : ℕ → ℚ := fun k => if k ≤ dP then pcoeff P (dP - k) / lc else 0
  pure ((sqrtSeries e n).map fun s => r * qf s 0)

/-- The most rows `findUK` sets up (an untrusted producer's give-up bound, C7a step 1): the 45 `hypK` corpus answers
use at most 52. -/
def findUKMaxRows : ℕ := 56

/-- `u = a + b·y` over `K` with `a + b·v_q ≡ 0 (mod q^(m·k))` and `m·Kinf` zeros at one place over infinity
(orientation `infSign`): every null-space basis vector with `b ≠ 0`, and their sum (as the Python producer's
`find_u_K`). -/
def findUK (P : Lvl 0) (comps : List (Poly (QF d) × Poly (QF d) × ℕ)) (Kinf m extra : ℕ) (infSign : Int) :
    List (Poly (QF d) × Poly (QF d)) := Id.run do
  let dP := pdeg P
  let Dm := (comps.map fun (q, _, k) => q.natDegree * m * k).sum
  let Kz := Kinf * m
  -- the give-up bound (C7a step 1; known debt 2026-12-19-hypk-row-bound): the system has `Dm + Kz` rows; over the
  -- 45 entries of `corpus/route2_hypK_results.json` the answers use at most 52, and a residue such as `1201/4939200`
  -- asks for `2402·m` rows, which never finish
  if Dm + Kz > findUKMaxRows then return []
  let some (A, Bd) := (if dP % 2 == 0 then
      if (Dm + Kz) % 2 == 1 then none else
      let A := (Dm + Kz) / 2 + extra
      some (A, (A : ℤ) - (dP / 2 : ℕ))
    else if Kz != 0 then none else some (Dm / 2 + extra, Int.fdiv ((Dm : ℤ) - dP) 2 + extra)) | return []
  if Bd < 0 then return []
  let nb := Bd.toNat + 1
  let n := A + 1 + nb
  let Pp := toK (numP P)
  let mut rows : Array (Array (QF d)) := #[]
  for (q, v, k) in comps do
    let md := q ^ (m * k)
    let vv := sqrtModF Pp q v (m * k)
    let cols := (List.range (A + 1)).map (fun i => pmodF (X ^ i) md) ++
      (List.range nb).map (fun j => pmodF (X ^ j * vv) md)
    for i in [0:md.natDegree] do
      rows := rows.push (cols.toArray.map fun c => c.coeff i)
  if Kz != 0 then
    let some σ := sqrtInfK (d := d) P (max (A + 2) (Kz + 1)) | return []
    -- `j = A − t` may be negative (the conditions on `x⁻¹, x⁻², …`): an integer
    for t in [0:Kz] do
      let j : ℤ := (A : ℤ) - t
      rows := rows.push ((List.range n).toArray.map fun idx =>
        if idx ≤ A then (if (idx : ℤ) == j then 1 else 0)
        else
          let i := idx - A - 1
          let k : ℤ := (i : ℤ) + (dP / 2 : ℕ) - j
          if k ≥ 0 then -((infSign : QF d) * σ.getD k.toNat 0) else 0)
  let vecs : List (Array (QF d)) :=
    if rows.isEmpty then [(List.range n).toArray.map fun i => if i == 0 then 1 else 0]
    else
      let b := nullBasisF rows n
      if b.length > 1 then b ++ [(List.range n).toArray.map fun i => (b.map (·[i]!)).sum] else b
  return vecs.filterMap fun v =>
    let a : Poly (QF d) := ((List.range (A + 1)).map fun i => C v[i]! * X ^ i).sum
    let b : Poly (QF d) := ((List.range nb).map fun j => C v[A + 1 + j]! * X ^ j).sum
    if b = 0 then none else some (a, b)

/-- `div u = m·E` exactly (as the Python producer's `_component_u`): the first `(m, M, a, b)` with the norm
`a² − b²·P` a constant times `Π q^(m·k)` and the order `m·Kinf` at infinity; normalized by a leading coefficient. -/
def componentU (P : Lvl 0) (places : List (Poly (QF d) × Poly (QF d))) (coefs : List ℚ) (rinf : ℚ) (infSign : Int) :
    Option (ℕ × ℕ × Poly (QF d) × Poly (QF d)) := do
  let nz := (places.zip coefs).filter (fun (_, r) => r ≠ 0)
  let rs := nz.map (fun (_, r) => |r|) ++ (if rinf ≠ 0 then [|rinf|] else [])
  if rs.isEmpty then none
  let M : ℕ := rs.foldl (fun acc r => Nat.lcm acc r.den) 1
  let Pp := toK (d := d) (numP P)
  let dP := pdeg P
  (List.range 12).firstM fun m0 => do
    let m := m0 + 1
    let comps := nz.map fun ((q, v0), r) => (q, (if r > 0 then v0 else -v0), (|r| * M).num.natAbs)
    let Kinf := if rinf ≠ 0 then (|rinf| * M).num.natAbs else 0
    -- the give-up bound before `target` (a power of degree `Σ deg q·m·k`): as `findUK`'s (known debt
    -- 2026-12-19-hypk-row-bound)
    if (comps.map fun (q, _, k) => q.natDegree * m * k).sum + Kinf * m > findUKMaxRows then none
    let target : Poly (QF d) := comps.foldl (fun acc (q, _, k) => acc * q ^ (m * k)) 1
    (List.range 3).firstM fun extra =>
      (findUK P comps Kinf m extra infSign).firstM fun (a, b) => do
        let N := a * a - b * b * Pp
        if N = 0 || N.natDegree ≠ target.natDegree || pmodF N target ≠ 0 then none
        if dP % 2 == 0 then
          let top : ℤ := max (if a = 0 then -1 else (a.natDegree : ℤ)) ((b.natDegree : ℤ) + (dP / 2 : ℕ))
          if 2 * top - N.natDegree ≠ ((m * Kinf : ℕ) : ℤ) then none
        let lc := if a = 0 then b.leadingCoeff else a.leadingCoeff
        pure (m, M, a * C lc⁻¹, b * C lc⁻¹)

/-- An element of `K(x)` that lies in `ℚ(x)`. -/
def ratOfK? (g : LvlK (QF d) 0) : Option (Lvl 0) := do
  let f := (show Frac (QF d) from g).1
  let back (p : Poly (QF d)) : Option (Poly ℚ) := do
    let cs := (List.range (p.natDegree + 1)).map p.coeff
    if cs.any (fun c => c.im ≠ 0) then none
    pure ((cs.zipIdx.map fun (c, i) => C c.re * X ^ i).sum)
  pure (ofP (← back f.num) / ofP (← back f.den))

/-- **The certificate over `ℚ(√d)`** (as the Python producer's `certify_K`, `integral` only, as the route uses). -/
def certifyK (inp : HypInput) (s t : Lvl 0) : Option (HypLogCertK (QF d)) := do
  let P := inp.P
  let Pp := numP P
  let dP := pdeg P
  let c := inp.B * P
  let (h, _) ← hermiteSimple c P
  let cr := c - Lop P h / 2
  let G := numP cr
  let Dn := denP cr
  -- the places over ℚ's factors of Dn whose residue s²/P mod q is a constant κ, ρ = √κ in K
  let pl ← (Risch.AlgC.factorQ Dn).filterMap (fun (q, _) => if q.natDegree = 0 then none else some q) |>.mapM
    fun q => do
      let sq := pmod (G * invMod (derivative Dn) q) q
      let r2 := pmod (sq * sq * invMod Pp q) q
      if r2.natDegree ≠ 0 then none
      let κ := r2.coeff 0
      let ρ ← sqrtK? (d := d) κ
      if ρ = 0 then none
      pure ((toK q, toK sq * C ρ⁻¹ |> fun v => pmodF v (toK q)), ρ)
  let rinf : QF d ← if dP % 2 == 0 then do
      let rq := resInfQ P (ofP (G / Dn))
      if rq = 0 then pure 0 else
      let sl ← sqrtK? (d := d) (pcoeff P dP)
      pure (qf rq 0 / sl)
    else pure 0
  let places := pl.map (·.1)
  let r0s := pl.map fun (_, ρ) => ρ.re
  let r1s := pl.map fun (_, ρ) => ρ.im
  let units : List (List ℚ × ℚ × QF d) := [(r0s, rinf.re, qf 1 0), (r1s, rinf.im, qf 0 1)]
  let terms : List (List (QF d × LvlK (QF d) 0 × LvlK (QF d) 0)) := units.filterMap fun (coefs, ci, unit) =>
    if coefs.all (· == 0) && ci == 0 then none else
    let cus := ((if ci ≠ 0 then [1, -1] else [1]) : List Int).filterMap fun sg => componentU P places coefs ci sg
    some (cus.map fun (m, M, a, b) => (unit / (((m * M : ℕ) : ℚ) : QF d), Frac.ofP a, Frac.ofP b))
  if terms.isEmpty || terms.any (·.isEmpty) then none
  -- every choice of one candidate per component, with signs
  let choices : List (List (QF d × LvlK (QF d) 0 × LvlK (QF d) 0)) :=
    terms.foldr (fun opts acc => opts.flatMap fun o => acc.map (o :: ·)) [[]]
  let signed : List (List (QF d × LvlK (QF d) 0 × LvlK (QF d) 0)) := choices.flatMap fun ch =>
    (ch.foldr (fun _ acc => acc.flatMap fun ss => [1 :: ss, -1 :: ss]) [([] : List ℚ)]).map fun sg =>
      (ch.zip sg).map fun ((c, a, b), s) => (qf s 0 * c, a, b)
  let PK : LvlK (QF d) 0 := ofQ P
  signed.firstM fun logs => do
    let logpart : LvlK (QF d) 0 :=
      (logs.map fun (c, a, b) => LvlK.const c * logOddK PK ⟨1, a, b⟩).sum
    let Bres ← ratOfK? (ofQ inp.B - logpart)
    let (hh, _, lin) ← stage2aOn P Bres inp.src inp.A
    match lin with
    | .sol wb =>
      let cert : HypLogCertK (QF d) := ⟨s, t, ofQ (hh + wb), logs.map fun (c, a, b) => ⟨c, a, b⟩⟩
      if checkLogK inp cert then some cert else none
    | .incons _ => none

end K

/-- The field of the residues (as the Python producer's `classify`): the one `d` (squarefree, not `1`), or `none`. -/
def residueField (P B : Lvl 0) : Option ℤ := do
  let (h, _) ← hermiteSimple (B * P) P
  let cr := B * P - Lop P h / 2
  let G := numP cr
  let Dn := denP cr
  let Pp := numP P
  let ds ← (Risch.AlgC.factorQ Dn).filterMap (fun (q, _) => if q.natDegree = 0 then none else some q) |>.mapM
    fun q => do
      let sq := pmod (G * invMod (derivative Dn) q) q
      let r2 := pmod (sq * sq * invMod Pp q) q
      if r2.natDegree ≠ 0 then none
      pure (sqfreeQ (r2.coeff 0))
  let dP := pdeg P
  let dinf : List ℤ :=
    if dP % 2 == 0 && resInfQ P (ofP (G / Dn)) != 0 && (ratSqrt? (pcoeff P dP)).isNone then [sqfreeQ (pcoeff P dP)]
    else []
  match ((ds ++ dinf).filter (· != 1)).eraseDups with
  | [d] => some d
  | _ => none

/-- **The `hypK` producer** (`Producers2.hypK`). -/
def hypK (p : XYProblem) : Option (HypStored × HypKOffer) := do
  if p.kind != .g0 || p.n != 2 then none
  let P := p.a
  if !isPoly P || pdeg P < 3 then none
  let u ← toH P p.src.f
  let (s, t) := Risch.Poly.bezout (numP P) (derivative (numP P))
  let inp : HypInput := ⟨P, p.src.f, u.a, u.b⟩
  if !checkCurve inp ⟨ofP s, ofP t, 0, .sol 0⟩ then none
  let dZ ← residueField P u.b
  let d : ℚ := dZ
  if h : IsSquare d then none else
  have _ : Fact (¬ IsSquare d) := ⟨h⟩
  let c ← certifyK (d := d) inp (ofP s) (ofP t)
  pure (⟨u.a, u.b⟩, ⟨d, c⟩)

end Risch.Tool.Prod
