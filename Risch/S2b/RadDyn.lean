import Risch.S2b.Rad
import Risch.Const.CheckSpanK

/-!
# ADR 0064 N1.2: the radical proposer's steps (C-D13's body; untrusted)

Every candidate the proposer builds is re-checked by the run (N1-D2, N1-D3 and `radRoute`'s other
checks), so nothing here is trusted (rule 9c).

- `splitLedger` (signed off 2026-12-12, §9): the ledger in order; log entries free; an exp entry
  dependent when `spanQS` writes its exponent as a rational combination of the free entries'
  exponents, with those coordinates; otherwise free.
- `gensOf` (revised, signed off 2026-12-12, §10): the relation lattice `Rel ⊆ ℤ^D` of the dependents'
  classes in `ℚ^B/ℤ^B`, its Smith form `Rel = ⊕ d_t·U_t` (the rows `U_t` of a unimodular `U`), the
  generators `θ_t = Π_j σ_j^{U_{t,j} mod ord(r_j)}` for `d_t ≥ 2`, and each dependent symbol derived
  from them through `W = U⁻¹`.
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I

namespace RadDyn

variable {m : ℕ}

/-- **Step 1 (untrusted; signed off, §9).** The free entries' positions, and each dependent exp
entry's position with its coordinates on the free entries' exponents, in ledger order (log entries
free; an exp entry free unless `spanQS` finds coordinates). -/
def splitLedger (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) :
    List ℕ × List (ℕ × List (ℕ × ℚ)) :=
  Lg.zipIdx.foldl (fun (acc : List ℕ × List (ℕ × List (ℕ × ℚ))) ei =>
    let (free, deps) := acc
    match ei.1 with
    | .logK .. => (free ++ [ei.2], deps)
    | .expK _ a =>
      let fa := free.map fun i => (Lg.getD i (.expK 0 0)).a σ
      match spanQS (k := 0) (fun i : Fin fa.length => LvlK.cst 0 (fa.get i)) (LvlK.cst 0 a) with
      | some r => (free, deps ++ [(ei.2, (List.finRange fa.length).map fun i => (free.getD i.1 0, r i))])
      | none => (free ++ [ei.2], deps)) ([], [])

/-! ## A Smith form over `ℤ`, with the row transform and its inverse -/

/-- An integer matrix, as its rows. -/
abbrev Mat := List (List ℤ)

/-- The entry `(i, j)` (`0` outside). -/
def Mat.at (A : Mat) (i j : ℕ) : ℤ := (A.getD i []).getD j 0

/-- `l` with the entries at `i` and `j` exchanged. -/
def swapL {α : Type} (l : List α) (i j : ℕ) : List α :=
  match l[i]?, l[j]? with
  | some a, some b => (l.set i b).set j a
  | _, _ => l

/-- Rows `i` and `j` exchanged. -/
def swapRows (A : Mat) (i j : ℕ) : Mat := swapL A i j

/-- Columns `i` and `j` exchanged. -/
def swapCols (A : Mat) (i j : ℕ) : Mat := A.map (swapL · i j)

/-- Row `i` minus `q` times row `t`. -/
def rowSub (A : Mat) (i t : ℕ) (q : ℤ) : Mat :=
  A.set i ((List.range (A.getD i []).length).map fun j => A.at i j - q * A.at t j)

/-- Column `j` minus `q` times column `t`. -/
def colSub (A : Mat) (j t : ℕ) (q : ℤ) : Mat :=
  A.map fun r => r.set j (r.getD j 0 - q * r.getD t 0)

/-- The identity of size `D`. -/
def eye (D : ℕ) : Mat := (List.range D).map fun i => (List.range D).map fun j => if i = j then 1 else 0

/-- The position of a nonzero entry of least absolute value in rows `≥ t`, columns `≥ t`. -/
def minEntry (A : Mat) (D B t : ℕ) : Option (ℕ × ℕ) :=
  ((List.range D).flatMap fun i => (List.range B).map fun j => (i, j)).foldl
    (fun best ij =>
      if ij.1 < t || ij.2 < t || A.at ij.1 ij.2 == 0 then best else
      match best with
      | none => some ij
      | some b => if (A.at ij.1 ij.2).natAbs < (A.at b.1 b.2).natAbs then some ij else best) none

/-- One pivot position `t`: the least entry moved to `(t, t)`, column `t` cleared below it by row
operations (applied to `U`, and inversely to `W = U⁻¹`), row `t` cleared to its right by column
operations; repeated while a remainder is left (each round lowers the pivot's absolute value). -/
def pivot (D B t : ℕ) : ℕ → Mat × Mat × Mat → Mat × Mat × Mat
  | 0, s => s
  | fuel + 1, (A, U, W) =>
    match minEntry A D B t with
    | none => (A, U, W)
    | some (i, j) =>
      let A := swapCols (swapRows A t i) t j
      let U := swapRows U t i
      let W := swapCols W t i
      let p := A.at t t
      let (A, U, W) := (List.range D).foldl (fun (s : Mat × Mat × Mat) i =>
        if i ≤ t then s else
        let q := s.1.at i t / p
        (rowSub s.1 i t q, rowSub s.2.1 i t q, colSub s.2.2 t i (-q))) (A, U, W)
      let A := (List.range B).foldl (fun A j => if j ≤ t then A else colSub A j t (A.at t j / p)) A
      if (List.range D).all (fun i => i ≤ t || A.at i t == 0) &&
          (List.range B).all (fun j => j ≤ t || A.at t j == 0) then (A, U, W)
      else pivot D B t fuel (A, U, W)

/-- **The Smith form (untrusted).** `(S, U, W)` with `S = U·M·V` diagonal for some unimodular `V`
(not kept), `U` unimodular and `W = U⁻¹`. No divisibility chain is needed. -/
def smith (M : Mat) (D B : ℕ) : Mat × Mat × Mat :=
  let fuel := 2 + (M.map fun r => (r.map Int.natAbs).sum).sum
  (List.range (min D B)).foldl (fun s t => pivot D B t fuel s) (M, eye D, eye D)

/-! ## `gensOf` -/

/-- A dependent's coordinate on the free entry at ledger position `b`. -/
def coord (r : List (ℕ × ℚ)) (b : ℕ) : ℚ := ((r.find? (·.1 == b)).map (·.2)).getD 0

/-- The lcm of the denominators. -/
def denLcm (qs : List ℚ) : ℕ := qs.foldl (fun acc q => Nat.lcm acc q.den) 1

/-- An integer, if the rational is one. -/
def toInt? (q : ℚ) : Option ℤ := if q.den = 1 then some q.num else none

/-- **`gensOf` (revised, the Smith-form step; untrusted, signed off §10).** From `splitLedger`'s
free positions and dependents `(p_j, r_j)`:
- `N` the lcm of all coordinates' denominators, `M` the integer matrix of rows `N·r_j`;
- `Rel = {u | Σ u_j r_j ∈ ℤ^B} = {u | u·M ≡ 0 mod N}`; with `S = U·M·V` diagonal, `u = w·U` lies in
  `Rel` iff `w_t·s_t ≡ 0 mod N`, so `Rel = ⊕ d_t·U_t` with `d_t = N / gcd(N, s_t)` (`d_t = 1` past the
  diagonal);
- one generator per `d_t ≥ 2`: `us_{p_j} = U_{t,j} mod ord(r_j)`, `n = d_t`,
  `ns_b = d_t·Σ_j us_{p_j}·r_{j,b}` (integral);
- one derived symbol per dependent `j` (its entry's index): `cs_t = W_{j,t} mod d_t`,
  `ms_b = r_{j,b} − Σ_t cs_t·q_{t,b}` with `q_t = Σ_j us·r_j` (integral).
`none` if an integrality fails (it does not for a correct Smith form). -/
def gensOf (Lg : List (LedgerE (FQ m))) (free : List ℕ) (deps : List (ℕ × List (ℕ × ℚ))) :
    Option (List RadGen × List RadDer) := do
  let D := deps.length
  let B := free.length
  let N := denLcm (deps.flatMap fun d => d.2.map (·.2))
  let M : Mat := deps.map fun d => free.map fun b => ((N : ℚ) * coord d.2 b).num
  let (S, U, W) := smith M D B
  let ds : List ℕ := (List.range D).map fun t => N / Nat.gcd N (S.at t t).natAbs
  let gts := (List.range D).filter fun t => 2 ≤ ds.getD t 1
  let ords := deps.map fun d => denLcm (d.2.map (·.2))
  -- the generators' monomial exponents, per dependent
  let usOf := fun t => (List.range D).map fun j => (U.at t j % (ords.getD j 1 : ℤ)).toNat
  -- `q_t = Σ_j us_j r_j`, on the free positions
  let qOf := fun t => free.map fun b =>
    ((usOf t).zip deps).foldl (fun acc ud => acc + (ud.1 : ℚ) * coord ud.2.2 b) 0
  let gens ← gts.mapM fun t => do
    let us := (List.range Lg.length).map fun p =>
      match deps.findIdx? (·.1 == p) with
      | some j => (usOf t).getD j 0
      | none => 0
    let nsF ← (qOf t).mapM fun q => toInt? ((ds.getD t 1 : ℚ) * q)
    let ns := (List.range Lg.length).map fun p =>
      match free.findIdx? (· == p) with
      | some b => nsF.getD b 0
      | none => 0
    pure (⟨us, ds.getD t 1, ns⟩ : RadGen)
  let ders ← (List.range D).mapM fun j => do
    let d := deps.getD j (0, [])
    let cs := gts.map fun t => (W.at j t % (ds.getD t 1 : ℤ)).toNat
    let msF ← (List.range B).mapM fun bi =>
      toInt? (coord d.2 (free.getD bi 0) -
        (cs.zip gts).foldl (fun acc ct => acc + (ct.1 : ℚ) * (qOf ct.2).getD bi 0) 0)
    let ms := (List.range Lg.length).map fun p =>
      match free.findIdx? (· == p) with
      | some b => msF.getD b 0
      | none => 0
    pure (⟨(Lg.getD d.1 (.expK 0 0)).idx, cs, ms⟩ : RadDer)
  pure (gens, ders)

end RadDyn

end Risch.S2b
