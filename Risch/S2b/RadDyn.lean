import Risch.S2b.Rad
import Risch.S2b.RadFree
import Risch.Const.CheckSpanK
import Risch.FF.Canon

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

/-! ## W (ADR 0064 §16.7): the split over the free tower

Every witness is computed in polynomials over the free tower `LvlK K' n` (`K' = subD m D`, `D` the
dependent symbols' variables), in the variables `D ++ T` (fresh `T_g`, one per generator). The
reduction steps have closed forms: a dependent `σ_j ↦ φ_j = Π T^{cs_j}·w′_j` with cofactor
`(σ_j^a − φ_j^a)/(σ_j − φ_j) = Σ σ_j^{a−1−l}·φ_j^l`, and `T_g^{qn+r} ↦ w_g^q·T_g^r` with cofactor
`T_g^r·Σ_{l<q} T_g^{n(q−1−l)}·w_g^l`. `T_g ↦ θ_g` is a change of exponent vectors. -/

section W

variable {m : ℕ} {D : List ℕ}

/-- Polynomials over the free tower, sparse (exponent vectors of one length). -/
abbrev WP (m : ℕ) (D : List ℕ) (n : ℕ) := List (List ℕ × LvlK ↥(subD m D) n)

namespace WP
variable {n : ℕ}
def norm (p : WP m D n) : WP m D n :=
  (p.foldl (fun (acc : WP m D n) t =>
    match acc.find? (·.1 = t.1) with
    | some _ => acc.map fun u => if u.1 = t.1 then (u.1, u.2 + t.2) else u
    | none => acc ++ [t]) []).filter (·.2 ≠ 0)
def cst (V : ℕ) (a : LvlK ↥(subD m D) n) : WP m D n := [(List.replicate V 0, a)]
def add (p q : WP m D n) : WP m D n := norm (p ++ q)
def neg (p : WP m D n) : WP m D n := p.map fun t => (t.1, -t.2)
def mul (p q : WP m D n) : WP m D n :=
  norm (p.flatMap fun s => q.map fun t => (List.zipWith (· + ·) s.1 t.1, s.2 * t.2))
def pow (V : ℕ) (p : WP m D n) : ℕ → WP m D n
  | 0 => cst V 1
  | e + 1 => mul (pow V p e) p
/-- The monomial `X^e`. -/
def mono (e : List ℕ) : WP m D n := [(e, 1)]
def unit (V i a : ℕ) : List ℕ := (List.replicate V 0).set i a
/-- `p` with variable `i` replaced by `φ`, and the cofactor `(p − p[i := φ]) / (X_i − φ)`. -/
def subst (V i : ℕ) (φ : WP m D n) (p : WP m D n) : WP m D n × WP m D n :=
  p.foldl (fun (acc : WP m D n × WP m D n) t =>
    let a := t.1.getD i 0
    let rest : WP m D n := [(t.1.set i 0, t.2)]
    let cof := ((List.range a).map fun l =>
      mul (mono (unit V i (a - 1 - l))) (pow V φ l)).foldl add []
    (add acc.1 (mul rest (pow V φ a)), add acc.2 (mul rest cof))) ([], [])
/-- `p` reduced modulo `X_i^{nn} − w` in variable `i`, and the cofactor. -/
def reduce (V i nn : ℕ) (w : LvlK ↥(subD m D) n) (p : WP m D n) : WP m D n × WP m D n :=
  p.foldl (fun (acc : WP m D n × WP m D n) t =>
    let a := t.1.getD i 0
    let q := a / nn
    let r := a % nn
    let rest : WP m D n := [(t.1.set i r, t.2)]
    let cof := ((List.range q).map fun l =>
      mul (mono (unit V i (nn * (q - 1 - l)))) (cst V (w ^ l))).foldl add []
    (add acc.1 (mul rest (cst V (w ^ q))), add acc.2 (mul rest cof))) ([], [])
/-- The coefficient of `X^e` (`e` on the last variables, zeros before). -/
def coeffAt (p : WP m D n) (e : List ℕ) : LvlK ↥(subD m D) n :=
  ((p.filter fun t => t.1 = e).map (·.2)).sum
end WP

/-- A constant of `FQ m`, in the free tower when it is free of `D` (checked). -/
def toKF (rep : FQRep) (D : List ℕ) (y : FQ m) : Option ↥(subD m D) :=
  if h : ∀ v ∈ D, freeOfVar rep v y = true then some ⟨y, freeOfVar_memOtherD rep D h⟩ else none

/-- An `SP` evaluated in `FQ m` (variable `v ↦ fvar v`, `0` past the last). -/
def spToFQ : SP → FQ m
  | .c z => (z : FQ m)
  | .p w ts => spToFQT w ts
where spToFQT (w : ℕ) : List (ℕ × SP) → FQ m
  | [] => 0
  | (e, a) :: ts => (if h : w < m + 1 then FQ.fvar m ⟨w, h⟩ else 0) ^ e * spToFQ a + spToFQT w ts

/-- An `SP` written as a polynomial in the variables `D` with `SP` coefficients. -/
def splitSP (D : List ℕ) : SP → List (List ℕ × SP)
  | .c z => [(D.map fun _ => 0, .c z)]
  | .p w ts => splitT w ts
where splitT (w : ℕ) : List (ℕ × SP) → List (List ℕ × SP)
  | [] => []
  | (e, a) :: ts =>
    (match D.idxOf? w with
      | some i => (splitSP D a).map fun t => (t.1.modify i (· + e), t.2)
      | none => (splitSP D a).map fun t => (t.1, SP.p w [(e, t.2)])) ++ splitT w ts

/-- A constant of `FQ m` as a fraction of polynomials in `D` over the free tower (level `n`), the
exponent vectors padded by `G` zeros. -/
def constWP (rep : FQRep) (G n : ℕ) (y : FQ m) : Option (WP m D n × WP m D n) := do
  let r ← FQOps.rep? rep y
  let f := fun (s : SP) => ((splitSP D s).mapM fun t =>
    (toKF rep D (spToFQ (m := m) t.2)).map fun c => (t.1 ++ List.replicate G 0, LvlK.cst n c))
  let a ← f r.n.val
  let b ← f r.d.val
  pure (WP.norm a, WP.norm b)

/-- Fractions of `WP`. -/
def fadd {n : ℕ} (a b : WP m D n × WP m D n) : WP m D n × WP m D n :=
  (WP.add (WP.mul a.1 b.2) (WP.mul b.1 a.2), WP.mul a.2 b.2)

/-- **`top` as a fraction `A/B` over the free tower** (untrusted): its representation read level by
level, each coefficient split over `D`. -/
def toPair (rep : FQRep) (G : ℕ) : (n : ℕ) → LvlK (FQ m) n → Option (WP m D n × WP m D n)
  | 0, v => do
    let V := D.length + G
    let x : WP m D 0 := WP.cst V (LvlK.x 0)
    let side := fun (p : CompPoly.CPolynomial (FQ m)) => do
      let cs ← (List.range (p.natDegree + 1)).mapM fun i => constWP rep G 0 (p.coeff i)
      pure ((cs.zipIdx.map fun ci => (WP.mul ci.1.1 (WP.pow V x ci.2), ci.1.2)).foldl fadd
        ([], WP.cst V 1))
    let a ← side v.1.num
    let b ← side v.1.den
    pure (WP.mul a.1 b.2, WP.mul a.2 b.1)
  | n + 1, v => do
    let V := D.length + G
    let t : WP m D (n + 1) := WP.cst V (LvlK.t n)
    let upP := fun (p : WP m D n) => (p.map fun u => (u.1, LvlK.up u.2) : WP m D (n + 1))
    let side := fun (p : CompPoly.CPolynomial (LvlK (FQ m) n)) => do
      let cs ← (List.range (p.natDegree + 1)).mapM fun i => toPair rep G n (p.coeff i)
      pure ((cs.zipIdx.map fun ci => (WP.mul (upP ci.1.1) (WP.pow V t ci.2), upP ci.1.2)).foldl fadd
        ([], WP.cst V 1))
    let a ← side v.1.num
    let b ← side v.1.den
    pure (WP.mul a.1 b.2, WP.mul a.2 b.1)

/-- Gaussian elimination on augmented rows `[a_0, …, a_{c−1}, b]` (`none` if singular). -/
def gaussSolve {F : Type} [Field F] [DecidableEq F] : ℕ → List (List F) → Option (List F)
  | 0, _ => some []
  | c + 1, rows => do
    let i ← rows.findIdx? (fun r => r.headD 0 ≠ 0)
    let pr := rows.getD i []
    let pr' := pr.map (· / pr.headD 0)
    let rest := (rows.eraseIdx i).map fun r => (r.zip pr').map fun ab => ab.1 - r.headD 0 * ab.2
    let sub ← gaussSolve c (rest.map List.tail)
    let tl := pr'.tail
    pure ((tl.getLastD 0 - (tl.dropLast.zip sub).foldl (fun acc ax => acc + ax.1 * ax.2) 0) :: sub)

/-- **The reduction (untrusted; W).** For `P` over `D ++ T`: the box coefficients `f_e` and the
cofactors `h_g` (over `D ++ T`) and `k_j`, with
`P = Σ_e T^e·f_e + Σ_g (T_g^{n_g} − w_g)·h_g + Σ_j (σ_j − φ_j)·k_j` as polynomials. -/
def reduceW {n : ℕ} (rep : FQRep) (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) (rc : RadCert)
    (P : WP m D n) :
    Option (List (LvlK ↥(subD m D) n) × List (WP m D n) × List (WP m D n)) := do
  let G := rc.gens.length
  let V := D.length + G
  let Tv := fun (g : ℕ) => D.length + g
  -- the dependent symbols, in `D`'s order
  let (Q, ks) ← rc.ders.zipIdx.foldlM (fun (acc : WP m D n × List (WP m D n)) di => do
    let w' ← toKF rep D (freeMono σ Lg di.1.ms)
    let eφ := List.replicate D.length 0 ++ (List.range G).map fun g => di.1.cs.getD g 0
    let φ : WP m D n := [(eφ, LvlK.cst n w')]
    let (R, k) := WP.subst V di.2 φ acc.1
    pure (R, acc.2 ++ [k])) (P, [])
  let (S, hs) ← rc.gens.zipIdx.foldlM (fun (acc : WP m D n × List (WP m D n)) gi => do
    let w ← toKF rep D (freeMono σ Lg gi.1.ns)
    let (R, h) := WP.reduce V (Tv gi.2) gi.1.n (LvlK.cst n w) acc.1
    pure (R, acc.2 ++ [h])) (Q, [])
  let box := boxIdx (rc.gens.map (·.n))
  if S.all (fun t => (t.1.take D.length).all (· = 0)) then
    pure (box.map fun e => WP.coeffAt S (List.replicate D.length 0 ++ e), hs, ks)
  else none

/-- `T_g ↦ θ_g`: the generators' monomials as exponent vectors over `D`. -/
def thetaExp (Lg : List (LedgerE (FQ m))) (rc : RadCert) (D : List ℕ) (dep : List ℕ) (g : RadGen) :
    List ℕ :=
  (Lg.zip g.us).foldl (fun e eu => if eu.2 = 0 then e else
    match dep.idxOf? eu.1.idx with
    | some i => e.modify i (· + eu.2)
    | none => e) (List.replicate D.length 0)

/-- A `WP` over `D ++ T` mapped to `RDE` over `D` (`T_g ↦ θ_g`). -/
def backW {n : ℕ} (Lg : List (LedgerE (FQ m))) (rc : RadCert) (dep : List ℕ) (p : WP m D n) :
    RDE m D n :=
  WP.norm (p.map fun t =>
    let eD := t.1.take D.length
    let eT := t.1.drop D.length
    ((rc.gens.zip eT).foldl (fun e ge =>
      List.zipWith (· + ·) e ((thetaExp Lg rc D dep ge.1).map (· * ge.2))) eD, t.2))

/-- **`reduceTop` (untrusted; ported to the free tower, W, ADR 0064 §16.7).** `top = A/B` over the
free tower (`toPair`). `B` is inverted in the box algebra `K'(T)/(T_g^{n_g} − w_g)` from the reduced
columns of `T^e·B` (Gaussian elimination), giving `Z`. The multiplier is `d = B·Z(θ)` with `N₀` its
box coefficient at `0`, and the parts come from reducing `Z·A`. -/
def reduceTop {m n : ℕ} (k : ℕ) (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) (rc : RadCert)
    (top : LvlK (FQ m) n) : Option (SplitCertR m n) := do
  let rep : FQRep := fun x => Risch.FF.repCanon x
  let D := rc.dep.map (symVar k)
  let G := rc.gens.length
  let V := D.length + G
  let (A, B) ← toPair (D := D) rep G n top
  let box := boxIdx (rc.gens.map (·.n))
  let Tm := fun (e : List ℕ) => (WP.mono (List.replicate D.length 0 ++ e) : WP m D n)
  let cols ← box.mapM fun e => do
    let (c, _, _) ← reduceW rep σ Lg rc (WP.mul (Tm e) B)
    pure c
  let one := box.map fun e => if e.all (· == 0) then (1 : LvlK ↥(subD m D) n) else 0
  let rows := (List.range box.length).map fun i => cols.map (·.getD i 0) ++ [one.getD i 0]
  let z ← gaussSolve box.length rows
  let ZT : WP m D n := WP.norm ((box.zip z).map fun ez => (List.replicate D.length 0 ++ ez.1, ez.2))
  let ZD : WP m D n := (backW Lg rc rc.dep ZT).map fun t => (t.1 ++ List.replicate G 0, t.2)
  let d := WP.mul B ZD
  let (fd, hs', ks') ← reduceW rep σ Lg rc d
  let n0 := fd.headD 0
  if fd.tail.any (· ≠ 0) || n0 = 0 then none else
  let (fs, hs, ks) ← reduceW rep σ Lg rc (WP.mul ZD A)
  let bk := fun (p : WP m D n) => backW Lg rc rc.dep p
  let dD : RDE m D n := d.map fun t => (t.1.take D.length, t.2)
  pure ⟨D, fs, hs.map bk, ks.map bk, dD, n0, hs'.map bk, ks'.map bk⟩

end W

/-- **C-D13's body (signed off, §9, with §10's `gensOf`; the split ported to the free tower, W). The
radical proposer**: one candidate. -/
def radDyn : RelProp := fun {m n} σ Lg top =>
  let k := m - σ.length
  let (free, deps) := splitLedger σ Lg
  if deps = [] then [] else
  match gensOf Lg free deps with
  | none => []
  | some (gens, ders) =>
    let rc : RadCert := ⟨gens, ders⟩
    match reduceTop k σ Lg rc top with
    | some sc => [(rc, sc)]
    | none => []

end RadDyn

end Risch.S2b
