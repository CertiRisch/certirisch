import Risch.Build.Builder

/-!
# ADR 0030, M1: the model checker (D1–D4) and its untrusted helpers

Moved from the signed-off draft (ADR 0030 v2, Appendix A; signed off 2026-11-14) unchanged, apart
from the split into files:

* **D1** `Val` (the value ring `Lvl n[r]/(rᴺ − g)` in canonical monomial form) and its operations.
* **D2** `MAnn`, `MCert` (the witnesses: ADR 0008's `plain`, `gen`, `rw k`, and `root N k`).
* **D3** the checker: `MSt`, `mvisit`, `mwalk`, `modelCheckE`, `modelCheck`.
* **D4** `Val.ev`, `Agrees`: the meaning of a checked state (the interface between L1 and L2).
* **Untrusted helpers** (their output is checked): `gaussSolve`, `expBasis`, `Val.invCand`,
  `mdecide`, `modelBuild`, `modelReach`; `ofAnn` (ADR 0008's witnesses read as model witnesses).

The statements (L1, L2, S1–S6) land with their proofs (stages M2–M4).
-/

namespace Risch.NonVac

open Risch Risch.Build
open scoped Differential

/-! ## D1: values with roots -/

/-- **D1.** A root symbol's relation `rᴺ = g` (at the current level). -/
structure RootRel (n : ℕ) where
  N : ℕ
  g : Lvl n

/-- **D1.** A value: monomials `(exponents, coefficient)`, one exponent per root symbol. Canonical
form (`Val.norm`'s output): sorted by exponent list (lexicographic), no two equal exponent lists,
no zero coefficient. -/
abbrev Val (n : ℕ) := List (List ℕ × Lvl n)

namespace Val

variable {n : ℕ}

/-- **D1.** Insert a monomial into a canonical value, combining like terms. -/
def ins : Val n → List ℕ × Lvl n → Val n
  | [], t => if t.2 = 0 then [] else [t]
  | s :: rest, t =>
    if t.1 = s.1 then
      (if s.2 + t.2 = 0 then rest else (s.1, s.2 + t.2) :: rest)
    else if t.1 < s.1 then (if t.2 = 0 then s :: rest else t :: s :: rest)
    else s :: ins rest t

/-- **D1.** Canonical form. -/
def norm (v : Val n) : Val n := v.foldl ins []

/-- **D1.** `1`, and a constant, with `m` root symbols. -/
def one (m : ℕ) : Val n := [(List.replicate m 0, 1)]
def const (m : ℕ) (c : Lvl n) : Val n := norm [(List.replicate m 0, c)]

/-- **D1.** Reduce a monomial's exponents with `r_kᴺᵏ = g_k`: `e_k = q·N_k + r` gives `r` and the
factor `g_k^q`. -/
def reduceMono (rels : List (RootRel n)) (e : List ℕ) (c : Lvl n) : List ℕ × Lvl n :=
  let es := (e.zip rels).map fun p => (p.1 % p.2.N, p.1 / p.2.N, p.2.g)
  (es.map (·.1), es.foldl (fun acc q => if q.2.1 = 0 then acc else acc * q.2.2 ^ q.2.1) c)

def add (a b : Val n) : Val n := norm (a ++ b)
def neg (a : Val n) : Val n := a.map fun t => (t.1, -t.2)
def mul (rels : List (RootRel n)) (a b : Val n) : Val n :=
  norm (a.flatMap fun s => b.map fun t => reduceMono rels (List.zipWith (· + ·) s.1 t.1) (s.2 * t.2))
def pow (rels : List (RootRel n)) (m : ℕ) (a : Val n) (k : ℕ) : Val n :=
  (List.range k).foldl (fun acc _ => mul rels acc a) (one m)

/-- **D1.** The value, if it involves no root symbol (an element of `Lvl n`). -/
def pure? : Val n → Option (Lvl n)
  | [] => some 0
  | [(e, c)] => if e.all (· = 0) then some c else none
  | _ => none

end Val

/-! ## Untrusted: an inverse candidate (checked by `mvisit`: `v·w = 1`) -/

/-- Gauss–Jordan elimination on a square system (untrusted). `none` if a pivot is missing. -/
def gaussSolve {F : Type} [Field F] [DecidableEq F] (A : List (List F)) (b : List F) :
    Option (List F) :=
  let d := b.length
  let rows0 : List (List F) := (A.zip b).map fun p => p.1 ++ [p.2]
  let step (rows? : Option (List (List F))) (col : ℕ) : Option (List (List F)) := do
    let rows ← rows?
    let piv ← (List.range d).find? fun i => decide (col ≤ i) && ((rows.getD i []).getD col 0 != 0)
    let rp := rows.getD piv []
    let rc := rows.getD col []
    let rows := (rows.set col rp).set piv rc
    let pr := (rows.getD col []).map (· / rp.getD col 1)
    let rows := rows.set col pr
    pure ((List.range d).map fun i =>
      let r := rows.getD i []
      if i = col then r else
        let f := r.getD col 0
        List.zipWith (fun a q => a - f * q) r pr)
  ((List.range d).foldl step (some rows0)).map fun rows => rows.map fun r => r.getD d 0

/-- All exponent lists `e` with `e_k < N_k` (the module basis). -/
def expBasis {n : ℕ} : List (RootRel n) → List (List ℕ)
  | [] => [[]]
  | r :: rs => (List.range r.N).flatMap fun i => (expBasis rs).map (i :: ·)

/-- **Untrusted.** An inverse candidate for `v` (the solution of `v·w = 1` on the basis). -/
def Val.invCand {n : ℕ} (rels : List (RootRel n)) (m : ℕ) (v : Val n) : Option (Val n) := do
  -- one square root (`r² = g`): the conjugate, `(A + B·r)⁻¹ = (A − B·r)/(A² − B²·g)` (F7: S7's
  -- proof reads this path; still checked by `v·w = 1` in `mvisit`)
  if let [⟨2, g⟩] := rels then
    let A := ((v.find? (·.1 = [0])).map (·.2)).getD 0
    let B := ((v.find? (·.1 = [1])).map (·.2)).getD 0
    let nrm := A ^ 2 - B ^ 2 * g
    if nrm ≠ 0 then
      return Val.norm [([0], A / nrm), ([1], -B / nrm)]
  -- a monomial `c·∏ r_kᵉᵏ`: the candidate `c⁻¹·∏ (r_k^{N_k−e_k} / g_k)` (no elimination)
  if let [(e, c)] := v then
    if c ≠ 0 then
      let es := e.zip rels
      return [(es.map (fun q => (q.2.N - q.1) % q.2.N),
        es.foldl (fun acc q => if q.1 = 0 then acc else acc / q.2.g) c⁻¹)]
  let bs := expBasis rels
  let coord (w : Val n) (b : List ℕ) : Lvl n := ((w.find? (·.1 = b)).map (·.2)).getD 0
  let cols := bs.map fun b => Val.mul rels v [(b, 1)]
  let A := bs.map fun bi => cols.map fun c => coord c bi
  let rhs := bs.map fun bi => coord (Val.one m) bi
  let w ← gaussSolve A rhs
  pure (Val.norm (bs.zip w))

/-! ## D2: witnesses -/

/-- **D2.** The witness at one visited position. ADR 0008's `plain`, `gen`, `rw k` (`N = 1`,
the `rw 1 k` of ADR 0008), and **`root N k`** at an `exp` node: `N ≥ 2`, `N·a = Σ kⱼθⱼ`; the
value is a new root symbol `r` with `rᴺ = ∏ ρⱼ^{kⱼ}` (ADR 0008's `expRoot` report, now a witness).
`k`'s length must be the current level (no trailing entries, rule 9b). -/
inductive MAnn where
  | plain
  | gen
  | rw (k : List ℤ)
  | root (N : ℕ) (k : List ℤ)
  | rootOf (i : ℕ) (m : ℤ) (k : List ℤ)
  deriving DecidableEq, Repr

/-- **D2.** A model certificate: the positions of `e.subterms` in visiting order, each with its
witness. The tower, the root relations and every value are computed by the checker (D3). -/
structure MCert where
  visit : List (ℕ × MAnn)
  deriving Repr

/-! ## D3: the checker -/

/-- **D3.** The state: the tower, the root symbols (relation at the current level; `(N, k)` as
witnessed), and each visited position's value. -/
structure MSt where
  n : ℕ
  T : Tower n
  m : ℕ
  rels : List (RootRel n)
  roots : List (ℕ × List ℤ)
  val : List (ℕ × Val n)

namespace MSt

def init : MSt := ⟨0, .base, 0, [], [], []⟩

def get (s : MSt) (p : ℕ) : Option (Val s.n) := (s.val.find? (·.1 = p)).map (·.2)

def set (s : MSt) (p : ℕ) (v : Val s.n) : MSt := { s with val := s.val ++ [(p, v)] }

def liftVal {n : ℕ} (v : Val n) : Val (n + 1) := v.map fun t => (t.1, Lvl.up t.2)

/-- **D3.** A new tower step; every value and relation moves up; the position's value is the new
generator. -/
def push (s : MSt) (st : Step s.n) (p : ℕ) : MSt :=
  ⟨s.n + 1, s.T.snoc st, s.m, s.rels.map (fun r => ⟨r.N, Lvl.up r.g⟩), s.roots,
    (s.val.map fun pv => (pv.1, liftVal pv.2)) ++ [(p, Val.const s.m (Lvl.t s.n))]⟩

/-- **D3.** A new root symbol `r_m` with `r_mᴺ = g`; every value gets exponent `0` for it; the
position's value is `r_m`. -/
def addRoot (s : MSt) (N : ℕ) (k : List ℤ) (g : Lvl s.n) (p : ℕ) : MSt :=
  ⟨s.n, s.T, s.m + 1, s.rels ++ [⟨N, g⟩], s.roots ++ [(N, k)],
    (s.val.map fun pv => (pv.1, pv.2.map fun t => (t.1 ++ [0], t.2))) ++
      [(p, [(List.replicate s.m 0 ++ [1], 1)])]⟩

end MSt

/-- **D3, one visit.** Check the witness at position `p`; every value is computed from the
children's. `exp`/`log` arguments must be root-free (`pure?`); inverses are a checked candidate
(`v·w = 1` in the value ring). -/
def mvisit (sub : List Expr) (s : MSt) (p : ℕ) (a : MAnn) : Except String MSt := do
  if (s.get p).isSome then throw s!"position {p} visited twice"
  let some node := sub[p]? | throw s!"position {p} out of range"
  let ch (c : Expr) : Except String (Val s.n) :=
    match s.get (posOf sub c) with
    | some v => .ok v
    | none => .error s!"position {p}: a child is not visited"
  let pureCh (c : Expr) : Except String (Lvl s.n) := do
    match (← ch c).pure? with
    | some v => pure v
    | none => throw s!"position {p}: an exp/log argument involves a root"
  let inv (v : Val s.n) : Except String (Val s.n) := do
    match Val.invCand s.rels s.m v with
    | some w =>
      if !(w.all fun t => t.1.length = s.m) then throw s!"position {p}: malformed inverse"
      if Val.mul s.rels v w = Val.one s.m then pure w
      else throw s!"position {p}: no inverse"
    | none => throw s!"position {p}: no inverse"
  match node, a with
  | .x, .plain => pure (s.set p (Val.const s.m (Lvl.x s.n)))
  | .rat q, .plain => pure (s.set p (Val.const s.m (q : Lvl s.n)))
  | .add b c, .plain => do pure (s.set p (Val.add (← ch b) (← ch c)))
  | .mul b c, .plain => do pure (s.set p (Val.mul s.rels (← ch b) (← ch c)))
  | .neg b, .plain => do pure (s.set p (Val.neg (← ch b)))
  | .inv b, .plain => do pure (s.set p (← inv (← ch b)))
  | .zpow b k, .plain => do
      let v ← ch b
      if 0 ≤ k then pure (s.set p (Val.pow s.rels s.m v k.toNat))
      else pure (s.set p (Val.pow s.rels s.m (← inv v) k.natAbs))
  | .exp b, .gen => do
      let v ← pureCh b
      pure (s.push (.exp v) p)
  | .log b, .gen => do
      let v ← pureCh b
      if h : v = 0 then throw s!"position {p}: log 0" else pure (s.push (.log v h) p)
  | .exp b, .rw k => do
      let v ← pureCh b
      if k.length ≠ s.n then throw s!"position {p}: exponent length"
      if v ≠ combZ (vecOf k s.n) s.T.theta then throw s!"position {p}: exp identity fails"
      pure (s.set p (Val.const s.m (radProd (vecOf k s.n) s.T.rad)))
  | .log b, .rw k => do
      let v ← pureCh b
      if k.length ≠ s.n then throw s!"position {p}: exponent length"
      if v ≠ radProd (vecOf k s.n) s.T.rad then throw s!"position {p}: log identity fails"
      pure (s.set p (Val.const s.m (combZ (vecOf k s.n) s.T.theta)))
  | .exp b, .root N k => do
      let v ← pureCh b
      if N < 2 then throw s!"position {p}: a root needs N ≥ 2"
      if k.length ≠ s.n then throw s!"position {p}: exponent length"
      if (N : Lvl s.n) * v ≠ combZ (vecOf k s.n) s.T.theta then
        throw s!"position {p}: root identity fails"
      pure (s.addRoot N k (radProd (vecOf k s.n) s.T.rad) p)
  | .exp b, .rootOf i m k => do
      let v ← pureCh b
      let some r := s.roots[i]? | throw s!"position {p}: no root {i}"
      let some rel := s.rels[i]? | throw s!"position {p}: no root {i}"
      if k.length ≠ s.n then throw s!"position {p}: exponent length"
      if (r.1 : Lvl s.n) * (v - combZ (vecOf k s.n) s.T.theta) ≠
          (m : Lvl s.n) * combZ (vecOf r.2 s.n) s.T.theta then
        throw s!"position {p}: rootOf identity fails"
      -- `rᵢᵐ·∏ρᵏ`, reduced: `rᵢ^{m mod Nᵢ}` with coefficient `∏ρᵏ·gᵢ^{⌊m/Nᵢ⌋}`
      let ex := (List.replicate s.m 0).set i (m % (r.1 : ℤ)).toNat
      let c := radProd (vecOf k s.n) s.T.rad * rel.g ^ (m / (r.1 : ℤ))
      pure (s.set p (Val.norm [(ex, c)]))
  | _, _ => throw s!"position {p}: the witness does not fit the node"

/-- **D3.** Run the visits in order. -/
def mwalk (sub : List Expr) (vs : List (ℕ × MAnn)) : Except String MSt :=
  vs.foldlM (fun s pa => mvisit sub s pa.1 pa.2) MSt.init

/-- **D3.** The checker with its reason: every position visited, the tower regular. -/
def modelCheckE (e : Expr) (c : MCert) : Except String MSt := do
  let sub := e.subterms
  let s ← mwalk sub c.visit
  if s.val.length ≠ sub.length then throw "not every subterm is visited"
  if !regularB s.T then throw "the tower is not regular"
  pure s

/-- **D3.** The model checker. -/
def modelCheck (e : Expr) (c : MCert) : Bool :=
  match modelCheckE e c with
  | .ok _ => true
  | .error _ => false

/-! ## Untrusted: the producer -/

/-- **Untrusted.** The witness at one position (ADR 0008's `decide`, with `expRoot` turned into a
`root` witness; reports and impure arguments give `none`). -/
def mdecide (sub : List Expr) (s : MSt) (p : ℕ) : Option MAnn := do
  let node ← sub[p]?
  let pch (c : Expr) : Option (Lvl s.n) := (s.get (posOf sub c)).bind Val.pure?
  let kOf (r : Fin s.n → ℚ) : List ℤ :=
    (List.finRange s.n).map fun j => ((denL r : ℚ) * r j).num
  match node with
  | .exp b => do
      let v ← pch b
      match spanQ s.T.w (s.T.D v) with
      | none => pure .gen
      | some r =>
        let N := denL r
        let k := kOf r
        let q ← ratOf ((N : Lvl s.n) * v - combZ (vecOf k s.n) s.T.theta)
        if q ≠ 0 then none else if N = 1 then pure (.rw k) else
        -- reuse an existing root `i`: `r = k′ + m·kᵢ/Nᵢ` with `k′` integral, `0 ≤ m < Nᵢ`
        let reuse : Option MAnn := (List.range s.roots.length).findSome? fun i =>
          let ri := s.roots.getD i (1, [])
          let ki : Fin s.n → ℚ := fun j => ((vecOf ri.2 s.n j : ℤ) : ℚ) / (ri.1 : ℚ)
          (List.range ri.1).findSome? fun (m : ℕ) =>
            let kq : Fin s.n → ℚ := fun j => r j - (m : ℚ) * ki j
            if (List.finRange s.n).all (fun j => (kq j).den = 1) then
              some (.rootOf i (m : ℤ) ((List.finRange s.n).map fun j => (kq j).num))
            else none
        match reuse with
        | some a => pure a
        | none => pure (.root N k)
  | .log b => do
      let v ← pch b
      if v = 0 then none
      match spanQ s.T.w (s.T.D v / v) with
      | none => pure .gen
      | some r =>
        let N := denL r
        let k := kOf r
        let κ ← ratOf (v ^ N / radProd (vecOf k s.n) s.T.rad)
        if κ = 1 ∧ N = 1 then pure (.rw k) else none
  | _ => pure .plain

/-- **Untrusted.** The producer: ADR 0008's visiting order, `mdecide`, the checker's own step. -/
def modelBuild (e : Expr) : Option MCert :=
  let sub := e.subterms
  let rec go : List ℕ → MSt → List (ℕ × MAnn) → Option MCert
    | [], _, acc => some ⟨acc⟩
    | p :: ps, s, acc => do
      let a ← mdecide sub s p
      match mvisit sub s p a with
      | .ok s' => go ps s' (acc ++ [(p, a)])
      | .error _ => none
  go (visitOrder e) MSt.init []

/-- Reach: the producer's certificate, checked. -/
def modelReach (e : Expr) : Bool :=
  match modelBuild e with
  | some c => modelCheck e c
  | none => false

/-! ## D4: the meaning of a checked state (the interface between the stages) -/

universe u

/-- **D4.** A value read in `L`: coefficients by `φ`, root symbol `k` by `z_k`. -/
def Val.ev {L : Type u} [Field L] {n : ℕ} (φ : Lvl n →+* L) (z : List L) (v : Val n) : L :=
  (v.map fun t => φ t.2 * ((t.1.zip z).map fun q => q.2 ^ q.1).prod).sum

/-- **D4.** A structure `S` at `X` **agrees** with a checked state `s` through `φ` and the root
values `z`: `x ↦ X`; on the tower's families, `E` and `Lg` are the tower's (`θ`, `ρ`); root `i`
(witnessed `(Nᵢ, kᵢ)`) is `zᵢ = E((Σ kᵢⱼ θⱼ)/Nᵢ)`. -/
structure Agrees {L : Type u} [Field L] [Differential L] (s : MSt) (S : ExpLog L) (X : L)
    (φ : Lvl s.n →+* L) (z : List L) : Prop where
  x : φ (Lvl.x s.n) = X
  expA : ∀ k : Fin s.n → ℤ, φ (combZ k s.T.theta) ∈ S.A ∧
    S.E (φ (combZ k s.T.theta)) = φ (radProd k s.T.rad)
  logP : ∀ k : Fin s.n → ℤ, φ (radProd k s.T.rad) ∈ S.P ∧
    S.Lg (φ (radProd k s.T.rad)) = φ (combZ k s.T.theta)
  len : z.length = s.m
  root : ∀ i : ℕ, ∀ hi : i < s.roots.length,
    φ (combZ (vecOf (s.roots[i]'hi).2 s.n) s.T.theta) / ((s.roots[i]'hi).1 : L) ∈ S.A ∧
    z[i]? = some (S.E (φ (combZ (vecOf (s.roots[i]'hi).2 s.n) s.T.theta) / ((s.roots[i]'hi).1 : L)))

/-- ADR 0008's witnesses as model witnesses. -/
def ofAnn : Ann → MAnn
  | .plain => .plain
  | .gen => .gen
  | .rw _ k => .rw k

end Risch.NonVac
