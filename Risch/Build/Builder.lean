import Risch.Build.Check

/-!
# ADR 0008: the builder (D7)

Moved from the signed-off draft (ADR 0008 v3, Appendix A; signed off 2026-11-09) unchanged. The
builder is **untrusted search**: every certificate it produces is checked by D4/D5
(`Risch/Build/Check.lean`). Three of its definitions are **provenance bodies** (signed off;
CLAUDE.md): `visitOrder`, `decide`, `build`. They fix *which* true answer `integrateExpr` gives,
and so where every cited sub-problem comes from (rule 9c), not whether it is true. The rest
(`ratOf`, `liftK`, `genAt`, `elPos`, `freeVal`, `dedupKeep`, `powRatio`, `groupBases`, `logSig`)
are untrusted helpers.

Moved in S2 (with the checker, so that the tests of ADR 0008's Appendix B run on library code);
its statements (`build_rep_order`, `build_report_order`, totality) are S5's.
-/

namespace Risch.Build

open Risch

/-! ## D7: the builder (untrusted search; its output is checked by D4/D5) -/

/-- A rational constant of `Lvl n`, if it is one (exact: `spanQ` on the family `(1)`). -/
def ratOf {n : ℕ} (v : Lvl n) : Option ℚ :=
  (spanQ (fun _ : Fin 1 => (1 : Lvl n)) v).map (· 0)

/-- Lift an element `k` levels up. -/
def liftK : (k : ℕ) → {i : ℕ} → Lvl i → Lvl (i + k)
  | 0, _, a => a
  | k + 1, _, a => Lvl.up (liftK k a)

/-- The `i`-th generator (`0` is `x`) of `Lvl m`. -/
def genAt (m i : ℕ) : Lvl m := if h : i < m + 1 then Lvl.gens m ⟨i, h⟩ else 0

/-- The `exp` and `log` subterms that occur **inside some `exp` argument**, children first
(positions in `e.subterms`): the only ones the exp groups' free reading needs as generators. (v1
first used all `exp`/`log` subterms; `spanQ` at `Lvl 3` then took 480–625 s on two test inputs.)
-/
def elPos (sub : List Expr) : List ℕ :=
  let inner : List Expr := sub.flatMap fun e => match e with
    | .exp a => a.subterms.filter fun s => match s with
      | .exp _ | .log _ => true
      | _ => false
    | _ => []
  (List.range sub.length).filter fun p => match sub[p]? with
    | some s => s ∈ inner
    | none => false

/-- **The free reading** of an expression: its `exp`/`log` subterms as independent generators of
`Lvl m` (`m` = their number). `none` on a division by `0`. Used only to order the visits. -/
def freeVal (sub : List Expr) (m : ℕ) (els : List ℕ) : Expr → Option (Lvl m)
  | .x => some (Lvl.x m)
  | .rat q => some (q : Lvl m)
  | .add a b => do pure ((← freeVal sub m els a) + (← freeVal sub m els b))
  | .mul a b => do pure ((← freeVal sub m els a) * (← freeVal sub m els b))
  | .neg a => do pure (- (← freeVal sub m els a))
  | .inv a => do
      let v ← freeVal sub m els a
      if v = 0 then none else pure v⁻¹
  | .zpow a k => do
      let v ← freeVal sub m els a
      if k < 0 ∧ v = 0 then none else pure (v ^ k)
  | e@(.exp _) | e@(.log _) => some (genAt m (els.idxOf (posOf sub e) + 1))

/-- Keep the first occurrence of each entry. -/
def dedupKeep (l : List ℕ) : List ℕ :=
  l.foldl (fun acc p => if p ∈ acc then acc else acc ++ [p]) []

/-- The relative exponent `a/b` of `v` against `h` (`vᵇ = κ·hᵃ`, `κ ∈ ℚ`, `1 ≤ |a| ≤ 4`,
`1 ≤ b ≤ 4`), if any: the log groups' test (untrusted; a bounded search, enough for the forms in
the review, L-5). S5 (re-review L-1 follow-up): `a` is signed, so `log(x⁻²)` groups with
`log x`; v3 searched `1 ≤ a ≤ 4` only. -/
def powRatio {m : ℕ} (h v : Lvl m) : Option ℚ :=
  if h = 0 ∨ v = 0 then none else
  let as : List ℤ := [1, 2, 3, 4, -1, -2, -3, -4]
  let cands := (List.range 4).flatMap fun b => as.map fun a => (a, (b + 1 : ℕ))
  (cands.find? fun ab => (ratOf (v ^ ab.2 / h ^ ab.1)).isSome).map fun ab => (ab.1 : ℚ) / ab.2

/-- Group `(position, free value)` pairs: a member joins the first group whose head it relates
to by `rel` (`some c`, `c ≠ 0`), with factor `|c|`; else it starts a group (factor `1`). Returns
each group of two or more members' smallest-factor member (the **base**). -/
def groupBases {m : ℕ} (rel : Lvl m → Lvl m → Option ℚ) (items : List (ℕ × Lvl m)) : List ℕ :=
  let groups : List (Lvl m × List (ℚ × ℕ)) := items.foldl (fun gs pv =>
    match gs.findIdx? (fun g => ((rel g.1 pv.2).filter (· ≠ 0)).isSome) with
    | some i =>
      let hd : Lvl m := (gs[i]?.map (·.1)).getD 1
      let c := (rel hd pv.2).getD 1
      gs.modify i fun g => (g.1, g.2 ++ [(|c|, pv.1)])
    | none => gs ++ [(pv.2, [(1, pv.1)])]) []
  groups.filterMap fun g =>
    if g.2.length < 2 then none else
    (g.2.foldl (fun best cp => match best with
      | none => some cp
      | some b => if cp.1 < b.1 then some cp else some b) none).map (·.2)

/-- The **signature** of a `log` argument: the positions of the `exp`/`log` subterms inside it.
Log groups form only within one signature, read in `Lvl` of that signature's size. A group can
be missed (an `exp` rewrite inside changes it, `powRatio`'s search is bounded); that costs a
report, never a wrong answer (v3, re-review L-1). S5 (the L-1 follow-up): the signature is sorted,
so `log((log x·eˣ)²)` and `log(eˣ·log x)` share one (v2: reading
all `log` arguments over every inner `exp`/`log` subterm took 363 s on `log(eˣ) + exp(log x) +
log(log x)`, `ratOf` at `Lvl 2` about 4 s per call). -/
def logSig (sub : List Expr) (a : Expr) : List ℕ :=
  (dedupKeep ((a.subterms.filter fun s => match s with
    | .exp _ | .log _ => true
    | _ => false).map (posOf sub))).mergeSort (· ≤ ·)

/-- **D7, the base-generator-first order. A provenance body (v3, re-review M-2; signed off with
`decide` and `build`):** its correctness is not needed for soundness (every certificate the
checker accepts gives a true answer), only for *which* true answer `integrateExpr` gives. **Exp groups:** read every `exp` argument freely
(`freeVal`, over `elPos`); the `exp` subterms whose free arguments differ by a nonzero rational
factor. **Log groups** (v2, review L-5): the `log` subterms with the same signature (`logSig`)
whose free arguments, read over that signature, are related by `vᵇ = κ·uᵃ` (`κ ∈ ℚ`,
`1 ≤ a, b ≤ 4`). In each group of two or more, the member with the smallest absolute factor
(exponent) is the base. The visiting order is each base's subterms (children first; bases
in position order), then all positions in post-order. Untrusted: any children-first order is
accepted by the checker; the order is part of `integrateExpr`'s body (`build_rep_order`,
`build_report_order`). -/
def visitOrder (e : Expr) (baseFirst : Bool := true) : List ℕ :=
  let sub := e.subterms
  let all := List.range sub.length
  if !baseFirst then all else
  let els := elPos sub
  let m := els.length
  let exps : List (ℕ × Lvl m) := all.filterMap fun p => match (sub[p]? : Option Expr) with
    | some (Expr.exp a) => (freeVal sub m els a).map fun v => (p, v)
    | _ => none
  let expRel (h v : Lvl m) : Option ℚ :=
    if h = 0 then none else (spanQ (fun _ : Fin 1 => h) v).map (· 0)
  let logs : List (ℕ × Expr) := all.filterMap fun p => match (sub[p]? : Option Expr) with
    | some (Expr.log a) => some (p, a)
    | _ => none
  let sigs : List (List ℕ) := (logs.map fun pa => logSig sub pa.2).foldl
    (fun acc g => if g ∈ acc then acc else acc ++ [g]) []
  let logBases : List ℕ := sigs.flatMap fun g =>
    groupBases powRatio ((logs.filter fun pa => logSig sub pa.2 = g).filterMap fun pa =>
      (freeVal sub g.length g pa.2).map fun v => (pa.1, v))
  let bases := (groupBases expRel exps ++ logBases).mergeSort (· ≤ ·)
  let pre := bases.flatMap fun p => match sub[p]? with
    | some s => s.subterms.map (posOf sub)
    | none => []
  dedupKeep (pre ++ all)

/-- **D7.** The builder's outcome (unchecked). -/
inductive BuildOut where
  | rep (c : RepCert)
  | report (w : ReportCert)
  | failed (msg : String)
  deriving Repr

/-- **D7, a provenance body (v3, re-review M-2).** The witness at one position, or a report (structure-theorem witnesses, ADR 0006:
`spanQ` on the step targets; `N = denL r`, `kⱼ = N·rⱼ`; `q`, `κ` read off with `ratOf`). -/
def decide (sub : List Expr) (s : St) (p : ℕ) : Except (Option Report) Ann := do
  let some node := sub[p]? | throw none
  let ch (c : Expr) : Except (Option Report) (Lvl s.n) :=
    match s.get (posOf sub c) with
    | some v => .ok v
    | none => .error none
  let kOf (r : Fin s.n → ℚ) : List ℤ :=
    (List.finRange s.n).map fun j => ((denL r : ℚ) * r j).num
  match node with
  | .inv b => do if (← ch b) = 0 then throw (some .undefined) else pure .plain
  | .zpow b k => do if k < 0 ∧ (← ch b) = 0 then throw (some .undefined) else pure .plain
  | .exp b => do
      let v ← ch b
      match spanQ s.T.w (s.T.D v) with
      | none => pure .gen
      | some r =>
        let N := denL r
        let k := kOf r
        match ratOf ((N : Lvl s.n) * v - combZ (vecOf k s.n) s.T.theta) with
        | none => throw none
        | some q =>
          if q ≠ 0 then throw (some (.expConst N k q))
          else if N = 1 then pure (.rw 1 k) else throw (some (.expRoot N k))
  | .log b => do
      let v ← ch b
      if v = 0 then throw (some .undefined)
      match spanQ s.T.w (s.T.D v / v) with
      | none => pure .gen
      | some r =>
        let N := denL r
        let k := kOf r
        match ratOf (v ^ N / radProd (vecOf k s.n) s.T.rad) with
        | none => throw none
        | some κ =>
          if κ ≠ 1 then throw (some (.logConst N k κ))
          else if N = 1 then pure (.rw 1 k) else throw (some (.logRoot N k))
  | _ => pure .plain

/-- **D7, a provenance body (v3, re-review M-2).** The builder: visit in `visitOrder`, decide each witness, advance with the checker's
own step (`visitOne`), and stop at the first report. -/
def build (e : Expr) (baseFirst : Bool := true) : BuildOut :=
  let sub := e.subterms
  let rec go : List ℕ → St → List (ℕ × Ann) → BuildOut
    | [], _, acc => .rep ⟨acc⟩
    | p :: ps, s, acc =>
      match decide sub s p with
      | .error (some r) => .report ⟨acc, p, r⟩
      | .error none => .failed s!"internal at position {p}"
      | .ok a =>
        match visitOne sub s p a with
        | .ok s' => go ps s' (acc ++ [(p, a)])
        | .error m => .failed m
  go (visitOrder e baseFirst) St.init []

end Risch.Build
