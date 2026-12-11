import Risch.TB.Check

/-!
# ADR 0055: the builder (TB-D5)

Moved verbatim from the signed-off draft `notes/decisions/0055-draft/signed/Draft.lean` (lines 470–1184).
-/

namespace Risch.TB

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential

universe u

/-! ## TB-D5: the builder -/

section MapE
variable {K₀ K : Type} [Field K₀] [Field K]
/-- The integrand over `K'`. -/
def _root_.Risch.M2I.ExprK.mapC (φ : K₀ → K) : ExprK K₀ → ExprK K
  | .x => .x
  | .cst c => .cst (φ c)
  | .add a b => .add (a.mapC φ) (b.mapC φ)
  | .mul a b => .mul (a.mapC φ) (b.mapC φ)
  | .neg a => .neg (a.mapC φ)
  | .inv a => .inv (a.mapC φ)
  | .zpow a z => .zpow (a.mapC φ) z
  | .exp a => .exp (a.mapC φ)
  | .log a => .log (a.mapC φ)

end MapE


/-- **TB-D5 (v2).** Typed refusals (decision 1: `tooMany` removed). -/
inductive RefuseC where
  /-- An inverse of `0`, a negative power of `0` or a `log 0`, in the tower. -/
  | undefined
  /-- An exp whose argument's derivative has a fractional coefficient on a log generator that no
  rescaled or rebased exp generator absorbs (after the coprime-base split, decision 2). (v5) Only
  on `sfIn` inputs, (v7, ADR 0063 S4-D7) or on runs whose pass 1 pushes no witness generator
  (`noWitB`), where its meaning (S4-D6: out of the post-order transcendental class wherever the run
  is in step 4's class) is claimed; otherwise the run refuses `outOfScope "witness generator in
  pass 1"` instead. -/
  | rootOverLog
  /-- **(v3: decision 3, H2)** An honest out-of-scope refusal: claims nothing. Its reasons: the
  restarts exceed `fuelOf e₀` (TB-S12: never on in-class `sfIn` inputs), and (v5, v6) a would-be
  `rootOverLog` on an input outside `sfIn` whose pass 1 pushes a witness generator (v7, ADR 0063
  S4-D7: `noWitB`, decided by the run; v6 also refused a ledger entry, `noLedgerB`), and (stage 2, the lead
  2026-11-27) a restart that would charge an already-charged pair (`"repeat"`, decided by the run;
  TB-S8 shows it never happens on in-class inputs). `outOfClass` is removed (v3); v3's exponent
  cap is removed (v4, re-review H-A). -/
  | outOfScope (why : String)
  /-- The builder's own failure (TB-S8′ says it does not happen under its hypotheses). -/
  | internal (why : String)
  deriving DecidableEq

section Builder

open CompPoly CPolynomial

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **TB-D5 (v2).** Untrusted constant operations of a configuration. Each output is checked by
the builder (an exact identity in `K`) before it is used, except `logIndep`, which is a check
itself (sound for `FQ`: TB-S10a). -/
structure ConstOps (K₀ K : Type) where
  /-- A candidate preimage under `ι`. -/
  back : K → Option K₀ := fun _ => none
  /-- A candidate split `κ = κ₀ · Π σₑ^{nₑ}` over the given exp symbols. -/
  splitSym : List K → K → Option (K × List ℤ) := fun _ _ => none
  /-- A candidate relation `κ^N = ± Π bᵢ^{mᵢ}`. -/
  logRel : List K → K → Option (ℕ × List ℤ) := fun _ _ => none
  /-- `true` only if `bs ++ [κ]` is multiplicatively independent modulo `±1`. -/
  logIndep : List K → K → Bool := fun _ _ => false
  /-- (known debt 27 step 1, ADR 0051; for the in-pass re-basing, unused until step 2) Re-base the
  `j`-th symbol: the map `σⱼ ↦ σⱼᵈ` on `K`. Trusted only through `RebaseLawful` (a hypothesis of
  every lemma that uses it; proved for `FQ`, `rebaseLawful_cfFQ`). -/
  rebase : ℕ → ℕ → K → K := fun _ _ x => x

/-- **TB-D5.** The builder's configuration: the inclusion, the number of symbols, the symbols, the
constant operations. -/
structure BCfg (K₀ K : Type) [Field K₀] [Field K] where
  ι : K₀ → K
  J : ℕ
  σ : List K
  ops : ConstOps K₀ K := {}

/-! ### (v2, decision 2) The coprime squarefree base of the log arguments -/

/-- Polynomials in level `j`'s variable: `x` over `K` (`j = 0`), `tⱼ` over level `j − 1`. -/
def PolyLv (K : Type) [Field K] [DecidableEq K] [CharZero K] : ℕ → Type
  | 0 => Poly K
  | j + 1 => Poly (LvlK K j)

/-- A piece of the base: a level and a monic squarefree polynomial in its variable. -/
abbrev Piece (K : Type) [Field K] [DecidableEq K] [CharZero K] := Σ j : ℕ, PolyLv K j

/-- Yun's squarefree factors with their multiplicities (nonconstant ones). -/
def sqfPieces {F : Type} [Field F] [DecidableEq F] (p : Poly F) : List (Poly F × ℕ) :=
  ((Risch.Poly.yun p).zipIdx.map fun ai => (ai.1, ai.2 + 1)).filter fun ai => 0 < ai.1.natDegree

/-- **TB-D5 (v2).** `v = c · Π pᵢ^{eᵢ}` with monic squarefree pieces level by level (the
numerator's leading coefficient recursed into the level below; reduced denominators are monic). -/
def decompLv : (n : ℕ) → LvlK K n → List (Piece K × ℤ) × K
  | 0, v =>
    let f : Frac K := v
    let lc := f.1.num.leadingCoeff
    ((sqfPieces (C lc⁻¹ * f.1.num)).map (fun ae => (⟨0, ae.1⟩, (ae.2 : ℤ))) ++
      (sqfPieces f.1.den).map (fun ae => (⟨0, ae.1⟩, -(ae.2 : ℤ))), lc)
  | n + 1, v =>
    let f : Frac (LvlK K n) := v
    let lc := f.1.num.leadingCoeff
    let r := decompLv n lc
    ((sqfPieces (C lc⁻¹ * f.1.num)).map (fun ae => (⟨n + 1, ae.1⟩, (ae.2 : ℤ))) ++
      (sqfPieces f.1.den).map (fun ae => (⟨n + 1, ae.1⟩, -(ae.2 : ℤ))) ++ r.1, r.2)

/-- Insert a squarefree polynomial into a coprime squarefree base (flags: covered by the
generators' radicals). Returns the new base, the split parts of covered pieces (each needs a
witness generator) and the parts of the inserted polynomial. -/
def insertF {F : Type} [Field F] [DecidableEq F] :
    List (Poly F × Bool) → Poly F → List (Poly F × Bool) × List (Poly F) × List (Poly F)
  | [], p => if p.natDegree = 0 then ([], [], []) else ([(p, false)], [], [p])
  | (q, cv) :: B, p =>
    if p.natDegree = 0 then ((q, cv) :: B, [], []) else
    let g := gcdMonic q p
    if g.natDegree = 0 then
      let r := insertF B p
      ((q, cv) :: r.1, r.2.1, r.2.2)
    else
      let q' := q / g
      let r := insertF B (p / g)
      let keep := if q'.natDegree = 0 then [] else [(q', cv)]
      ((g, cv) :: keep ++ r.1, (if cv && decide (0 < q'.natDegree) then [g] else []) ++ r.2.1,
        g :: r.2.2)

def insertLv : (j : ℕ) → List (PolyLv K j × Bool) → PolyLv K j →
    List (PolyLv K j × Bool) × List (PolyLv K j) × List (PolyLv K j)
  | 0, B, p => insertF (F := K) B p
  | j + 1, B, p => insertF (F := LvlK K j) B p

def PolyLv.beq : (j : ℕ) → PolyLv K j → PolyLv K j → Bool
  | 0, a, b => decide ((show Poly K from a) = (show Poly K from b))
  | j + 1, a, b => decide ((show Poly (LvlK K j) from a) = (show Poly (LvlK K j) from b))

/-- The base at one level. -/
def baseAt (B : List (Piece K × Bool)) (j : ℕ) : List (PolyLv K j × Bool) :=
  B.filterMap fun pc => if h : pc.1.1 = j then some (h ▸ pc.1.2, pc.2) else none

def setAt (B : List (Piece K × Bool)) (j : ℕ) (L : List (PolyLv K j × Bool)) :
    List (Piece K × Bool) :=
  B.filter (fun pc => pc.1.1 ≠ j) ++ L.map fun ac => (⟨j, ac.1⟩, ac.2)

/-- A piece as a witness (the checker evaluates it at the current level). -/
def pieceLW : (j : ℕ) → PolyLv K j → LW K
  | 0, a => LW.ofLvl 0 (show LvlK K 0 from Frac.ofP (a : Poly K))
  | j + 1, a => LW.ofLvl (j + 1) (show LvlK K (j + 1) from (Frac.ofP (a : Poly (LvlK K j))))

/-- **TB-D5 (v2).** Insert a log argument's pieces into the base. Returns the new base (every part
of the argument covered) and the witnesses to push: split parts of covered pieces and uncovered
parts of the argument, in order. -/
def splitIn (B : List (Piece K × Bool)) : List (Piece K × ℤ) → List (Piece K × Bool) × List (LW K)
  | [] => (B, [])
  | (⟨j, a⟩, _) :: ps =>
    let r := insertLv j (baseAt B j) a
    let unc := r.2.2.filter fun q => (r.1.find? fun bc => PolyLv.beq j bc.1 q).any (!·.2)
    let ws := r.2.1 ++ unc
    let Bj := r.1.map fun bc =>
      if (r.2.2.any fun q => PolyLv.beq j bc.1 q) || (r.2.1.any fun q => PolyLv.beq j bc.1 q)
      then (bc.1, true) else bc
    let rest := splitIn (setAt B j Bj) ps
    (rest.1, ws.map (pieceLW j) ++ rest.2)

/-! ### The builder's state -/

/-- One pass's choices: exp generators' scale and rebase, log generators' shifts, and (v2) the
exp constants' divisors (by the position that created the entry). -/
structure BRun (K : Type) where
  scale : List (ℕ × ℕ) := []
  lc : List (ℕ × List (ℕ × ℤ)) := []
  shift : List (ℕ × K) := []
  ediv : List (ℕ × ℕ) := []
  /-- (v2, decision 2, on demand) Log positions whose argument is split over the coprime base: a
  later fractional coefficient on their generator requested it (splitting every argument costs
  gcds over `FQ`'s unreduced fractions). -/
  splitAt : List ℕ := []
  /-- (v4, re-review L-1) TB-S12's measure: the (kind, position) each restart is charged to (`0` a
  tower rescale at an exp position, `1` a re-basing at an exp position, `2` a split log position).
  Each restart appends pairs not yet listed (`loopStep_fresh`); (known debt 27, the restart
  alternative) a kind-`0`/`2` restart first clears the kind-`1` pairs (a new epoch). The list has at
  most `2·nEL e₀` pairs (`charged_le`), at most `nE e₀` of kind `1` (`charged1_le`), so the fuel
  suffices (`reached_passes`). -/
  charged : List (ℕ × ℕ) := []
  /-- (v4, re-review L-1) The passes used (a measurement output). -/
  passes : ℕ := 1

/-- The mirror over `K₀`: the checker's walk with the same annotations, the symbols read as `0`
(untrusted: it only proposes the descent, which `repOfC` checks by lifting). -/
abbrev Mirror (K₀ : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] :=
  StC K₀ × List (ℕ × AnnC K₀) × List (LedgerE K₀)

/-- The builder's state. -/
structure BSt (K₀ K : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K]
    [CharZero K] where
  s : StC K
  anns : List (ℕ × AnnC K)
  L : List (LedgerE K)
  /-- (v2) The position that created each ledger entry. -/
  epos : List ℕ
  isExp : List Bool
  gpos : List ℕ
  /-- Log-constant events `(position, relation, N, ledger entry)` (for the shifts). -/
  ev : List (ℕ × List ℚ × ℕ × ℕ)
  m0 : Option (Mirror K₀)
  /-- (v2) The coprime squarefree base of the radicals' pieces. -/
  base : List (Piece K × Bool)

inductive BR (K₀ K : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K]
    [CharZero K] where
  | go (b : BSt K₀ K)
  /-- A refusal, with the state reached (v3, H2: the trace is total). -/
  | fail (why : RefuseC) (b : BSt K₀ K)
  /-- A restart at exp position `p`, with the state reached (v3: kept as the trace if the fuel runs
  out). -/
  | rescale (upd : List (ℕ × ℕ × List (ℕ × ℤ))) (p : ℕ) (b : BSt K₀ K)
  /-- (v2) The exp constants' basis is refined at exp position `p`: entry created at a position,
  divided further. -/
  | rescaleE (upd : List (ℕ × ℕ)) (p : ℕ) (b : BSt K₀ K)
  /-- (v2) Split these log positions' arguments over the base (decision 2, on demand). -/
  | rescaleS (ps : List ℕ) (b : BSt K₀ K)

def lookD {α : Type} (l : List (ℕ × α)) (p : ℕ) (d : α) : α :=
  ((l.find? (·.1 = p)).map (·.2)).getD d

def unitV (n i : ℕ) (z : ℤ) : List ℤ := (List.range n).map fun j => if j = i then z else 0

/-- **(v2)** `Q` in the `ℤ`-span of the ledger's exponents (`Σ mᵢaᵢ`), exactly: `spanQS` over the
constants, then integrality (the ledger's exponents are `ℚ`-independent, TB-S10). -/
def solveZ (σ : List K) (L : List (LedgerE K)) (Q : K) : Option (List ℤ) :=
  let as := L.map (·.a σ)
  match spanQS (k := 0) (fun j : Fin as.length => LvlK.cst 0 (as.get j)) (LvlK.cst 0 Q) with
  | some r => if (List.finRange as.length).all (fun j => (r j).den == 1) then
      some ((List.finRange as.length).map fun j => (r j).num) else none
  | none => none

/-- The mirror's value at a position, read at the main walk's level (or nothing). -/
def BSt.get0 (b : BSt K₀ K) (q : ℕ) : Option (LvlK K₀ b.s.n) :=
  b.m0.bind fun m => if h : m.1.n = b.s.n then (m.1.get q).map (h ▸ ·) else none

/-- Apply the checker's own step with the builder's annotation, and the mirror's. -/
def BSt.apply (cf : BCfg K₀ K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀)) (b : BSt K₀ K)
    (p : ℕ) (a : AnnC K) (L : List (LedgerE K)) (a0 : Option (AnnC K₀ × List (LedgerE K₀)))
    (gen : Option Bool) (ev : List (ℕ × List ℚ × ℕ × ℕ)) (epos : List ℕ)
    (base : List (Piece K × Bool)) : BR K₀ K :=
  match visitC cf.σ L sub b.s p a with
  | .ok s' =>
    let m0' : Option (Mirror K₀) := do
      let (s0, an0, _) ← b.m0
      let (a0, L0) ← a0
      match visitC (List.replicate cf.J 0) L0 sub0 s0 p a0 with
      | .ok s0' => some (s0', an0 ++ [(p, a0)], L0)
      | .error _ => none
    .go ⟨s', b.anns ++ [(p, a)], L, epos, b.isExp ++ (gen.map ([·])).getD [],
      b.gpos ++ (gen.map fun _ => [p]).getD [], ev, m0', base⟩
  | .error m => .fail (.internal m) b

/-- (known debt 27, the restart alternative) A relation's normal form: divided by the gcd of `N`
and the `mᵢ`. -/
def canonRel (N : ℕ) (m : List ℤ) : ℕ × List ℤ :=
  let g : ℕ := m.foldr (fun z acc => Nat.gcd z.natAbs acc) N
  if g = 0 then (N, m) else (N / g, m.map (· / (g : ℤ)))

/-- **(v2)** The log-constant step: `vᴺ = κ·Πρᵏ`. The symbol part of `κ` is split off over the
exp entries, a relation with the log entries is used when one is checked, else a new entry
(decision: log constants over a base of their arguments; TB-S10). (v3, decision 5, review L1)
`κ₀ = −1` without witness generators is refused `undefined`: then `v`, the `ρⱼ` and the ledger's
`bᵢ` lie in `P`, and `p, −p ∈ P` is impossible in any `ExpLog` (the review's `not_neg_mem_P`). -/
def logConstAnn (cf : BCfg K₀ K) (b : BSt K₀ K) (N : ℕ) (k : List ℤ) (κ : K) :
    Except RefuseC (AnnC K × List (LedgerE K) × Bool) :=
  let L := b.L
  -- (stage 2b, the lead 2026-11-28, alternative (4), extended) once the run has a witness
  -- generator, every log rewrite gets its own fresh entry for the whole constant: its symbol stands
  -- for some logarithm of `κ` (the witness generators are complex logarithms of their pieces; the
  -- branch offsets are absorbed here)
  if b.anns.any (fun pa => match pa.2 with | .genW .. => true | _ => false) then
    if L.length < cf.J then
      .ok (.rwL N k (unitV (L.length + 1) L.length 1), L ++ [.logK L.length 1 κ false], true)
    else .error (.internal "ledger full")
  else
  let ex := L.zipIdx.filterMap fun ei => match ei.1 with
    | .expK j _ => some (ei.2, cf.σ.getD j 0) | _ => none
  let lg := L.zipIdx.filterMap fun ei => match ei.1 with
    | .logK _ _ bb _ => some (ei.2, bb) | _ => none
  let prodE (n : List ℤ) : K := (ex.zip n).foldr (fun en acc => zpowB en.1.2 en.2 * acc) 1
  let (κ0, nE) : K × List ℤ := match cf.ops.splitSym (ex.map (·.2)) κ with
    | some (κ0, n) => if n.length = ex.length ∧ κ0 * prodE n = κ then (κ0, n)
        else (κ, ex.map fun _ => 0)
    | none => (κ, ex.map fun _ => 0)
  let place (lgm : List ℤ) (exm : List ℤ) (len : ℕ) : List ℤ :=
    (List.range len).map fun i =>
      (((lg.zip lgm).find? (·.1.1 = i)).map (·.2)).getD
        ((((ex.zip exm).find? (·.1.1 = i)).map (·.2)).getD 0)
  if κ0 = 1 then .ok (.rwL N k (place [] nE L.length), L, false)
  else if κ0 ^ 2 = 1 then
    if b.anns.any (fun pa => match pa.2 with | .genW .. => true | _ => false) then
      .ok (.rwL (2 * N) (k.map (2 * ·)) (place [] (nE.map (2 * ·)) L.length), L, false)
    else .error .undefined
  else
    let relOK (N2 : ℕ) (m : List ℤ) : Bool :=
      decide (0 < N2 ∧ m.length = lg.length ∧
        npowB κ0 (2 * N2) = ((lg.zip m).foldr (fun bm acc => zpowB bm.1.2 bm.2 * acc) 1) ^ 2)
    -- (known debt 27, the restart alternative) the checked relation in normal form
    -- (`gcd(N, m) = 1`, `N > 0`), re-checked; the found one if the normal form fails the check
    let rel : Option (ℕ × List ℤ) := match cf.ops.logRel (lg.map (·.2)) κ0 with
      | some (N2, m) =>
        if relOK N2 m then
          let c := canonRel N2 m
          some (if relOK c.1 c.2 then c else (N2, m))
        else none
      | none => none
    match rel with
    | some (N2, m) =>
      .ok (.rwL (2 * N * N2) (k.map (2 * N2 * ·))
        (place (m.map (2 * ·)) (nE.map (2 * N2 * ·)) L.length), L, false)
    | none =>
      if L.length < cf.J then
        let i := L.length
        let L' := L ++ [.logK i 1 κ0 false]
        .ok (.rwL N k (place [] nE L'.length |>.set i 1), L', true)
      else .error (.internal "ledger full")

/-- (amendment, the lead 2026-11-26) The log entries' flags from the visits: exact iff an odd lone
use exists, else absolute (applied to the ledger and to its `K₀` mirror, same indices). -/
def setFlags {X : Type} (L : List (LedgerE K)) (vs : List (ℕ × AnnC K)) (L' : List (LedgerE X)) :
    List (LedgerE X) :=
  L'.zipIdx.map fun ei => match ei.1 with
    | .logK j c b _ => .logK j c b (!(oddLone L vs ei.2))
    | e => e

/-- (known debt 27, the restart alternative) The genE rule's re-basing request: the constant's
coordinates on the ledger's exponents, when fractional on exp entries only (by creating position,
with the denominators). -/
def genERebase (σ : List K) (L : List (LedgerE K)) (epos : List ℕ) (Q : K) : Option (List (ℕ × ℕ)) :=
  let as := L.map (·.a σ)
  match spanQS (k := 0) (fun j : Fin as.length => LvlK.cst 0 (as.get j)) (LvlK.cst 0 Q) with
  | some rr =>
    let fr := (List.finRange as.length).filter fun j => (rr j).den ≠ 1
    if fr ≠ [] ∧ !(fr.any fun j => isLogAt L j.1) then
      some (fr.map fun j => (epos.getD j.1 0, (rr j).den))
    else none
  | none => none

/-- **TB-D5 (v2). One step of the builder.** -/
def bstep (cf : BCfg K₀ K) (rn : BRun K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀))
    (b : BSt K₀ K) (p : ℕ) : BR K₀ K :=
  let s := b.s
  let ch (c : ExprK K) := s.get (posOf sub c)
  let ch0 (c : ExprK K) := b.get0 (posOf sub c)
  let L := b.L
  let L0 : Option (List (LedgerE K₀)) := b.m0.map (·.2.2)
  let same (a0 : AnnC K₀) : Option (AnnC K₀ × List (LedgerE K₀)) := L0.map (a0, ·)
  let ap (a : AnnC K) (a0 : Option (AnnC K₀ × List (LedgerE K₀))) (gen : Option Bool) :=
    b.apply cf sub sub0 p a L a0 gen b.ev b.epos b.base
  match sub[p]? with
  | none => .fail (.internal "range") b
  | some node =>
  match node with
  | .inv c => match ch c with
    | some v => if v = 0 then .fail .undefined b else ap .plain (same .plain) none
    | none => .fail (.internal "child") b
  | .zpow c z => match ch c with
    | some v => if z < 0 ∧ v = 0 then .fail .undefined b else ap .plain (same .plain) none
    | none => .fail (.internal "child") b
  | .exp c => match ch c with
    | none => .fail (.internal "child") b
    | some v =>
      match spanQS s.T.w (s.T.D v) with
      | none =>
        let d := lookD rn.scale p 1
        let cs := lookD rn.lc p []
        let cv : List ℤ := (List.range s.n).map fun j =>
          if b.isExp.getD j false then 0 else lookD cs (b.gpos.getD j 0) 0
        let q : K := ((ch0 c).bind fun v0 => constOfK (v - LvlK.mapF cf.ι s.n v0)).getD 0
        -- (known debt 27, the restart alternative, signed off 2026-12-09) the dropped constant is
        -- placed by `ℚ`-relations: integral coordinates → drop `q`; fractional on exp entries only
        -- → a re-basing restart at `p` if `p` is uncharged (option (a), the lead 2026-12-09);
        -- otherwise (fractional elsewhere, or `p` charged) drop `0`
        match (if rn.charged.contains (1, p) then none
            else genERebase cf.σ L b.epos (q - s.shK cv)) with
        | some upd => .rescaleE upd p b
        | none =>
        let try1 := (solveZ cf.σ L (q - s.shK cv)).map fun m => AnnC.genE d cv q m
        let try2 := (solveZ cf.σ L (0 - s.shK cv)).map fun m => AnnC.genE d cv 0 m
        match try1 <|> try2 with
        | some a =>
          let a0 : AnnC K₀ := match a with
            | .genE d cv _ m => .genE d cv 0 m
            | _ => .plain
          -- (v2) the exp generator's radical `t` covers the piece `X` at the new level
          match b.apply cf sub sub0 p a L (same a0) (some true) b.ev b.epos b.base with
          | .go b' => .go ⟨b'.s, b'.anns, b'.L, b'.epos, b'.isExp, b'.gpos, b'.ev, b'.m0,
              b'.base ++ [(⟨s.n + 1, (X : Poly (LvlK K s.n))⟩, true)]⟩
          | r => r
        | none => .fail (.internal "genE: ledger") b
      | some r =>
        let bad := (List.finRange s.n).filter fun j => (r j).den ≠ 1
        let badL := bad.filter fun j => !(b.isExp.getD j.1 false)
        let badE := bad.filter fun j => b.isExp.getD j.1 false
        let unsplit := (badL.map fun l => b.gpos.getD l.1 0).filter fun g => !(rn.splitAt.contains g)
        if unsplit ≠ [] then .rescaleS unsplit.eraseDups b
        else if badL ≠ [] then
          let tryE (e : Fin s.n) : Option (ℕ × ℕ × List (ℕ × ℤ)) :=
            let q := (r e).den
            let pe := (r e).num
            (badL.foldr (fun l acc => acc.bind fun cl =>
              ((List.range q).find? fun (c : ℕ) => ((r l - (pe : ℚ) / q * (c : ℚ)).den = 1)).map
                fun c => (b.gpos.getD l.1 0, (c : ℤ)) :: cl) (some [])).map
              fun cl => (b.gpos.getD e.1 0, q, cl)
          match badE.findSome? tryE with
          -- (v5, H-2 (b)) every bad exp generator at once: the absorbing one with its log
          -- combination, the others by their denominators, so `p` is charged once
          | some u => .rescale (u :: (badE.filter (fun j => b.gpos.getD j.1 0 ≠ u.1)).map
              fun j => (b.gpos.getD j.1 0, (r j).den, [])) p b
          | none => .fail .rootOverLog b
        else if bad ≠ [] then .rescale (bad.map fun j => (b.gpos.getD j.1 0, (r j).den, [])) p b
        else
          let k : List ℤ := (List.finRange s.n).map fun j => (r j).num
          match constOfK (v - combZ (vecOf k s.n) s.T.theta) with
          | none => .fail (.internal "exp: not a constant") b
          | some q =>
            let Q := q + s.shK k
            let as := L.map (·.a cf.σ)
            let newE : BR K₀ K :=
              if L.length < cf.J then
                let i := L.length
                let a := Q / ((lookD rn.ediv p 1 : ℕ) : K)
                let L' := L ++ [.expK i a]
                let m := unitV L'.length i ((lookD rn.ediv p 1 : ℕ) : ℤ)
                let a0 : Option (AnnC K₀ × List (LedgerE K₀)) := do
                  let L0 ← L0
                  let v0 ← ch0 c
                  let m0 ← b.m0
                  if h : m0.1.n = s.n then
                    let q0 ← constOfK (v0 - combZ (vecOf k s.n) (h ▸ m0.1.T.theta))
                    pure (.rwE k m, L0 ++ [.expK i (q0 / ((lookD rn.ediv p 1 : ℕ) : K₀))])
                  else none
                b.apply cf sub sub0 p (.rwE k m) L' a0 none b.ev (b.epos ++ [p]) b.base
              else .fail (.internal "ledger full") b
            match spanQS (k := 0) (fun j : Fin as.length => LvlK.cst 0 (as.get j)) (LvlK.cst 0 Q) with
            | some rr =>
              let fr := (List.finRange as.length).filter fun j => (rr j).den ≠ 1
              if fr = [] then
                let m := (List.finRange as.length).map fun j => (rr j).num
                ap (.rwE k m) (same (.rwE k m)) none
              -- (known debt 27, the restart alternative, option (a′)) fractional on exp entries
              -- only: a re-basing restart at an uncharged `p`; at a charged one `newE`, fallback (b)
              -- as on `main` (the ledger is then not free; `ranGen` claims nothing)
              else if !(fr.any (fun j => isLogAt L j.1)) && !(rn.charged.contains (1, p)) then
                .rescaleE (fr.map fun j => (b.epos.getD j.1 0, (rr j).den)) p b
              else
                -- an algebraic constant (a fractional multiple of a log constant, `e^{½ log 2}`):
                -- a new entry, the ledger not free (decision 1: no refusal; v3: `ranGen` is gated
                -- on `ledgerFreeB`, so this certificate's generic answer claims nothing)
                newE
            | none => newE
  | .log c => match ch c with
    | none => .fail (.internal "child") b
    | some v =>
      if v = 0 then .fail .undefined b else
      match spanQS s.T.w (s.T.D v / v) with
      | none =>
        if !(rn.splitAt.contains p) then
          ap (.genL (lookD rn.shift p 0)) (same (.genL 0)) (some false)
        else
        -- (v2, decision 2) split the argument over the coprime squarefree base
        let dc := decompLv s.n v
        let sp := splitIn b.base dc.1
        match dc.1, sp.2 with
        | [(_, 1)], [_] =>
          -- a single new piece: the argument itself is the generator (v1's `genL`)
          match b.apply cf sub sub0 p (.genL (lookD rn.shift p 0)) L (same (.genL 0)) (some false)
              b.ev b.epos sp.1 with
          | r => r
        | _, ws =>
          -- push the witness generators, then visit the position as a rewrite (next pass of
          -- `bstep` at the same position, now in span)
          let push : BR K₀ K := ws.foldl (fun acc u => match acc with
            | .go bb =>
              let uv : LvlK K bb.s.n := u.eval bb.s.n
              if uv = 0 then acc else
              match spanQS bb.s.T.w (bb.s.T.D uv / uv) with
              | some _ => acc
              | none =>
                let a0 := (u.mapO cf.ops.back).map fun u0 => (AnnC.genW u0 0)
                match visitC cf.σ bb.L sub bb.s p (.genW u (lookD rn.shift p 0)) with
                | .ok s' =>
                  let m0' : Option (Mirror K₀) := do
                    let (s0, an0, L0) ← bb.m0
                    let a0 ← a0
                    match visitC (List.replicate cf.J 0) L0 sub0 s0 p a0 with
                    | .ok s0' => some (s0', an0 ++ [(p, a0)], L0)
                    | .error _ => none
                  .go ⟨s', bb.anns ++ [(p, AnnC.genW u (lookD rn.shift p 0))], bb.L, bb.epos,
                    bb.isExp ++ [false], bb.gpos ++ [p], bb.ev, m0', bb.base⟩
                | .error m => .fail (.internal m) bb
            | r => r) (.go ⟨b.s, b.anns, b.L, b.epos, b.isExp, b.gpos, b.ev, b.m0, sp.1⟩)
          match push with
          | .go bb => logRw cf sub sub0 bb p c
          | r => r
      | some _ => logRw cf sub sub0 b p c
  | _ => ap .plain (same .plain) none
where
  /-- The log position as a rewrite (in span). -/
  logRw (cf : BCfg K₀ K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀)) (b : BSt K₀ K) (p : ℕ)
      (c : ExprK K) : BR K₀ K :=
    let s := b.s
    match s.get (posOf sub c) with
    | none => .fail (.internal "child") b
    | some v =>
      match spanQS s.T.w (s.T.D v / v) with
      | none => .fail (.internal "split: still not in span") b
      | some r =>
        let N := denL r
        let k : List ℤ := (List.finRange s.n).map fun j => ((N : ℚ) * r j).num
        match constOfK (npowB v N / radProdK (vecOf k s.n) s.T.rad) with
        | none => .fail (.internal "log: not a constant") b
        | some κ =>
          match logConstAnn cf b N k κ with
          | .error w => .fail w b
          | .ok (a, L', isNew) =>
            let L0 := b.m0.map (·.2.2)
            let a0 : Option (AnnC K₀ × List (LedgerE K₀)) := do
              let L0 ← L0
              if isNew then
                let v0 ← b.get0 (posOf sub c)
                let m0 ← b.m0
                if h : m0.1.n = s.n then
                  let κ0 ← constOfK (npowB v0 N / radProdK (vecOf k s.n) (h ▸ m0.1.T.rad))
                  match a with
                  | .rwL N' k' m' => pure (.rwL N' k' m', L0 ++ [.logK L0.length 1 κ0 false])
                  | _ => none
                else none
              else match a with
                | .rwL N' k' m' => pure (.rwL N' k' m', L0)
                | _ => none
            let ev := if isNew then b.ev ++ [(p, List.ofFn r, N, b.L.length)] else b.ev
            let epos := if isNew then b.epos ++ [p] else b.epos
            b.apply cf sub sub0 p a L' a0 none ev epos b.base

/-- One pass over the positions (post-order), with a starting ledger and mirror ledger. -/
def bpass (cf : BCfg K₀ K) (rn : BRun K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀))
    (L : List (LedgerE K)) (epos : List ℕ) (L0 : Option (List (LedgerE K₀))) : BR K₀ K :=
  let rec go : List ℕ → BSt K₀ K → BR K₀ K
    | [], b => .go b
    | p :: ps, b =>
      match bstep cf rn sub sub0 b p with
      | .go b' => go ps b'
      | r => r
  go (List.range sub.length)
    ⟨StC.init, [], L, epos, [], [], [], L0.map fun L0 => (StC.init, [], L0), []⟩

def mergeScale (old : List (ℕ × ℕ) × List (ℕ × List (ℕ × ℤ)))
    (upd : List (ℕ × ℕ × List (ℕ × ℤ))) : List (ℕ × ℕ) × List (ℕ × List (ℕ × ℤ)) :=
  upd.foldl (fun (sc, lc) (p, d', c') =>
    let d := lookD sc p 1
    let c := lookD lc p []
    let keys := (c.map (·.1) ++ c'.map (·.1)).eraseDups
    let cNew := keys.map fun g => (g, lookD c g 0 + (d : ℤ) * lookD c' g 0)
    ((sc.filter (·.1 ≠ p)) ++ [(p, d * d')], (lc.filter (·.1 ≠ p)) ++ [(p, cNew)])) old

def mergeE (old : List (ℕ × ℕ)) (upd : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  upd.foldl (fun acc pd => (acc.filter (·.1 ≠ pd.1)) ++ [(pd.1, lookD acc pd.1 1 * pd.2)]) old

/-- The log generators' shifts that absorb pass 1's log constants (the prototype's choice: a log
generator in the relation, or a log generator whose `K`-multiple is an exp generator's argument). -/
def shiftsOf (cf : BCfg K₀ K) (b : BSt K₀ K) : List (ℕ × K) :=
  b.ev.foldl (fun acc (_, r, N, i) =>
    let c := cf.σ.getD i 0
    let ws := List.ofFn b.s.T.w
    let idx := (List.range r.length).filter fun j => r.getD j 0 ≠ 0
    let cand := idx.findSome? fun j =>
      if b.isExp.getD j false then none else
      let g := b.gpos.getD j 0
      if acc.any (·.1 = g) then none else some (g, c / ((N : K) * (r.getD j 0 : K)))
    let cand := cand <|> idx.findSome? fun j =>
      if !(b.isExp.getD j false) then none else
      (List.range j).findSome? fun l =>
        if b.isExp.getD l false then none else
        let g := b.gpos.getD l 0
        if acc.any (·.1 = g) then none else
        match ws[j]?, ws[l]? with
        | some wj, some wl =>
          if wl = 0 then none else
          match constOfK (wj / wl) with
          | some mm => if mm = 0 then none else
              some (g, c / ((N : K) * (r.getD j 0 : K) * mm))
          | none => none
        | _, _ => none
    match cand with
    | some gs => acc ++ [gs]
    | none => acc) []

/-- (stage 2) A rational `q` with `y = q`, by `spanQS` over `ℚ·1` (exact). -/
def ratOfK (y : K) : Option ℚ :=
  (spanQS (k := 0) (fun _ : Fin 1 => LvlK.cst 0 (1 : K)) (LvlK.cst 0 y)).map (· 0)

/-- (stage 2, the positivity witness: untrusted search, checked by `posOK`) A `log a` subterm, an
odd `n ∈ {±1, ±3, ±5, ±7}` and `q > 0` with `a`'s constant `= q·bⁿ` and every atom a `posAtom`. -/
def findPosW (sub : List (ExprK K)) (b : K) : Option (ℕ × ℤ × ℚ) :=
  (List.range sub.length).findSome? fun p => match sub[p]? with
    | some (ExprK.log a) =>
      if (flatP a).2.all (fun tk => posAtom sub tk.1) then
        ([1, -1, 3, -3, 5, -5, 7, -7] : List ℤ).findSome? fun n =>
          (ratOfK ((flatP a).1 / b ^ n)).bind fun q =>
            if posWitOK sub b (p, n, q) then some (p, n, q) else none
      else none
    | _ => none

/-- The certificate from a finished pass; the descent is the mirror's tower and top value. -/
def BSt.cert (cf : BCfg K₀ K) (sub : List (ExprK K)) (b : BSt K₀ K) : RepCertC K₀ K :=
  let dsc : Option (DescentC K₀) := do
    let (s0, _, L0) ← b.m0
    let v0 ← s0.get (sub.length - 1)
    let v ← b.s.get (sub.length - 1)
    if h : s0.n = b.s.n then
      if towEq (TowerK.mapF cf.ι (h ▸ s0.T)) b.s.T && LvlK.mapF cf.ι b.s.n (h ▸ v0) == v &&
          L0.map (LedgerE.map cf.ι) == b.L then
        -- (amendment, 2026-11-26) the shifts' witnesses, through the untrusted `back` (checked)
        let shs := b.anns.filterMap fun pa => match pa.2 with | .genL hh => some hh | _ => none
        let ws ← shs.mapM fun hh => match cf.ops.back hh with
          | some h₀ => some (h₀, none)
          | none => (List.range cf.J).findSome? fun i =>
              (cf.ops.back (hh / cf.σ.getD i 1)).map fun h₀ => (h₀, some i)
        -- (stage 2, the lead 2026-11-27) the positivity witnesses (computed, then re-checked by
        -- `posOK`); a descent only when every exact entry has one
        let Lf := setFlags b.L b.anns b.L
        let pw ← (List.range Lf.length).mapM fun i => match Lf[i]? with
          | some (LedgerE.logK _ _ bb false) => findPosW sub bb
          | _ => some (0, 0, 0)
        if posOK sub Lf pw then pure ⟨s0.n, s0.T, v0, setFlags b.L b.anns L0, ws, pw⟩ else none
      else none
    else none
  ⟨b.anns, setFlags b.L b.anns b.L, dsc⟩

/-- The empty state a pass starts from. -/
def BSt.init : BSt K₀ K :=
  ⟨StC.init, [], [], [], [], [], [], some (StC.init, [], []), []⟩

/-- **TB-D5 (v3, H2).** The number of exp/log subterms (each adds at most one ledger entry). -/
def nEL (e : ExprK K₀) : ℕ :=
  (e.subterms.filter fun s => match s with | .exp _ | .log _ => true | _ => false).length

/-- (known debt 27, the restart alternative) The number of exp subterms (each epoch re-bases at
strictly increasing exp positions, TB-S8). -/
def nE (e : ExprK K₀) : ℕ :=
  (e.subterms.filter fun s => match s with | .exp _ => true | _ => false).length

/-- **TB-D5 (v3, H2; known debt 27, the restart alternative). The fuel, computed from the
input:** at most `2·nEL + 1` epochs (tower rescales and splits, each charged once), each with at
most `nE` re-basing restarts (at strictly increasing exp positions, TB-S8) plus its last pass.
TB-S12: sufficient on in-class SF inputs. -/
def fuelOf (e : ExprK K₀) : ℕ := (2 * nEL e + 1) * (nE e + 1)

/-- **TB-D8 (v3, R1).** The shapes of a subterm's value that the SF class tracks: `P` symbol-free;
`S` symbol-free plus a constant; `F` a constant times symbol-free; `C` an `x`-free value with an
exp or log (a symbol source); `T` anything else. -/
inductive SFc where
  | P | S | F | C | T
  deriving DecidableEq

/-- `x` does not occur. -/
def xFreeE : ExprK K₀ → Bool
  | .x => false
  | .cst _ => true
  | .add a b | .mul a b => xFreeE a && xFreeE b
  | .neg a | .inv a | .zpow a _ | .exp a | .log a => xFreeE a

/-- An exp or a log occurs. -/
def hasELE : ExprK K₀ → Bool
  | .x | .cst _ => false
  | .add a b | .mul a b => hasELE a || hasELE b
  | .neg a | .inv a | .zpow a _ => hasELE a
  | .exp _ | .log _ => true

/-- **TB-D8 (v3, R1). The SF shape of each subterm**, computed on the input alone: an abstract
interpretation of where the constant symbols can go. An `x`-free subterm with an exp or log is a
symbol source (`C`); an exp's value is `F` (its argument's constant part becomes a factor); a log's is
`S` (a shift); sums keep `P`/`S`, products keep `P`/`F`, and `S` times an `x`-free **symbol-free**
(`P`) factor stays `S` (v4, re-review H-B: `S × C` is `T`, so `x^{log 3} = exp(log 3 · log x)` and
`exp((x + log 2)·log 3)` are outside: `(p + c)·c′` has the symbol `c′` in its derivative).
The second component: every exp's argument is `P`, `S` or `C` (its derivative is symbol-free) and
every log's argument is `P`, `F` or `C` (its log-derivative is symbol-free). -/
def sfShape : ExprK K₀ → SFc × Bool
  | .x => (.P, true)
  | .cst _ => (.P, true)
  | e@(.add a b) =>
    if xFreeE e then (if hasELE e then .C else .P, true) else
    let (ca, oa) := sfShape a; let (cb, ob) := sfShape b
    (if ca = .P ∧ cb = .P then .P
     else if (ca = .P ∨ ca = .S ∨ ca = .C) ∧ (cb = .P ∨ cb = .S ∨ cb = .C) then .S else .T, oa && ob)
  | e@(.mul a b) =>
    if xFreeE e then (if hasELE e then .C else .P, true) else
    let (ca, oa) := sfShape a; let (cb, ob) := sfShape b
    (if ca = .P ∧ cb = .P then .P
     else if (ca = .P ∨ ca = .F ∨ ca = .C) ∧ (cb = .P ∨ cb = .F ∨ cb = .C) then .F
     else if (ca = .S ∧ cb = .P ∧ xFreeE b) ∨ (cb = .S ∧ ca = .P ∧ xFreeE a) then .S
     else .T, oa && ob)
  | e@(.neg a) =>
    if xFreeE e then (if hasELE e then .C else .P, true) else sfShape a
  | e@(.inv a) =>
    if xFreeE e then (if hasELE e then .C else .P, true) else
    let (ca, oa) := sfShape a
    (if ca = .P then .P else if ca = .F then .F else if ca = .C then .C else .T, oa)
  | e@(.zpow a _) =>
    if xFreeE e then (if hasELE e then .C else .P, true) else
    let (ca, oa) := sfShape a
    (if ca = .P then .P else if ca = .F then .F else if ca = .C then .C else .T, oa)
  | e@(.exp a) =>
    if xFreeE e then (.C, true) else
    let (ca, oa) := sfShape a
    (.F, oa && (ca = .P || ca = .S || ca = .C))
  | e@(.log a) =>
    if xFreeE e then (.C, true) else
    let (ca, oa) := sfShape a
    (.S, oa && (ca = .P || ca = .F || ca = .C))

/-- **TB-D8 (v3, R1; v4). The class: `sfIn`, a decidable subclass of SF**, decided on the input
alone (no run, producer or oracle): no constant symbol can reach a generator's derivation. It is a
strict subclass (re-review M-1): `exp(exp x)`, `log(log x)`, `exp(x + eˣ)` build symbol-free but are
outside it (an exp's value is always `F`, a log's always `S`); widening it is a recorded follow-up.
TB-S8 and TB-S12 assume it; TB-S8a states that the builder's tower is then symbol-free. -/
def sfIn (e₀ : ExprK K₀) : Bool := (sfShape e₀).2

/-- **TB-D5 (v5, re-review of v4 H-1). One pass of pass 1 and its restart decision**: the outcome
(`inl`: finished or refused), or a restart (`inr`) with the new choices (TB-S12's measure `charged`
grows, `passes` counts), whether it was a tower restart, and the state reached. -/
def loopStep (cf : BCfg K₀ K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀)) (rn : BRun K)
    (tw : Bool) : (BR K₀ K × BRun K × Bool) ⊕ (BRun K × Bool × BSt K₀ K) :=
  -- (stage 2, the lead 2026-11-27, option 2) a restart must charge a nonempty list of pairs, new
  -- and pairwise distinct; otherwise the run refuses `outOfScope "repeat"` (TB-S12a by
  -- construction; on in-class inputs TB-S8 shows it never happens)
  let fresh (new : List (ℕ × ℕ)) : Bool :=
    !new.isEmpty && new.all (fun kp => !rn.charged.contains kp) && decide new.Nodup
  match bpass cf rn sub sub0 [] [] (some []) with
  | .rescale upd p b =>
    if !fresh [(0, p)] then .inl (.fail (.outOfScope "repeat") b, rn, tw) else
    let sc := mergeScale (rn.scale, rn.lc) upd
    let rn' : BRun K := { rn with scale := sc.1, lc := sc.2 }
    -- (known debt 27, the restart alternative) a new epoch: the re-basing charges are cleared
    let rn'' : BRun K := { rn' with charged := (rn.charged.filter (·.1 ≠ 1)) ++ [(0, p)] }
    .inr ({ rn'' with passes := rn.passes + 1 }, true, b)
  | .rescaleS ps b =>
    if !fresh (ps.map ((2, ·))) then .inl (.fail (.outOfScope "repeat") b, rn, tw) else
    let rn' : BRun K := { rn with splitAt := rn.splitAt ++ ps }
    let rn'' : BRun K := { rn' with charged := (rn.charged.filter (·.1 ≠ 1)) ++ ps.map ((2, ·)) }
    .inr ({ rn'' with passes := rn.passes + 1 }, tw, b)
  | .rescaleE upd p b =>
    if !fresh [(1, p)] then .inl (.fail (.outOfScope "repeat") b, rn, tw) else
    let rn' : BRun K := { rn with ediv := mergeE rn.ediv upd }
    let rn'' : BRun K := { rn' with charged := rn.charged ++ [(1, p)] }
    .inr ({ rn'' with passes := rn.passes + 1 }, tw, b)
  | r => .inl (r, rn, tw)

/-- **TB-D5 (v4).** Pass 1 with its restarts (tower rescale/rebase; splits; the exp constants'
basis), at most `fuel` passes. Returns the outcome (a refusal carries the last state reached: the
trace is total), the choices (with TB-S12's measure `charged` and the passes used), and whether a
tower restart happened. Fuel exhaustion refuses `outOfScope` (v3, decision 3). (v4, re-review H-A)
No cap on the exp constants' exponent: their powers are computed by repeated squaring
(`npowB`, `zpowB`), and the number of re-basings is bounded by the fuel. -/
def loopA (cf : BCfg K₀ K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀)) :
    ℕ → BRun K → Bool → BSt K₀ K → BR K₀ K × BRun K × Bool
  | 0, rn, tw, last => (.fail (.outOfScope "fuel") last, rn, tw)
  | fuel + 1, rn, tw, _ =>
    match loopStep cf sub sub0 rn tw with
    | .inl r => r
    | .inr (rn', tw', b) => loopA cf sub sub0 fuel rn' tw' b

/-- **(v5, re-review of v4 H-1)** The choices pass 1 reaches from `{}` by restarts (`loopStep`'s
`inr` steps). TB-S12a is stated on them. -/
inductive Reached (cf : BCfg K₀ K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀)) : BRun K → Prop
  | init : Reached cf sub sub0 {}
  | step {rn rn' : BRun K} {tw tw' : Bool} {b : BSt K₀ K} : Reached cf sub sub0 rn →
      loopStep cf sub sub0 rn tw = .inr (rn', tw', b) → Reached cf sub sub0 rn'

/-- **(ADR 0063 step 2)** The state a pass outcome carries (every outcome carries one: the trace is
total). Equal to `Sup.BR.st`; stated here so that `Interface.lean` can use it. -/
def BR.st : BR K₀ K → BSt K₀ K
  | .go b | .fail _ b | .rescale _ _ b | .rescaleE _ _ b | .rescaleS _ b => b

/-- **(stage 2, the lead 2026-11-27) The fallback.** The first candidate that passes `repOfC`, with
the number of candidates skipped (`i` counts from the call); `internal` only if every candidate
fails, with the first failure's reason. -/
def pickC (cf : BCfg K₀ K) (e₀ : ExprK K₀) :
    List (RepCertC K₀ K) → ℕ → Option String → Except RefuseC (RepCertC K₀ K) × ℕ
  | [], i, m => (.error (.internal s!"checker: {m.getD ""}"), i)
  | c :: cs, i, m =>
    match repOfC cf.ι cf.J cf.σ (e₀.mapC cf.ι) c with
    | .ok _ => (.ok c, i)
    | .error m' => pickC cf e₀ cs (i + 1) (m <|> some m')

open CompPoly CPolynomial in
/-- Every coefficient in `K` of a level element (numerators and denominators, through the levels). -/
def coeffsF : (n : ℕ) → LvlK K n → List K
  | 0, v => (List.range (v.1.num.natDegree + 1)).map v.1.num.coeff ++
      (List.range (v.1.den.natDegree + 1)).map v.1.den.coeff
  | n + 1, v => ((List.range (v.1.num.natDegree + 1)).map v.1.num.coeff ++
      (List.range (v.1.den.natDegree + 1)).map v.1.den.coeff).flatMap (coeffsF n)

/-- **(v2, measurement)** A computable reading of SF on a trace: every coefficient of every `wⱼ` has
a checked preimage under `ι` (`back`). The reach measurement compares it with `sfIn`. -/
def sfB (cf : BCfg K₀ K) (b : BSt K₀ K) : Bool :=
  (List.finRange b.s.n).all fun j => (coeffsF b.s.n (b.s.T.w j)).all fun c => (cf.ops.back c).isSome

/-- **ADR 0063 S2-D4 (v3, the lead 2026-12-10, options (A) and (A′)). The loop of `noLedgerB`**:
pass 1's restart chain from the given choices for at most the given number of passes; every pass must
end with an empty ledger and no witness generator among its annotations; `false` if the chain does
not end within the bound. -/
def noLedgerGo (cf : BCfg K₀ K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀)) :
    ℕ → BRun K → Bool → Bool
  | 0, _, _ => false
  | f + 1, rn, tw =>
    (let b := match bpass cf rn sub sub0 [] [] (some []) with
      | .go b | .fail _ b | .rescale _ _ b | .rescaleE _ _ b | .rescaleS _ b => b
     b.L.isEmpty && !(b.anns.any fun pa => match pa.2 with | .genW .. => true | _ => false)) &&
    (match loopStep cf sub sub0 rn tw with
      | .inl _ => true
      | .inr (rn', tw', _) => noLedgerGo cf sub sub0 f rn' tw')

/-- **ADR 0063 S2-D4 (v3). A computable sufficient check that pass 1 introduces no constant symbol
and no witness generator**: every pass of pass 1, from `{}` and every restart, ends with an empty
ledger (so no symbol occurs in any value) and pushes no witness generator, within `fuelOf e₀ + 1`
passes. Untrusted helper; its spec is what counts. -/
def noLedgerB (cf : BCfg K₀ K) (e₀ : ExprK K₀) : Bool :=
  noLedgerGo cf (e₀.mapC cf.ι).subterms e₀.subterms (fuelOf e₀ + 1) {} false

/-- **ADR 0063 S4-D2c (signed off 2026-12-11). The loop of `noWitB`**: `noLedgerGo` without the
empty-ledger test. -/
def noWitGo (cf : BCfg K₀ K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀)) :
    ℕ → BRun K → Bool → Bool
  | 0, _, _ => false
  | f + 1, rn, tw =>
    (let b := match bpass cf rn sub sub0 [] [] (some []) with
      | .go b | .fail _ b | .rescale _ _ b | .rescaleE _ _ b | .rescaleS _ b => b
     !(b.anns.any fun pa => match pa.2 with | .genW .. => true | _ => false)) &&
    (match loopStep cf sub sub0 rn tw with
      | .inl _ => true
      | .inr (rn', tw', _) => noWitGo cf sub sub0 f rn' tw')

/-- **ADR 0063 S4-D2c (signed off 2026-12-11). A computable sufficient check that pass 1 pushes no
witness generator**, within `fuelOf e₀ + 1` passes. Untrusted helper; its spec (S4-S7) is what
counts. -/
def noWitB (cf : BCfg K₀ K) (e₀ : ExprK K₀) : Bool :=
  noWitGo cf (e₀.mapC cf.ι).subterms e₀.subterms (fuelOf e₀ + 1) {} false

/-- **TB-D5 (v3). The builder with its trace.** Pass 1 with its restarts (`fuelOf e₀` passes); if
it met log constants, pass 2 with the shifts that absorb them (pass 1's ledger kept); pass 2's
certificate when its mirror gives a descent, else pass 1's; the result re-checked by `repOfC`, with
(stage 2) the fallback `pickC` (pass 2's, then pass 1's, then pass 1's without its descent; the
third component counts the candidates skipped). The trace is pass 1's last state (finished, refused or out of fuel): total
(v3, H2). It is a measurement output only: no statement reads it (v3: SF is `sfIn`, on the input). -/
def buildCT (cf : BCfg K₀ K) (e₀ : ExprK K₀) :
    Except RefuseC (RepCertC K₀ K) × BSt K₀ K × ℕ :=
  let sub0 := e₀.subterms
  let sub := (e₀.mapC cf.ι).subterms
  -- (stage 2, the lead 2026-11-27) the candidates are re-checked in order and the first that
  -- passes `repOfC` is returned, with the number of candidates skipped (`0`: no fallback); the
  -- refusal is `internal` only if every candidate fails (its reason is the first candidate's)
  let pick (cs : List (RepCertC K₀ K)) := pickC cf e₀ cs 0 none
  match loopA cf sub sub0 (fuelOf e₀) {} false BSt.init with
  | (.fail w b, _, _) =>
    -- (v5, review of v4 L-2) `rootOverLog` is claimed only on `sfIn` inputs; (ADR 0063 S4-D7, the
    -- lead's decision 3, keyed on `noWitB`; step 2's guard was keyed on `noLedgerB`) or on runs whose
    -- pass 1 pushes no witness generator; otherwise `outOfScope` (the `notFree` ADR's N4).
    -- (stage 2b, the lead 2026-11-28, option (A′)) a formal-zero refusal (`undefined`) after a
    -- witness generator answers `outOfScope`, claiming nothing, on every input (decided by the run,
    -- like `"repeat"`: TB-S8 shows it never happens on in-class inputs)
    (.error (if w = .rootOverLog ∧ sfIn e₀ = false ∧ noWitB cf e₀ = false then
        .outOfScope "witness generator in pass 1"
      else if w = .undefined ∧
        b.anns.any (fun pa => match pa.2 with | .genW .. => true | _ => false) then
        .outOfScope "undefined after a witness generator"
      else w), b, 0)
  | (.rescale _ _ b, _, _) | (.rescaleE _ _ b, _, _) | (.rescaleS _ b, _, _) =>
    (.error (.internal "rescale"), b, 0)
  | (.go b1, rn, _) =>
    let c1 := b1.cert cf sub
    let c1' : RepCertC K₀ K := { c1 with descent := none }
    -- (known debt 27, option (S), signed off 2026-12-09) pass 2 runs uncharged: neither guard fires
    -- there; a re-basing request is not `.go`, so the certificate falls back to pass 1's
    let r := if b1.ev = [] then pick [c1, c1'] else
      match bpass cf { rn with shift := shiftsOf cf b1, charged := [] } sub sub0 b1.L b1.epos
          (b1.m0.map (·.2.2)) with
      | .go b2 =>
        let c2 := b2.cert cf sub
        -- (ADR 0063 D1(a), the lead 2026-12-11) pass 2's certificate only when it carries no
        -- witness generator, else pass 1's
        if c2.descent.isSome && !(c2.visit.any fun pa => match pa.2 with | .genW .. => true | _ => false)
        then pick [c2, c1, c1'] else pick [c1, c1']
      | _ => pick [c1, c1']
    (r.1, b1, r.2)

/-- **TB-D5 (v2). The builder.** -/
def buildC (cf : BCfg K₀ K) (e₀ : ExprK K₀) : Except RefuseC (RepCertC K₀ K) := (buildCT cf e₀).1

/-- **(v4, re-review L-1; measurement)** The passes pass 1 used, and TB-S12's measure. -/
def passesC (cf : BCfg K₀ K) (e₀ : ExprK K₀) : ℕ × ℕ :=
  let rn := (loopA cf (e₀.mapC cf.ι).subterms e₀.subterms (fuelOf e₀) {} false BSt.init).2.1
  (rn.passes, rn.charged.length)

/-- **TB-D5 (v3). The trace** (total; a measurement output). -/
def traceC (cf : BCfg K₀ K) (e₀ : ExprK K₀) : BSt K₀ K := (buildCT cf e₀).2.1

/-- (stage 2) The candidates skipped by the fallback (`0`: none; a measurement output). -/
def fallbackC (cf : BCfg K₀ K) (e₀ : ExprK K₀) : ℕ := (buildCT cf e₀).2.2

/-- **TB-D5 (v2). The ledger-freedom check** (decision: symbols avoid every known relation): the log
entries' arguments are certified independent one by one (`logIndep`), and the exponents (the exp
entries' `a`, the log entries' `c·σᵢ`) are `ℚ`-independent (`spanQS`, exact). -/
def ledgerFreeB (cf : BCfg K₀ K) (L : List (LedgerE K)) : Bool :=
  let bs := L.filterMap fun e => match e with | .logK _ _ bb _ => some bb | _ => none
  let as := L.map (·.a cf.σ)
  (List.range bs.length).all (fun i => cf.ops.logIndep (bs.take i) (bs.getD i 0)) &&
    (List.range as.length).all fun i =>
      let pre := as.take i
      (spanQS (k := 0) (fun j : Fin pre.length => LvlK.cst 0 (pre.get j))
        (LvlK.cst 0 (as.getD i 0))).isNone

end Builder

end Risch.TB
