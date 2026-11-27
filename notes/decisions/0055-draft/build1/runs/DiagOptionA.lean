import Risch.TB.Interface

/-! # ADR 0055 (draft v5): tests, review prefix (Appendix B) -/

namespace Risch.TB.Tests

open Risch Risch.TB Risch.FF Risch.M2I Risch.S2 Risch.PF

/-- **(v3, H4)** The compiled representative, outside `Risch/` (the tests' own; the statements hold
for every representative). -/
instance {n : ℕ} : Inhabited (FQpair n) := ⟨FQpair.zero⟩
unsafe def repTU {n : ℕ} (x : FQ n) : FQpair n := Quot.unquot x
@[implemented_by repTU] opaque repTO {n : ℕ} (x : FQ n) : FQpair n
def repT : FQRep := fun x => repTO x

abbrev K0 := FQ 0
/-- The checker-level tests use eight symbols (`cfFQ 0 8`); the builder-level guards use the
interface `buildFQ` (one symbol per exp/log subterm, decision 1). -/
abbrev K1 := FQ (0 + 8)
def cf : BCfg K0 K1 := cfFQ repT 0 8
def ι : K0 → K1 := cf.ι
def σ : List K1 := cf.σ
abbrev E := ExprK K0
def X : E := .x
/-- The parameter `n` (`c₀`). -/
def pn : E := .cst (FQ.fvar 0 0)
def q (r : ℚ) : E := .cst (r : K0)
/-- `a^b` as the front end encodes it, `exp(b·log a)`. -/
def pw (a b : E) : E := .exp (.mul b (.log a))

def refuseS : RefuseC → String
  | .undefined => "undefined" | .rootOverLog => "rootOverLog"
  | .outOfScope m => s!"outOfScope {m}" | .internal m => s!"internal {m}"

/-- The interface's outcome (`buildFQ`), re-checked: `abs` (a descent), `gen` (none), with the
tower height and the ledger's length. -/
def report (e : E) : String :=
  match buildFQ repT 0 e with
  | .error w => refuseS w
  | .ok c =>
    match repOfC (cfFQ repT 0 (nEL e)).ι (nEL e) (cfFQ repT 0 (nEL e)).σ (e.mapC (cfFQ repT 0 (nEL e)).ι) c with
    | .error m => s!"rejected: {m}"
    | .ok o => s!"{if o.descent.isSome then "abs" else "gen"} n={o.n} L={o.ledger.length}"

/-- The ledger-freedom check on the interface's certificate. -/
def freeOf (e : E) : Option Bool :=
  match buildFQ repT 0 e with
  | .ok c => some (ledgerFreeB (cfFQ repT 0 (nEL e)) c.ledger)
  | .error _ => none

/-- Whether the interface's certificate has a witness generator. -/
def hasWOf (e : E) : Option Bool :=
  match buildFQ repT 0 e with
  | .ok c => some c.hasW
  | .error _ => none

/-- The checker on a given certificate (eight symbols): `ok`, or the reason. -/
def chk (e : E) (c : RepCertC K0 K1) : String :=
  match repOfC ι 8 σ (e.mapC ι) c with
  | .error m => m
  | .ok o => s!"ok {o.descent.isSome}"

def certOf (e : E) : Option (RepCertC K0 K1) := (buildC cf e).toOption

def EP (ps : List ℚ) : E := (ps.map fun p => (.exp (q (1 / p)) : E)).foldl .add (q 0)
def sfBOf (e : E) : Bool := sfB (cfFQ repT 0 (nEL e)) (traceC (cfFQ repT 0 (nEL e)) e)
def symInW (e : E) : Bool :=
  let c := cfFQ repT 0 (nEL e)
  match buildFQ repT 0 e with
  | .error _ => false
  | .ok ct => match repOfC c.ι (nEL e) c.σ (e.mapC c.ι) ct with
    | .error _ => false
    | .ok o => (List.finRange o.n).any fun j =>
        (coeffsF o.n (o.T.w j)).any fun co => c.σ.any fun s => decide (co = s)
/-- The run's charged list and passes. -/
def chargedOf (e : E) : List (ℕ × ℕ) × ℕ :=
  let c := cfFQ repT 0 (nEL e)
  let rn := (loopA c (e.mapC c.ι).subterms e.subterms (fuelOf e) {} false BSt.init).2.1
  (rn.charged, rn.passes)
def L2 : E := .log (q 2)
def L3 : E := .log (q 3)
def E1 : E := .exp (q 1)
def base : List E := [X, .mul X X, .add X (q 1)]
def csts : List E := [q 2, q (1/2), pn, L2, L3, E1]
def inner : List E := base ++ base.map .log ++ base.map .exp
def forms (a : E) : List E :=
  [a] ++ csts.map (.add a) ++ csts.map (.mul a) ++ [.mul (.add a L2) L3, .mul a a, .mul (.mul a (q (1/2))) L2]
def lvl1 : List E := inner.flatMap forms
def cands1 : List E := lvl1.flatMap fun a => [.exp a, .log a]
def cands2 : List E := (cands1.filter (fun e => sfIn e)).flatMap fun t =>
  [.add t (.exp X), .add (.log X) t, .mul t (.log X), .exp (.add t (q (1/2))), .exp (.mul t L3), .log (.mul t L2), .exp (.mul (q (1/2)) t)]
def allC : List E := cands1 ++ cands2

def C1 : E := .mul (pw X pn) (.log (.mul (q 2) (pw X pn)))
def C3 : E := .mul (.exp (.mul (q 2) X)) (.exp X)
def CE2 : E := .exp (.mul (q (1/2)) (.log (.zpow X 2)))

def logTo (f s : String) : IO Unit := do
  let h ← IO.FS.Handle.mk s!"/home/claude/scratch/adr55/amend/fam/logs/{f}.log" .append
  h.putStrLn s; h.flush

/-- Ledger usage of the builder's certificate: unused log entries, unused entries, and whether
every ledger datum lifts from K₀. -/
def usage (e : E) : String :=
  let cf := cfFQ repT 0 (nEL e)
  match buildFQ repT 0 e with
  | .error _ => "-"
  | .ok c =>
    let used (i : ℕ) : Bool := c.visit.any fun pa => match pa.2 with
      | .genE _ _ _ m | .rwE _ m | .rwL _ _ m => m.getD i 0 != 0 | _ => false
    let idx := List.range c.ledger.length
    let unusedLog := idx.filter fun i => !(used i) && (match c.ledger.getD i (.expK 0 0) with | .logK .. => true | _ => false)
    let unused := idx.filter fun i => !(used i)
    let data : List (FQ (0 + nEL e)) := c.ledger.flatMap fun ent => match ent with
      | .logK _ cc bb => [cc, bb] | .expK _ a => [a]
    let free := data.all fun d => (cf.ops.back d).isSome
    let isLog (i : ℕ) : Bool := match c.ledger.getD i (.expK 0 0) with | .logK .. => true | _ => false
    let logIdx := idx.filter isLog
    let isoOK (i : ℕ) : Bool := c.visit.any fun pa => match pa.2 with
      | .rwL _ _ m => (m.getD i 0 == 1 || m.getD i 0 == -1) && logIdx.all fun j => j == i || m.getD j 0 == 0
      | _ => false
    let shs := c.visit.filterMap fun pa => match pa.2 with | .genL h => some h | _ => none
    let shOK (h : FQ (0 + nEL e)) : Bool := h == 0 || (cf.ops.back h).isSome ||
      (List.range cf.J).any fun i => (cf.ops.back (h / cf.σ.getD i 1)).isSome
    s!"descent={c.descent.isSome} ledger={c.ledger.length} unusedLog={unusedLog} unused={unused} symFree={free} noIsoLog={logIdx.filter fun i => !(isoOK i)} badShifts={(shs.filter fun h => !(shOK h)).length} shifts={shs.length}"
def hl (r : ℚ) (a : E) : E := .mul (q r) a
def atoms : List E :=
  [ .exp (q (1/2)), .exp (q (1/3)), .exp (q (1/4)), .exp (q (1/6)),
    .exp (hl (1/2) L2), .exp (hl (1/3) L2), .exp (hl (1/4) L2), .exp (hl (1/6) L2),
    .exp (.add (q (1/2)) (hl (1/3) L2)), .exp (.add (hl (1/2) L3) (hl (1/2) L2)),
    .exp (hl (1/2) X), .exp (hl (1/3) X), .exp X, .exp (.add X (hl (1/2) L2)),
    .exp (.add (hl (1/2) X) (hl (1/3) L2)), .exp (.add (hl (1/2) X) (q (1/3))) ]
def pairs : List E := atoms.flatMap fun a => (atoms.filter (· != a)).map fun b => .add a b
def triples : List E := (atoms.zipIdx.flatMap fun (a, i) => atoms.zipIdx.flatMap fun (b, j) =>
  atoms.zipIdx.filterMap fun (c, l) =>
    if i != j && j != l && i != l && (i * 7 + j * 3 + l) % 5 == 0 then some (.add (.add a b) c) else none)
def famF : List E := pairs ++ triples


def annS : AnnC (FQ (0 + 8)) → String
  | .plain => "plain" | .genL _ => "genL" | .genE d c _ m => s!"genE d={d} c={c} m={m}"
  | .rwE k m => s!"rwE k={k} m={m}" | .rwL N k m => s!"rwL N={N} k={k} m={m}" | .genW .. => "genW"
def showC (e : E) : String :=
  match buildFQ repT 0 e with
  | .error _ => "-"
  | .ok c =>
    let ann : List String := c.visit.map fun pa => match pa.2 with
      | .plain => "plain" | .genL _ => "genL" | .genE d cc _ m => s!"genE d={d} c={cc} m={m}"
      | .rwE k m => s!"rwE k={k} m={m}" | .rwL N k m => s!"rwL N={N} k={k} m={m}" | .genW .. => "genW"
    let led : List String := c.ledger.map fun ent => match ent with
      | .logK i _ _ => s!"logK {i}" | .expK i _ => s!"expK {i}"
    s!"ledger={led} visits={ann}"
#eval (do
  for j in [138, 168, 870] do
    let some e := allC[j]? | pure ()
    let r := match buildFQ repT 0 e with
      | .error (.internal m) => s!"internal {m}"
      | .error _ => "refused"
      | .ok c => s!"ok descent={c.descent.isSome} {showC e}"
    IO.println s!"{j}: {r}"
  : IO Unit)
end Risch.TB.Tests
