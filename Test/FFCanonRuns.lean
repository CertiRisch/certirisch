import Risch.S2b.CanonRun
import Risch.S2b.IntegrateESound
import Risch.S2b.E2.DynOrcSound
import Risch.Roots.FQ.Roots

/-!
# ADR 0051 route A (A2): test plan (a) and (c) on whole runs

Every check throws when it fails, so a failed check fails the file.

* **(a1) `runE` through the builder and the freedom check** (logs of constants, ADR 0055's `gE`,
  `gF`). The representative is split by read site: the root finder's, `ptDyn`'s, the rest (the
  builder, `cfFQ`, `ledgerFreeB`). For each input: `rep` is read; the answer is the same with
  `repT` (`Quot.unquot`) and `repCanon`; the zero representative changes it.
  * `ptDyn` reads nothing on any of them: `ledgerFreeB` certifies first.
  * The finder reads `rep` 4 times on `e^{x log 2}·e^{x log 3}`, without deciding the answer (the
    zero representative for the finder alone leaves it unchanged).
* **(a4) `ptDyn` and `ledgerFreeAt`, called directly** on the real builder's ledger for `gE`, `gF`
  (no `runE` input was found to reach them; the lead's decision, 2026-12-08).
* **(a2) the relation route:** `integrateE` with S2bC2's test proposer `relS` (`runE`'s `relDyn`
  proposes nothing; the lead's Q1).
* **(a3) the root finder:** whole `rootFinderFQ` runs (the lead's Q3), ADR 0059's inputs.
* **(c) the fallback for every read:** `runE` with `canonWith (fun _ => none)` as the
  representative, on inputs whose reads are rational constants.
-/

set_option autoImplicit false

namespace Test.FFCanonRuns

open CompPoly Risch Risch.S2 Risch.Run Risch.FF Risch.PF Risch.TB Risch.M2I Risch.S2b Risch.Roots

instance {n : ℕ} : Inhabited (FQpair n) := ⟨FQpair.zero⟩
unsafe def repTU {n : ℕ} (x : FQ n) : FQpair n := Quot.unquot x
@[implemented_by repTU] opaque repTO {n : ℕ} (x : FQ n) : FQpair n
/-- ADR 0055's test representative (`Quot.unquot`). -/
def repT : FQRep := fun x => repTO x
/-- A representative that ignores its argument: an answer that changes under it reads `rep`. -/
def repZ : FQRep := fun _ => FQpair.zero
def repC : FQRep := fun x => repCanon x
/-- The fallback for every read: `canonWith` with no fast producer (A2-S6: the same function). -/
def repF : FQRep := fun {k} => Quotient.lift (canonWith (k := k) (fun _ => none))
  (fun a b h => (canonWith_eq _ canonFast a).trans
    ((canon_respects h).trans (canonWith_eq _ _ b).symm))

unsafe def repCountU (r : IO.Ref ℕ) (base : FQRep) {n : ℕ} (x : FQ n) : FQpair n :=
  unsafeBaseIO (do r.modify (· + 1); pure (base x))
@[implemented_by repCountU] opaque repCountO (r : IO.Ref ℕ) (base : FQRep) {n : ℕ} (x : FQ n) :
  FQpair n
/-- `base`, counting its calls in `r`. -/
def repCount (r : IO.Ref ℕ) (base : FQRep) : FQRep := fun x => repCountO r base x

def expect (what : String) (b : Bool) : IO Unit :=
  unless b do throw (IO.userError s!"FAILED: {what}")

abbrev E := ExprK (FQ 0)

def kd {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n}
    {f : LvlK K₀ n} : RischResultK T f → String
  | .integral .. => "integral" | .notElementary => "notElementary" | .unknown => "unknown"
  | .invalidTower _ => "invalidTower"

def kindR {rep : FQRep} {e₀ : E} : ResultE (k := 0) rep e₀ → String
  | .viaP _ _ _ r => s!"viaP {kd r}" | .ranAbs _ _ _ _ _ _ r => s!"abs {kd r}"
  | .ranGen _ _ _ _ r => s!"gen {kd r}" | .ranAbsW .. => "absW" | .ranGenW .. => "genW"
  | .ranRel _ _ _ _ _ _ parts =>
    if parts.all (fun pr => match pr.2 with | .integral .. => true | _ => false) then "rel integral"
    else if parts.any (fun pr => match pr.2 with | .notElementary => true | _ => false) then
      "rel notElementary" else "rel other"
  | .refused (.builder _) => "refused builder" | .refused (.unchecked _) => "refused unchecked"
  | .refused .notFree => "refused notFree" | .refused .undecided => "refused undecided"

/-- `runE` itself. -/
def runR (rep : FQRep) (e : E) : String := kindR (runE (towerBuilderFQ 0) rep true e)

/-- `runE`'s body with one representative per read site: the finder's, `ptDyn`'s, the rest. -/
def runSplit (rF rP rB : FQRep) (e : E) : String :=
  kindR (integrateE (fun m => E1b.RunParamsE.dyn (rootFinderFQ (k := m) rF)) relDyn zrDyn
    (fun _ => ptDyn rP) true (towerBuilderFQ 0) rB e)

-- control: with one representative at every site, the split run is `runE`
example (rep : FQRep) (e : E) : runSplit rep rep rep e = runR rep e := rfl

def q (r : ℚ) : E := .cst (r : FQ 0)
def X : E := .x
def e0 : E := .exp (q 1)
def lg : E → E := .log
def ex : E → E := .exp
def ex2 : E := .exp (.mul X X)
def c0 : E := .cst (FQ.fvar 0 0)
def prodT (k : ℚ) : E := (([-4, -3, -2, -1, 0, 1, 2, 3, 4, 7] : List ℚ).foldl
  (fun acc t => .mul acc (.add c0 (q (-t)))) (q 1)).add (q k)
/-- ADR 0055's `gE`, `gF` (the fuel-64 gap; `Test/Adr55Build1.lean`). -/
def gE : E := .mul (.mul (.log (q 2)) (.log (prodT 1))) ex2
def gF : E := .mul (.mul (.mul (.log (q 2)) (.log (prodT 2))) (.log (.mul (q 2) (prodT 2)))) ex2

/-! ## (a1) `runE`: the builder and the freedom check -/

/-- The checks of (a1); returns the reads (finder, `ptDyn`, rest). -/
def caseA1 (l : String) (e : E) (want : String) : IO (ℕ × ℕ × ℕ) := do
  let a ← IO.mkRef 0; let b ← IO.mkRef 0; let c ← IO.mkRef 0
  let s ← IO.lazyPure fun _ => runSplit (repCount a repC) (repCount b repC) (repCount c repC) e
  let (na, nb, nc) := (← a.get, ← b.get, ← c.get)
  expect s!"{l}: answer {s}" (s == want)
  expect s!"{l}: rep is read" (na + nb + nc > 0)
  expect s!"{l}: repT agrees" (runR repT e == want)
  expect s!"{l}: the zero representative changes the answer" (runR repZ e != want)
  IO.println s!"{l}: {s}; reads: finder {na}, ptDyn {nb}, rest {nc}"
  return (na, nb, nc)

#eval show IO Unit from do
  let r ← caseA1 "log 2·e^x" (.mul (lg (q 2)) (ex X)) "gen integral"
  expect "log 2·e^x: 9 reads, none by ptDyn or the finder" (r == (0, 0, 9))
  let r ← caseA1 "e^(x log 2)" (ex (.mul X (lg (q 2)))) "gen integral"
  expect "e^(x log 2): reads" (r.2.1 == 0)
  let r ← caseA1 "e^(x log 2)·e^(x log 3)"
    (.mul (ex (.mul X (lg (q 2)))) (ex (.mul X (lg (q 3))))) "gen integral"
  expect "e^(x log 2)·e^(x log 3): the finder reads rep" (r.1 > 0 && r.2.1 == 0)
  let r ← caseA1 "e^(x log(1+e))" (ex (.mul X (lg (.add (q 1) e0)))) "gen integral"
  expect "e^(x log(1+e)): reads" (r.2.1 == 0)
  let r ← caseA1 "e^(x log 2)·e^(x log 4)"
    (.mul (ex (.mul X (lg (q 2)))) (ex (.mul X (lg (q 4))))) "gen integral"
  expect "e^(x log 2)·e^(x log 4): reads" (r.2.1 == 0)
  let r ← caseA1 "gE" gE "gen notElementary"
  expect "gE: ptDyn reads nothing" (r.2.1 == 0)
  let r ← caseA1 "gF" gF "gen notElementary"
  expect "gF: ptDyn reads nothing" (r.2.1 == 0)

-- the finder's reads on `e^(x log 2)·e^(x log 3)` do not decide its answer
#eval show IO Unit from do
  let e : E := .mul (ex (.mul X (lg (q 2)))) (ex (.mul X (lg (q 3))))
  expect "finder-only zero representative" (runSplit repZ repC repC e == "gen integral")

/-! ## (a4) `ptDyn` and `ledgerFreeAt`, called directly (the lead, 2026-12-08)

No `runE` input was found to reach `ptDyn` (ADR: the observation); `freeE`'s first half uses
`cfFQ`'s own point search whatever the builder, so a test builder cannot route a run there. So
`ptDyn` and `ledgerFreeAt` (`freeE`'s second half) are called directly on the real builder's ledger
for `gE` and `gF`: `rep` is read, the proposed points and the verdict are the same under `repT` and
`repCanon`, and the zero representative changes them. -/

/-- The points' values on the first four variables (a point is a function `ℕ → ℚ`). -/
def ptVals (pts : List (ℕ → ℚ)) : List (List ℚ) := pts.map fun pt => (List.range 4).map pt

def casePt (l : String) (e : E) : IO Unit := do
  match (towerBuilderFQ 0).build repC e with
  | .error _ => expect s!"{l}: the builder answers" false
  | .ok c =>
    let bs := logBs c.ledger
    let r ← IO.mkRef 0
    let pC ← IO.lazyPure fun _ => ptDyn (repCount r repC) bs
    let n ← r.get
    let vC := ptVals pC
    let fC := ledgerFreeAt repC 0 (nEL e) pC c.ledger
    expect s!"{l}: ptDyn reads rep" (n > 0)
    expect s!"{l}: ptDyn proposes points" (!pC.isEmpty)
    expect s!"{l}: the points certify the ledger free" fC
    expect s!"{l}: repT gives the same points" (ptVals (ptDyn repT bs) == vC)
    expect s!"{l}: repT gives the same verdict"
      (ledgerFreeAt repT 0 (nEL e) (ptDyn repT bs) c.ledger == fC)
    expect s!"{l}: the zero representative changes the points" (ptVals (ptDyn repZ bs) != vC)
    expect s!"{l}: the zero representative changes the verdict"
      (ledgerFreeAt repZ 0 (nEL e) (ptDyn repZ bs) c.ledger != fC)
    IO.println s!"{l}: ptDyn {pC.length} points {vC}; reads {n}; ledgerFreeAt {fC}"

#eval show IO Unit from do
  casePt "gE" gE
  casePt "gF" gF

/-! ## (a2) The relation route: `integrateE` with `relS` -/

/-- S2bC1/C2's stub radical proposer `relS` (ADR 0064 N1), copied from `Test/S2bC2.lean`. -/
def relS : RelProp := fun {m n} σ Lg top =>
  (List.range Lg.length).flatMap fun jj => (List.range Lg.length).flatMap fun ii =>
    match (Lg[jj]? : Option (LedgerE (FQ m))), (Lg[ii]? : Option (LedgerE (FQ m))) with
    | some (LedgerE.expK j aj), some (LedgerE.logK i ci bi false) =>
      if j = i then [] else
      match spanToRat (aj / (LedgerE.logK i ci bi false).a σ) with
      | some r =>
        if 2 ≤ r.den then
          let d := r.den
          let g : RadGen := ⟨(List.range Lg.length).map (fun l => if l = jj then 1 else 0), d,
            (List.range Lg.length).map fun l => if l = ii then r.num else 0⟩
          let rc : RadCert := ⟨[g], [⟨j, [1], List.replicate Lg.length 0⟩]⟩
          let σj := σ.getD j 0
          let w := freeMono σ Lg g.ns
          ((⟨List.replicate d 0, [top / LvlK.cst n (σj ^ d - w)], [0], 1, [0], [0]⟩ : SplitCertR m n) ::
            (List.range d).map (fun i => (⟨(List.range d).map fun l =>
              if l = i then top / LvlK.cst n (σj ^ i) else 0, [0], [0], 1, [0], [0]⟩ : SplitCertR m n)))
          |>.map fun sp => (rc, sp)
        else []
      | none => []
    | _, _ => []

def runRel (rF rB : FQRep) (e : E) : String :=
  kindR (integrateE (fun m => E1b.RunParamsE.dyn (rootFinderFQ (k := m) rF)) relS zrNone ptNone
    true (towerBuilderFQ 0) rB e)

def s2 : E := .exp (.mul (q (1/2)) (.log (q 2)))
def s23 : E := .exp (.mul (q (2/3)) (.log (q 2)))
/-- S2bC2's `eZ` (`0`), `e₄` (`0`), `eS` (`√2·e^{x²}`). -/
def eZ : E := .add (.mul (.mul s2 s2) ex2) (.neg (.mul (q 2) ex2))
def e4 : E := .add (.mul (.mul s23 (.mul s23 s23)) ex2) (.neg (.mul (q 4) ex2))
def eS : E := .mul s2 ex2

#eval show IO Unit from do
  for (l, e, want) in [("eZ", eZ, "rel integral"), ("e4", e4, "rel integral"),
      ("eS", eS, "rel notElementary")] do
    let a ← IO.mkRef 0; let c ← IO.mkRef 0
    let s ← IO.lazyPure fun _ => runRel (repCount a repC) (repCount c repC) e
    let (na, nc) := (← a.get, ← c.get)
    expect s!"{l}: answer {s}" (s == want)
    expect s!"{l}: rep is read" (na + nc > 0)
    expect s!"{l}: repT agrees" (runRel repT repT e == want)
    expect s!"{l}: the zero representative changes the answer" (runRel repZ repZ e != want)
    IO.println s!"{l}: {s}; reads: finder {na}, rest {nc}"

/-! ## (a3) Whole root-finder runs (ADR 0059's inputs) -/

abbrev F0 := FQ 0
def d0 : F0 := FQ.fvar 0 0
def Z0 : Poly F0 := CPolynomial.X
def C0 (a : F0) : Poly F0 := CPolynomial.C a
def sameSet {K : Type} [DecidableEq K] (l m : List K) : Bool :=
  l.length == m.length && l.all (· ∈ m) && m.all (· ∈ l)

#eval show IO Unit from do
  for (l, g, want) in [
      ("two roots", (Z0 - C0 d0) * (Z0 - C0 (1 / (d0 + 1))), [d0, 1 / (d0 + 1)]),
      ("distractor", (Z0 * Z0 - C0 (d0 + 2)) * (Z0 - C0 (d0 * d0)), [d0 * d0]),
      ("three roots", (Z0 - C0 (d0 + 1)) * (Z0 + C0 (3 * d0)) * (Z0 + 2), [d0 + 1, -(3 * d0), -2]),
      ("reparametrized", (Z0 - C0 (1 / d0)) * (Z0 - C0 (1 / (1 / d0 + 1))), [1 / d0, 1 / (1 / d0 + 1)]),
      ("rational function", Z0 - C0 ((d0 * d0 + 3 * d0 - 1) / (d0 - 5)),
        [(d0 * d0 + 3 * d0 - 1) / (d0 - 5)])] do
    let a ← IO.mkRef 0
    let rs ← IO.lazyPure fun _ => (rootFinderFQ (repCount a repC)).roots g
    let n ← a.get
    expect s!"{l}: roots" (sameSet rs want)
    expect s!"{l}: rep is read" (n > 0)
    expect s!"{l}: repT agrees" (sameSet ((rootFinderFQ repT).roots g) want)
    expect s!"{l}: the zero representative changes the roots"
      (!sameSet ((rootFinderFQ repZ).roots g) want)
    IO.println s!"{l}: {rs.length} roots; reads {n}"

/-! ## (c) `runE` with the fallback for every read -/

#eval show IO Unit from do
  for (l, e) in [("log 2·e^x", .mul (lg (q 2)) (ex X)), ("e^(x log 2)", ex (.mul X (lg (q 2)))),
      ("e^(x log 2)·e^(x log 4)", .mul (ex (.mul X (lg (q 2)))) (ex (.mul X (lg (q 4)))))] do
    let s := runR repF e
    expect s!"{l}: fallback-only answer {s}" (s == "gen integral" && s == runR repC e)
    IO.println s!"{l}: fallback-only {s}"

end Test.FFCanonRuns
