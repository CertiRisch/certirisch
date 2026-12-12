import Risch.S2b.IntegrateESound
import Risch.S2b.HypReal
import Risch.S2b.Conservative
import Risch.S2b.E2.DynOrcSound
import Risch.Roots.FQ.Roots
import Risch.FF.Canon

/-!
# ADR 0051 S2b-C2: `integrateE` end to end, the guards, conservativity (checklist items 3, 5, 11)

`integrateE` (moved at S2b-C2) through ADR 0055's builder `towerBuilderFQ` with the **real** run
parameters (`RunParamsE.dyn` with ADR 0059's finder over `FQ m`), the draft's stub relation
proposer `relS` (stand-in for `relDyn`, the `notFree` ADR's; copied from TestsD), `zrNone`, and the
point proposers `ptNone` and `ptFuel 64`:
(a) every answer kind C-S7 covers on a real input: `viaP` (log and exp towers), `ranGen`
    (`log 2·e^{x²}`), `ranRel` `integral` (`eZ`, `e₄`) and `notElementary` (`eS`);
(b) the witness guards: a witness certificate (`x + CE2`) is refused (`runCert_hasW`);
    `relRoute_hasW` and `runCert_hasW` applied;
(c) C-S3 on log towers: the kind is ADR 0044's (`integrateP`'s), and the theorem at a real input;
(d) the soundness theorems instantiated at the real parameters (C-S7 needs B-S6);
(e) negative controls: the fallback (`kummer := false`) and a forging proposer are refused.
-/

namespace Risch.S2b.TestsC2

open Risch Risch.S2 Risch.Run Risch.FF Risch.PF Risch.TB Risch.M2I Risch.S2b Risch.Roots

instance {n : ℕ} : Inhabited (FQpair n) := ⟨FQpair.zero⟩
unsafe def repTU {n : ℕ} (x : FQ n) : FQpair n := Quot.unquot x
@[implemented_by repTU] opaque repTO {n : ℕ} (x : FQ n) : FQpair n
def repT : FQRep := fun x => Risch.FF.repCanon x

abbrev K0 := FQ 0
abbrev E := ExprK K0
def X : E := .x
def q (r : ℚ) : E := .cst (r : K0)

/-- A stub radical proposer `relS` (ADR 0064 N1: one cyclic generator of any order; it replaced ADR
0051's relation stub, TestsD). -/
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

def kd {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n}
    {f : LvlK K₀ n} : RischResultK T f → String
  | .integral .. => "integral" | .notElementary => "notElementary" | .unknown => "unknown"
  | .invalidTower _ => "invalidTower"

def kindR {rep : FQRep} {e₀ : E} : ResultE (k := 0) rep e₀ → String
  | .viaP _ _ _ r => s!"viaP {kd r}"
  | .ranAbs _ _ _ _ _ _ r => s!"abs {kd r}"
  | .ranGen _ _ _ _ r => s!"gen {kd r}"
  | .ranAbsW _ _ _ _ _ _ r => s!"absW {kd r}"
  | .ranGenW _ _ _ _ r => s!"genW {kd r}"
  | .ranRel _ _ _ _ _ _ parts =>
    if parts.all (fun pr => match pr.2 with | .integral .. => true | _ => false) then "rel integral"
    else if parts.any (fun pr => match pr.2 with | .notElementary => true | _ => false) then
      "rel notElementary" else "rel other"
  | .refused (.builder _) => "refused builder"
  | .refused (.unchecked _) => "refused unchecked"
  | .refused .notFree => "refused notFree"
  | .refused .undecided => "refused undecided"

/-- The real run parameters: `dyn` with ADR 0059's finder over `FQ m`. -/
def DY (m : ℕ) : RunParamsE (FQ m) := Risch.S2b.E1b.RunParamsE.dyn (rootFinderFQ (k := m) repT)

def run (e : E) (pp : PtProp := ptNone) (kummer : Bool := true) (rel : RelProp := relS) : String :=
  kindR (integrateE DY rel zrNone pp kummer (towerBuilderFQ 0) repT e)

def s2 : E := .exp (.mul (q (1/2)) (.log (q 2)))      -- `e^{½ log 2}`, the value `√2`
def ex2 : E := .exp (.mul X X)
/-- the review's `eZ = s²·e^{x²} − 2·e^{x²}` (the value `0`) -/
def eZ : E := .add (.mul (.mul s2 s2) ex2) (.neg (.mul (q 2) ex2))
/-- the review's `eS = s·e^{x²}` -/
def eS : E := .mul s2 ex2
/-- `σ = e^{⅔ log 2}` (`σ³ = 4`): `e₄ = σ³·e^{x²} − 4·e^{x²}` is `0` -/
def s23 : E := .exp (.mul (q (2/3)) (.log (q 2)))
def e4 : E := .add (.mul (.mul s23 (.mul s23 s23)) ex2) (.neg (.mul (q 4) ex2))
/-- a witness certificate (ADR 0055's V3′) -/
def eW : E := .add X (.exp (.mul (q (1/2)) (.log (.zpow X 2))))

/-! ## (a) Every kind C-S7 covers, on real inputs, with the real `dyn` -/

-- `viaP` through ADR 0044's producer: a log tower and an exp tower (S2b's run on it)
#guard run (.log X) == "viaP integral"
#guard run (.inv (.log X)) == "viaP notElementary"
#guard run (.exp X) == "viaP integral"
#guard run ex2 == "viaP notElementary"
-- `ranGen`: `log 2·e^{x²}`, a free ledger (`σ₀ = log 2`), the real exp stage answers
#guard run (.mul (.log (q 2)) ex2) == "gen notElementary"
#guard run (.mul (.log (q 2)) (.exp X)) == "gen integral"
#guard run (.mul (.log (q 2)) (.exp X)) (ptFuel 64) == "gen integral"
-- `ranRel`: `eZ` and `e₄` integral (their value is `0`), `eS` not elementary
#guard run eZ == "rel integral"
#guard run e4 == "rel integral"
#guard run eS == "rel notElementary"
#guard run eS (ptFuel 64) == "rel notElementary"

/-! ## (a′) ADR 0064 N1: composite orders and several generators -/

/-- `2^{1/4}·e^{x²}` (review N-2a: refused by ADR 0051's prime-only `RelCert`) -/
def s14 : E := .exp (.mul (q (1/4)) (.log (q 2)))
def eQ : E := .mul s14 ex2
/-- `(2^{1/4})⁴·e^{x²} − 2·e^{x²}` (the value `0`) -/
def eQ0 : E := .add (.mul (.mul (.mul s14 s14) (.mul s14 s14)) ex2) (.neg (.mul (q 2) ex2))
/-- `√2·√3·e^{x²}` (review N-2b's shape: two radicals) -/
def s3 : E := .exp (.mul (q (1/2)) (.log (q 3)))
def eSS : E := .mul (.mul s2 s3) ex2

/-- A two-generator stub for `eSS`'s ledger `[log 2, exp(½σ₀), log 3, exp(½σ₂)]`: generators
`σ₁² = 2`, `σ₃² = 3`, the box `[0,0], [0,1], [1,0], [1,1]`, the part `top/(σ₁σ₃)` at `[1,1]`. -/
def relS2 : RelProp := fun {m n} σ Lg top =>
  if Lg.length = 4 then
    let g1 : RadGen := ⟨[0, 1, 0, 0], 2, [1, 0, 0, 0]⟩
    let g2 : RadGen := ⟨[0, 0, 0, 1], 2, [0, 0, 1, 0]⟩
    [(⟨[g1, g2], [⟨1, [1, 0], [0, 0, 0, 0]⟩, ⟨3, [0, 1], [0, 0, 0, 0]⟩]⟩,
      ⟨[0, 0, 0, top / LvlK.cst n (σ.getD 1 0 * σ.getD 3 0)], [0, 0], [0, 0], 1, [0, 0],
        [0, 0]⟩)]
  else []

-- a composite order (one generator, `n = 4`): answered
#guard run eQ == "rel notElementary"
#guard run eQ0 == "rel integral"
-- two generators: refused by the one-generator stub, answered by the two-generator one
#guard run eSS == "refused notFree"
#guard run eSS (rel := relS2) == "rel notElementary"
-- the two-generator stub's certificate with one generator's order changed: refused
#guard run eSS (rel := fun σ Lg top => (relS2 σ Lg top).map fun c =>
  (⟨c.1.gens.map fun g => { g with n := 3 }, c.1.ders⟩, c.2)) == "refused notFree"

/-! ## (b) The witness guards -/

-- a witness certificate: refused by `runCert` until S2b-W (decision (1))
#guard run eW == "refused notFree"
#guard run eW (ptFuel 64) == "refused notFree"
-- the builder gives it a witness generator (so the refusal above is the guard's)
#guard (match (towerBuilderFQ 0).build repT eW with | .ok c => c.hasW | .error _ => false) == true
-- and the three `ranRel` inputs none
#guard [eZ, eS, e4].all fun e =>
  match (towerBuilderFQ 0).build repT e with | .ok c => !c.hasW | .error _ => false

/-- The guards, applied: on a witness certificate both routes refuse, whatever their arguments. -/
example (e₀ : E) (c : RepCertC (FQ 0) (FQ (0 + nEL e₀))) (o : RepOutC (FQ 0) (FQ (0 + nEL e₀)))
    (h : repOfC (cfFQ repT 0 (nEL e₀)).ι (nEL e₀) (cfFQ repT 0 (nEL e₀)).σ
      (e₀.mapC (cfFQ repT 0 (nEL e₀)).ι) c = .ok o) (hd : o.descent = none)
    (hW : c.hasW = true) :
    integrateE.relRoute DY relS ptNone true repT e₀ c o h hd = .refused .notFree ∧
      integrateE.runCert DY ptNone repT e₀ c o h (fun _ => .refused .undecided) =
        .refused .notFree :=
  ⟨relRoute_hasW DY relS ptNone true repT e₀ c o h hd hW,
    runCert_hasW DY ptNone repT e₀ c o h _ hW⟩

/-! ## (c) C-S3 on log towers: the kind is ADR 0044's -/

def kindP {e : E} : ParamResult e → String
  | .ran _ _ _ _ r => s!"viaP {kd r}"
  | .refused _ => "refused"

-- (`1/log x`, `x·log x`, `log log x`, `log x/x` were measured too: one of their evaluations took
-- about 530 s, over the file's 300 s budget, so the comparison keeps these three; (a) pins
-- `1/log x`'s S2b kind)
#guard [X, .log X, .inv X].all fun e => run e == kindP (integrateP buildS e)

/-- C-S3, at the real `dyn`, needs `AgreeOnLog (DY 0) PD`: the theorem, applied to an input whose
producer gives a log tower. -/
example (h0 : AgreeOnLog (DY 0) PD) (c : RepCertK) (o : RepOutK (FQ 0))
    (h : repOfS (.log X) c = .ok o) (hL : logTowerB o.T = true) (hb : buildS (.log X) = some c) :
    integrateE DY relS zrNone ptNone true (towerBuilderFQ 0) repT (.log X) =
      .viaP c o h (rischK₀ PD checkTowerS o.T o.top) :=
  integrateE_conservative DY relS zrNone ptNone true h0 (towerBuilderFQ 0) repT _ c o h hL hb

/-! ## (d) The soundness statements, instantiated at the real parameters -/

/-- C-S7 at the real `dyn` (B-S6 `dyn_sound`), the stub proposer, both point proposers. -/
example : ExpSound (integrateE DY relS zrNone ptNone true (towerBuilderFQ 0) repT) :=
  integrateE_sound DY (fun _ => Risch.S2b.E1b.RunParamsE.dyn_sound _) relS zrNone ptNone true _ repT

example : ExpSound (integrateE DY relS zrNone (ptFuel 64) false (towerBuilderFQ 0) repT) :=
  integrateE_sound DY (fun _ => Risch.S2b.E1b.RunParamsE.dyn_sound _) relS zrNone _ false _ repT

/-! ## (e) Negative controls -/

-- the fallback run (`kummer := false`) refuses the relation route's inputs
#guard run eZ ptNone false == "refused notFree"
#guard run eS ptNone false == "refused notFree"
#guard run e4 ptNone false == "refused notFree"

/-- A forging proposer (rule 9b): `relS`'s candidates with every exponent tripled (`β = 8`, no
square, so the irreducibility check passes; the split `σ·t = σ·t` passes for any `β`); only the
relation's own check refuses it. -/
def relForge : RelProp := fun σ Lg top =>
  (relS σ Lg top).map fun c => (⟨c.1.gens.map fun g => { g with ns := g.ns.map (3 * ·) }, c.1.ders⟩, c.2)
#guard run eS ptNone true relForge == "refused notFree"
#guard run eZ ptNone true relForge == "refused notFree"
/-- A proposer offering nothing: the relation route refuses -/
def relNone : RelProp := fun _ _ _ => []
#guard run eS ptNone true relNone == "refused notFree"
-- honest-input controls: the free ledger is not routed to the relation route by any proposer
#guard run (.mul (.log (q 2)) ex2) ptNone true relForge == "gen notElementary"

end Risch.S2b.TestsC2
