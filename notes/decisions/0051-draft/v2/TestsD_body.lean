
/-! # ADR 0051 v2, `integrateE` through the interface (M-1, H-3): stub run parameters, a stub
relation proposer, `towerBuilderFQ` (TB-S9); `eZ` and `eS` permanent guards -/

namespace Risch.S2b.TestsD
open Risch Risch.S2 Risch.Run Risch.FF Risch.PF Risch.TB Risch.M2I

instance {n : ℕ} : Inhabited (FQpair n) := ⟨FQpair.zero⟩
unsafe def repTU {n : ℕ} (x : FQ n) : FQpair n := Quot.unquot x
@[implemented_by repTU] opaque repTO {n : ℕ} (x : FQ n) : FQpair n
def repT : FQRep := fun x => repTO x

abbrev K0 := FQ 0
abbrev E := ExprK K0
def X : E := .x
def q (r : ℚ) : E := .cst (r : K0)

/-- `liStub` of TestsC, over any `FQ m` (stand-in for `liNonLogK`, item 6) -/
def liS {m : ℕ} : {n : ℕ} → (T : TowerK (FQ m) n) → LvlK (FQ m) n → LvlK (FQ m) n →
    LIAnswer (LvlK (FQ m) n)
  | 0, .base, lc, w => (PD : RunParamsK (FQ m)).LI .base lc w
  | _, .snoc T s, lc, w =>
    if logTowerB (T.snoc s) then (PD : RunParamsK (FQ m)).LI (T.snoc s) lc w else
    if lc.1.num.natDegree = 0 ∧ lc.1.den.natDegree = 0 ∧ w.1.num.natDegree = 0 ∧
        w.1.den.natDegree = 0 then
      match liS T (lc.1.num.coeff 0 / lc.1.den.coeff 0) (w.1.num.coeff 0 / w.1.den.coeff 0) with
      | .sol b c => .sol (Frac.C b) (Frac.C c)
      | .no => .no
      | .fail => .fail
    else .fail
/-- stub run parameters (stand-ins): the stage claims nothing, the RDE answers `g/fc` -/
def PS (m : ℕ) : RunParamsE (FQ m) := { (PD : RunParamsK (FQ m)) with
  LI := liS, stageE := fun _ _ _ => .ok 0 [] [], rdeE := fun _ _ fc g => .sol (g / fc) }
/-- the same with the RDE answering `no` -/
def PSn (m : ℕ) : RunParamsE (FQ m) := { PS m with rdeE := fun _ _ _ _ => .no }

/-- A stub relation proposer (stand-in for `relDyn`): an exp entry `j` whose exponent is `r/p`
times a log entry's, `p` prime; split candidates `fs = 0, g = top/(σ_j^p − β)` and
`fs = top/σ_jⁱ` at `i`, `g = 0`. -/
def relS : RelProp := fun {m n} σ Lg top =>
  (List.range Lg.length).flatMap fun jj => (List.range Lg.length).flatMap fun ii =>
    match (Lg[jj]? : Option (LedgerE (FQ m))), (Lg[ii]? : Option (LedgerE (FQ m))) with
    | some (LedgerE.expK j aj), some (LedgerE.logK i ci bi false) =>
      if j = i then [] else
      match spanToRat (aj / (LedgerE.logK i ci bi false).a σ) with
      | some r =>
        if r.den.Prime then
          let p := r.den
          let rc : RelCert := ⟨j, p, (List.range Lg.length).map fun l => if l = ii then r.num else 0⟩
          let σj := σ.getD j 0
          let β := rc.beta σ Lg
          let pt : ℕ → ℚ := fun i => (3 + 2 * i : ℚ)
          (⟨List.replicate p 0, top / LvlK.cst n (σj ^ p - β)⟩, pt) ::
            (List.range p).map (fun i => (⟨(List.range p).map fun l =>
              if l = i then top / LvlK.cst n (σj ^ i) else 0, 0⟩, pt))
          |>.map fun sp => (rc, sp.1, sp.2)
        else []
      | none => []
    | _, _ => []

def kindR {e₀ : E} : ResultE (k := 0) repT e₀ → String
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
where kd {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n}
    {f : LvlK K₀ n} : RischResultK T f → String
  | .integral .. => "integral" | .notElementary => "notElementary" | .unknown => "unknown"
  | .invalidTower _ => "invalidTower"

def run (e : E) (P : (m : ℕ) → RunParamsE (FQ m) := PS) (kummer : Bool := true) : String :=
  kindR (integrateE P relS kummer (towerBuilderFQ 0) repT e)

def s2 : E := .exp (.mul (q (1/2)) (.log (q 2)))      -- `e^{½ log 2}`, the value `√2`
def ex2 : E := .exp (.mul X X)
/-- the review's `eZ = s²·e^{x²} − 2·e^{x²}` (the value `0`) -/
def eZ : E := .add (.mul (.mul s2 s2) ex2) (.neg (.mul (q 2) ex2))
/-- the review's `eS = s·e^{x²}` -/
def eS : E := .mul s2 ex2

-- conservativity through ADR 0044's producer (log towers), and an exp tower through `viaP`
#guard run (.log X) == "viaP integral"
#guard run (.inv (.log X)) == "viaP notElementary"
#guard run (.exp X) == "viaP integral"
-- a witness certificate (`x + CE2`, ADR 0055's V3′): under the merged builder its ledger carries
-- `log 1` (not free), so it needs C-D15's substitution before the witness route; the substitution is
-- S2b-N's, so the draft's run refuses it (stand-in, item 6: at S2b-N this guard becomes `absW`/`genW`)
#guard run (.add X (.exp (.mul (q (1/2)) (.log (.zpow X 2))))) == "refused notFree"
#guard zeroLogs (K := FQ 1) [.logK 0 1 1 false, .expK 1 0] == [0]
#guard zeroLogs (K := FQ 1) [.logK 0 1 2 false, .logK 1 1 1 true] == []
-- eZ: a checked radical relation, the split `fs = 0`: integral (v1's generic run: a false notElementary)
#guard run eZ == "rel integral"
-- eS: the split `f₁ = e^{x²}`; with an RDE `no` component, notElementary
#guard run eS PSn == "rel notElementary"
-- the chosen split's parts are free of `σ_j` (its certificate, re-read)
def relPartsFree {e₀ : E} : ResultE (k := 0) repT e₀ → Bool
  | .ranRel _ o _ _ rc sc _ =>
    sc.fs.all fun fi => (coeffsF o.n fi).all (freeOfVar repT (symVar 0 rc.j))
  | _ => false
#guard relPartsFree (integrateE PSn relS true (towerBuilderFQ 0) repT eS)
#guard relPartsFree (integrateE PS relS true (towerBuilderFQ 0) repT eZ)
-- the fallback's run (`kummer := false`) refuses both
#guard run eZ PS false == "refused notFree"
#guard run eS PSn false == "refused notFree"
-- controls: no relation where the ledger is free
#guard run (.mul (.log (q 2)) ex2) == "gen unknown" || run (.mul (.log (q 2)) ex2) == "gen integral" ||
  run (.mul (.log (q 2)) ex2) == "gen notElementary"

/-- A forging proposer (rule 9b): `relS`'s candidates with every exponent `nᵢ` tripled, so `β` is
`2³ = 8` (no square: the irreducibility check passes) and the split `σ·t = σ·t` passes for any `β`;
only the relation's own check refuses it. -/
def relForge : RelProp := fun σ Lg top =>
  (relS σ Lg top).map fun c => (⟨c.1.j, c.1.p, c.1.ns.map (3 * ·)⟩, c.2.1, c.2.2)
#guard kindR (integrateE PSn relForge true (towerBuilderFQ 0) repT eS) == "refused notFree"
/-- `σ = e^{⅔ log 2}` (`σ³ = 4`): `e₄ = σ³·e^{x²} − 4·e^{x²}` is `0`; the relation's `β = 2² = 4` -/
def s23 : E := .exp (.mul (q (2/3)) (.log (q 2)))
def e4 : E := .add (.mul (.mul s23 (.mul s23 s23)) ex2) (.neg (.mul (q 4) ex2))
#guard run e4 == "rel integral"
-- the irreducibility check itself: `4` is a square, `8` is not; `2` is no cube
#guard irrCheck repT (fun _ => 1) 2 (4 : FQ 0) == false
#guard irrCheck repT (fun _ => 1) 2 (8 : FQ 0) == true
#guard irrCheck repT (fun _ => 1) 3 (2 : FQ 0) == true
#guard irrCheck repT (fun _ => 1) 3 (8 : FQ 0) == false
-- the irreducibility certificate: `2` is no square in `ℚ`, `4` is; `−8` a cube, `9/4` a square
#guard isPowQ 2 2 == false
#guard isPowQ 4 2 == true
#guard isPowQ (-8) 3 == true
#guard isPowQ (-4) 2 == false
#guard isPowQ (9/4) 2 == true
#guard isPowQ (2/9) 2 == false

end Risch.S2b.TestsD
