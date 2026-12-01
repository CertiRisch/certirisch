
/-! # ADR 0051 v3 (v2's TestsD extended), `integrateE` through the interface (M-1, H-3): stub run parameters, a stub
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
where kd {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n}
    {f : LvlK K₀ n} : RischResultK T f → String
  | .integral .. => "integral" | .notElementary => "notElementary" | .unknown => "unknown"
  | .invalidTower _ => "invalidTower"

def run (e : E) (P : (m : ℕ) → RunParamsE (FQ m) := PS) (kummer : Bool := true) : String :=
  kindR (integrateE P relS zrNone (ptFuel 64) kummer (towerBuilderFQ 0) repT e)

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
#guard relPartsFree (integrateE PSn relS zrNone (ptFuel 64) true (towerBuilderFQ 0) repT eS)
#guard relPartsFree (integrateE PS relS zrNone (ptFuel 64) true (towerBuilderFQ 0) repT eZ)
-- the fallback's run (`kummer := false`) refuses both
#guard run eZ PS false == "refused notFree"
#guard run eS PSn false == "refused notFree"
-- controls: no relation where the ledger is free (v3, re-review M-1: the kind pinned; `log 2·e^{x²}`
-- with the RDE `no` component is `notElementary`; with `PS`, whose exp stage claims nothing, `unknown`)
#guard run (.mul (.log (q 2)) ex2) PSn == "gen notElementary"
#guard run (.mul (.log (q 2)) ex2) == "gen unknown"

/-- A forging proposer (rule 9b): `relS`'s candidates with every exponent `nᵢ` tripled, so `β` is
`2³ = 8` (no square: the irreducibility check passes) and the split `σ·t = σ·t` passes for any `β`;
only the relation's own check refuses it. -/
def relForge : RelProp := fun σ Lg top =>
  (relS σ Lg top).map fun c => (⟨c.1.j, c.1.p, c.1.ns.map (3 * ·)⟩, c.2.1, c.2.2)
#guard kindR (integrateE PSn relForge zrNone (ptFuel 64) true (towerBuilderFQ 0) repT eS) == "refused notFree"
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


/-! ## v3: the re-review's inputs (N-1, N-2, N-3) as permanent guards -/

def l2 : E := .log (q 2)
def l3 : E := .log (q 3)
def s3 : E := .exp (.mul (q (1/2)) l3)
def c0 : E := .cst (FQ.fvar 0 0)
/-- N-1: `eC = exp((√2² − 2)·x)/x` (value `1/x`): the tower mentions `σ₁` -/
def eC : E := .mul (.exp (.mul (.add (.mul s2 s2) (.neg (q 2))) X)) (.inv X)
/-- N-2a: `2^{1/4}·e^{x²}`, `2^{1/6}·e^{x²}` -/
def e14 : E := .mul (.exp (.mul (q (1/4)) l2)) ex2
def e16 : E := .mul (.exp (.mul (q (1/6)) l2)) ex2
/-- N-2b: `e6 = (√2²·√3² − 6)·e^{x²}` (value `0`), `e23 = √2·√3·e^{x²}` -/
def e6 : E := .mul (.add (.mul (.mul s2 s2) (.mul s3 s3)) (.neg (q 6))) ex2
def e23 : E := .mul (.mul s2 s3) ex2
/-- N-3: `eD = e^{log 2 + c₀}·e^{c₀/2}·e^{x²}` -/
def eD : E := .mul (.mul (.exp (.add l2 c0)) (.exp (.mul (q (1/2)) c0))) ex2

-- N-1: `relS`'s honest relation and split pass every v2 check on `eC`, but the tower mentions
-- `σ₁`: v3 refuses (v2 answered `rel notElementary` with `PSn`, a false claim about `1/x`)
#guard run eC PSn == "refused notFree"
#guard run eC == "refused notFree"
#guard !(towerFreeOfVar repT (symVar 0 1) (match (towerBuilderFQ 0).build repT eC with
  | .ok c => match repOfC (cfFQ repT 0 (nEL eC)).ι (nEL eC) (cfFQ repT 0 (nEL eC)).σ
      (eC.mapC (cfFQ repT 0 (nEL eC)).ι) c with
    | .ok o => (⟨o.n, o.T⟩ : Σ n, TowerK (FQ (0 + nEL eC)) n)
    | .error _ => ⟨0, .base⟩
  | .error _ => ⟨0, .base⟩).2)
-- the honest control: `eS`'s tower (`e^{x²}`) is free of `σ₁`, and `eS` still runs
#guard run eS PSn == "rel notElementary"
-- N-2a: composite denominators, no prime relation: refused (the `notFree` ADR's)
#guard run e14 == "refused notFree"
#guard run e16 == "refused notFree"
-- N-2b: `e6`, `e23`: an honest split leaves `σ₃`'s relation in the remaining ledger; v3 refuses
-- (v2: `rel notElementary` on `e6`, whose value is `0`, under an unsatisfiable hypothesis)
#guard run e6 PSn == "refused notFree"
#guard run e23 PSn == "refused notFree"
-- N-3: the fallback's counterexample, outside v3's scope (an exp's argument mentions `log 2`)
#guard run eD == "refused notFree"
#guard expArgHasLog eD && expArgHasLog e14 && expArgHasLog e16 && expArgHasLog e6 &&
  expArgHasLog e23 && expArgHasLog eZ && expArgHasLog eS && expArgHasLog e4

/-- The review's honest proposer for `e6`-shaped tops (`relS` plus the split `g = σ_{j'}ᵖ·top/c`,
`f₀ = top − (σⱼᵖ − β)·g`): its candidate passes every v2 check; v3's remaining-ledger check
refuses it. -/
def relH : RelProp := fun {m n} σ Lg top =>
  relS σ Lg top ++
  ((List.range Lg.length).flatMap fun jj => (List.range Lg.length).flatMap fun ii =>
    (List.range Lg.length).flatMap fun kk =>
    match (Lg[jj]? : Option (LedgerE (FQ m))), (Lg[ii]? : Option (LedgerE (FQ m))),
        (Lg[kk]? : Option (LedgerE (FQ m))) with
    | some (LedgerE.expK j aj), some (LedgerE.logK i ci bi false), some (LedgerE.expK j' _) =>
      if j = i ∨ j' = j then [] else
      match spanToRat (aj / (LedgerE.logK i ci bi false).a σ) with
      | some r =>
        if r.den.Prime then
          let p := r.den
          let rc : RelCert := ⟨j, p, (List.range Lg.length).map fun l => if l = ii then r.num else 0⟩
          let σj := σ.getD j 0
          let σk := σ.getD j' 0
          let β := rc.beta σ Lg
          let c : FQ m := σj ^ p * σk ^ p - 6
          let g := top * LvlK.cst n (σk ^ p / c)
          let f0 := top - LvlK.cst n (σj ^ p - β) * g
          [(rc, (⟨f0 :: List.replicate (p - 1) 0, g⟩ : SplitCert (m := m) n), fun (i : ℕ) => (3 + 2 * i : ℚ))]
        else []
      | none => []
    | _, _, _ => [])
#guard kindR (integrateE PSn relH zrNone (ptFuel 64) true (towerBuilderFQ 0) repT e6) == "refused notFree"
#guard kindR (integrateE PSn relH zrNone (ptFuel 64) true (towerBuilderFQ 0) repT e23) == "refused notFree"
-- its honest control: on `eS` (one radical) `relH` still finds `relS`'s split
#guard kindR (integrateE PSn relH zrNone (ptFuel 64) true (towerBuilderFQ 0) repT eS) == "rel notElementary"

/-! ## v3, re-review N-8: an adversarial proposer per check (rule 9b). Each forger proposes only
candidates that pass every other check; the run must refuse them. -/

def runF (rel : RelProp) (e : E) (P : (m : ℕ) → RunParamsE (FQ m) := PSn) : String :=
  kindR (integrateE P rel zrNone (ptFuel 64) true (towerBuilderFQ 0) repT e)
/-- the first exp entry `j` and the first non-absolute log entry `i` of a ledger -/
def firstEL {m : ℕ} (Lg : List (LedgerE (FQ m))) : Option (ℕ × ℕ × ℕ × ℕ) :=
  let ej := (List.range Lg.length).find? fun l => match Lg[l]? with | some (.expK _ _) => true | _ => false
  let li := (List.range Lg.length).find? fun l => match Lg[l]? with | some (.logK _ _ _ false) => true | _ => false
  match ej, li with
  | some jj, some ii => some (jj, (Lg[jj]?.map (·.idx)).getD 0, ii, (Lg[ii]?.map (·.idx)).getD 0)
  | _, _ => none
def pt0 : ℕ → ℚ := fun i => (3 + 2 * i : ℚ)
/-- X1: `p = 4` on `e14` (`4·¼σ₀ = σ₀`, `β = 2`, no 4th power; the split `f₁ = top/σ`): every check
but primality passes -/
def forgeP4 : RelProp := fun {m n} σ Lg top =>
  match firstEL Lg with
  | some (_, j, ii, _) =>
    let rc : RelCert := ⟨j, 4, (List.range Lg.length).map fun l => if l = ii then 1 else 0⟩
    [(rc, ⟨[0, top / LvlK.cst n (σ.getD j 0), 0, 0], 0⟩, pt0)]
  | none => []
#guard runF forgeP4 e14 == "refused notFree"
/-- X3: `relS`'s candidates with a trailing `0` on `ns` (a non-canonical encoding) -/
def forgeLen : RelProp := fun σ Lg top =>
  (relS σ Lg top).map fun c => (⟨c.1.j, c.1.p, c.1.ns ++ [0]⟩, c.2.1, c.2.2)
#guard runF forgeLen eS == "refused notFree"
-- its honest control: `relS` itself
#guard runF relS eS == "rel notElementary"
/-- X7: one part too many (`fs ++ [0]`; the identity still holds) -/
def forgeParts : RelProp := fun σ Lg top =>
  (relS σ Lg top).map fun c => (c.1, ⟨c.2.1.fs ++ [0], c.2.1.g⟩, c.2.2)
#guard runF forgeParts eS == "refused notFree"
/-- X9: `σ = e^{½ log 4}` (value `2`): `(σ − 2)·e^{x²}` is `0`, and `β = 4` is a square, so
`X² − 4` is reducible; the split `f₀ = −2t`, `f₁ = t` passes every other check -/
def s4 : E := .exp (.mul (q (1/2)) (.log (q 4)))
def e4m2 : E := .mul (.add s4 (.neg (q 2))) ex2
#guard runF relS e4m2 == "refused notFree"
#guard runF relS e4m2 PS == "refused notFree"
/-- X9's forger: `relS`'s relation (`β = 4`) with the split `f₀ = −2t`, `f₁ = t`, `g = 0`
(`t = top/(σ − 2)`), which passes the relation, split, tower and remaining-ledger checks: only
irreducibility refuses it (`X² − 4` is reducible; the true value is `0`) -/
def forgeRed : RelProp := fun {m n} σ Lg top =>
  (relS σ Lg top).map fun c =>
    let σj := σ.getD c.1.j 0
    let t := top / LvlK.cst n (σj - 2)
    (c.1, (⟨[LvlK.cst n (-2) * t, t], 0⟩ : SplitCert (m := m) n), c.2.2)
#guard runF forgeRed e4m2 == "refused notFree"
#guard runF forgeRed e4m2 PS == "refused notFree"

-- direct forgeries on the checks (the ledgers below cannot come from the builder: rule 9b)
abbrev F2 := FQ (0 + 2)
def σ2 : List F2 := (cfFQ repT 0 2).σ
def sg (i : ℕ) : F2 := σ2.getD i 0
/-- X2: an absolute log entry used by the relation (`E(2a) = b²` fixes only `±b`) -/
def LgAbs (ab : Bool) : List (LedgerE F2) := [.logK 0 1 2 ab, .expK 1 ((1/2 : F2) * sg 0)]
#guard (RelCert.mk 1 2 [1, 0]).check repT (symVar 0 1) σ2 (LgAbs true) == false
#guard (RelCert.mk 1 2 [1, 0]).check repT (symVar 0 1) σ2 (LgAbs false) == true
/-- X4: a log entry whose value side mentions `σ_j` (`β = σ₁ + 2`) -/
def LgBeta : List (LedgerE F2) := [.logK 0 1 (sg 1 + 2) false, .expK 1 ((1/2 : F2) * sg 0)]
#guard (RelCert.mk 1 2 [1, 0]).check repT (symVar 0 1) σ2 LgBeta == false
/-- X5: `g = 1/(t + σ₁)`, whose level denominator mentions `σ₁`; `top = (σ₁² − 2)·g`, `fs = 0` -/
def gX5 : LvlK F2 1 := (LvlK.t 0 + LvlK.cst 1 (sg 1))⁻¹
def topX5 : LvlK F2 1 := ([(0 : LvlK F2 1), 0].zipIdx.map fun fi => LvlK.cst 1 (sg 1) ^ fi.2 * fi.1).sum +
  (LvlK.cst 1 (sg 1) ^ 2 - LvlK.cst 1 2) * gX5
#guard (SplitCert.mk (m := 0 + 2) [0, 0] gX5).check repT (symVar 0 1) 2 (sg 1) 2 topX5 == false
-- its honest control: `g = 1/(t + 1)` passes
def gX5h : LvlK F2 1 := (LvlK.t 0 + LvlK.cst 1 1)⁻¹
def topX5h : LvlK F2 1 := ([(0 : LvlK F2 1), 0].zipIdx.map fun fi => LvlK.cst 1 (sg 1) ^ fi.2 * fi.1).sum +
  (LvlK.cst 1 (sg 1) ^ 2 - LvlK.cst 1 2) * gX5h
#guard (SplitCert.mk (m := 0 + 2) [0, 0] gX5h).check repT (symVar 0 1) 2 (sg 1) 2 topX5h == true
-- X8: a zero value at the point is refused even where `isPowQ` says no (`p = 0`: no root found)
#guard irrCheck repT (fun _ => 1) 0 (0 : FQ 0) == false
#guard irrCheck repT (fun _ => 1) 2 (FQ.fvar 0 0 - 1) == false

/-! ## v3: the zero-log hook (C-D15′): a proposal is re-checked by ADR 0055's checker -/

def ce2 : E := .add X (.exp (.mul (q (1/2)) (.log (.zpow X 2))))
/-- proposes the builder's own certificate again (it still has the zero entry) -/
def zrSame : ZeroRebuild 0 := fun rep e₀ _ => match (towerBuilderFQ 0).build rep e₀ with
  | .ok c => some c | .error _ => none
/-- a forgery: the certificate of another input with as many exp/log subterms (`x + x²`) -/
def zrForge : ZeroRebuild 0 := fun rep e₀ _ =>
  let e' : E := .add X (.exp (.mul (q 2) (.log X)))
  if h : nEL e' = nEL e₀ then
    match (towerBuilderFQ 0).build rep e' with
    | .ok c => some (h ▸ c) | .error _ => none
  else none
def runZ (zr : ZeroRebuild 0) (e : E) : String :=
  kindR (integrateE PS relS zr (ptFuel 64) true (towerBuilderFQ 0) repT e)
#guard runZ zrSame ce2 == "refused notFree"
#guard runZ zrForge ce2 == "refused notFree"
-- conservativity of the hook: answers off the zero-log path are unchanged
#guard runZ zrForge (.mul (.log (q 2)) ex2) == "gen unknown"
#guard runZ zrForge eZ == "rel integral"

/-! ## v3, re-review N-7: conservativity over ADR 0055's builder route (C-S3b), by kind -/

def kindC {e₀ : E} {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
    {R : RunC K0 K} : ResultC e₀ R → String
  | .viaP _ => "viaP"
  | .ranAbs _ _ _ _ _ _ r => s!"abs {kindR.kd r}"
  | .ranGen _ _ _ _ r => s!"gen {kindR.kd r}"
  | .withW .. => "withW" | .notFree .. => "notFree" | .toS2b .. => "toS2b"
  | .refused _ => "refused" | .unchecked _ => "unchecked"
def runC (e : E) : String :=
  kindC (integrateC (⟨cfFQ repT 0 (nEL e)⟩ : RunC K0 (FQ (0 + nEL e))) e)
/-- `PD` itself as S2b's parameters on log towers (agreement on log towers, `PDE`) -/
def PDE (m : ℕ) : RunParamsE (FQ m) := { PS m with LI := (PD : RunParamsK (FQ m)).LI }
def bc : List E := [.mul X l2, .mul (.add (.mul l2 l3) X) X, .mul l2 (.inv X),
  .inv (.mul l2 (.log X))]
#guard bc.all fun e => runC e == run e PDE
#guard bc.map runC == ["gen integral", "gen integral", "gen integral", "gen notElementary"]
/-! ## v3.1, the lead's decision on the scope failure (option A, made complete): the point search -/

def lc1 : E := .log (.add c0 (q 1))
/-- the two in-scope failures of v3.3 -/
def gA : E := .mul (.mul l2 lc1) ex2
def gB : E := .mul (.mul (.log (q 4)) lc1) ex2
/-- `log(((c₀−3)(c₀−7)+1)·eˣ)`: its constant factor is `1` at both of ADR 0055's points -/
def gC : E := .log (.mul (.add (.mul (.add c0 (q (-3))) (.add c0 (q (-7)))) (q 1)) (.exp X))
def runP (pp : PtProp) (e : E) (P : (m : ℕ) → RunParamsE (FQ m) := PSn) : String :=
  kindR (integrateE P relS zrNone pp true (towerBuilderFQ 0) repT e)
-- ADR 0055's two fixed points alone (v3): the false "not free" (`log 2`, `log(c₀+1)` never certified)
#guard FQOps.points.all fun pt => !FQOps.indepAt repT pt [(2 : FQ 0)] (FQ.fvar 0 0 + 1)
-- ADR 0055 amendment S (v3.8 item 7): the builder's own check tries a searched point, so the
-- builder answers them without S2b's proposer (v3.1 measured `refused notFree` here)
#guard [gA, gB, gC].map (runP ptNone) == ["gen notElementary", "gen notElementary", "gen integral"]
-- the search (`ptFuel`, C-D17) certifies them free; the kinds as `log 2·e^{x²}`'s (M-1's control)
#guard [gA, gB, gC].map (runP (ptFuel 64)) == ["gen notElementary", "gen notElementary", "gen integral"]
#guard [gA, gB, gC].map (runP (ptFuel 64) · PS) == ["gen unknown", "gen unknown", "gen integral"]
-- through the tests' default run
#guard run gA PSn == "gen notElementary" && run gC == "gen integral"
/-- adversarial proposer (rule 9b): 200 points, every one re-checked; it cannot certify a dependent
ledger, so every non-free guard keeps its answer -/
def ptMany : PtProp := fun _ _ _ => (List.range 200).map ptEnum
#guard [e14, e16, e6, e23, eD, eZ, eS, eC].all fun e => runP ptMany e == runP ptNone e
#guard [e14, e16, e6, e23, eD, eC].all fun e => runP ptMany e == "refused notFree"
/-- the lead's "all but finitely many integer points on a line" does not hold: `2` and `c₀ + 1`
are dependent at every `c₀ = ±2ⁿ − 1` (measured for `n ≤ 6` and `n ≤ 3`), independent at `c₀ = 2` -/
def ptC (t : ℚ) : ℕ → ℚ := fun i => if i = 0 then t else 0
#guard ([3, 7, 15, 31, 63, -3, -5, -9] : List ℚ).all fun t =>
  !FQOps.indepAt repT (ptC t) [(2 : FQ 0)] (FQ.fvar 0 0 + 1)
#guard FQOps.indepAt repT (ptC 2) [(2 : FQ 0)] (FQ.fvar 0 0 + 1)
-- the search decides a dependent entry too (its stop condition, C-S9c): `4` against `[2]` by `relAt`;
-- (v3.3) one point per entry
#guard decEntry repT (ptEnum 0) [(2 : FQ 0)] 4 && (ptFuel 8 repT [(2 : FQ 0), 4]).length == 2
#guard (ptFuel 0 repT [(2 : FQ 0), FQ.fvar 0 0 + 1]).isEmpty
/-- **(v3.1, measured) the third in-scope failure**: the ledger `[log 2, log(c₀+1), log(2c₀+2)]` is
dependent, and ADR 0055's `logRel` misses the relation at its two fixed points (`2, 4, 8` and
`2, 8, 16` have extra relations there). v3.1 measured `refused notFree` with and without S2b's
search; **with amendment S** the builder finds `2c₀ + 2 = 2·(c₀ + 1)` at a searched point and
re-bases (the lead's decision, v3.8 item 7) -/
def gD : E := .mul (.mul (.mul l2 lc1) (.log (.add (.mul (q 2) c0) (q 2)))) ex2
def gD2 : E := .mul (.mul (.mul l2 lc1) (.log (.add (.mul (q 2) c0) (q 2)))) X
def gD3 : E := .add (.add (.log (.add (.mul (q 2) c0) (q 2))) (.mul l2 X)) (.mul lc1 (.mul X X))
#guard [gD, gD2, gD3].map (runP ptNone) == ["gen notElementary", "gen integral", "gen integral"]
#guard [gD, gD2, gD3].map (runP ptNone · PS) == ["gen unknown", "gen integral", "gen integral"]
def bs3 : List (FQ 0) := [2, FQ.fvar 0 0 + 1, 2 * FQ.fvar 0 0 + 2]
#guard FQOps.points.all fun pt => (FQOps.relAt repT pt (bs3.take 2) (bs3.getD 2 0)).isNone
-- a searched point gives the relation `2c₀ + 2 = 2·(c₀ + 1)`, checked exactly by `relAt`
#guard (ptFuel 64 repT bs3).length == 3 && match (ptFuel 64 repT bs3).getLast? with
  | some pt => FQOps.relAt repT pt (bs3.take 2) (bs3.getD 2 0) == some (1, [1, 1])
  | none => false
/-- **S2b's proposer beyond the builder's fuel** (amendment S searches 64 points): `1 + Π (c₀ − t)`
over `t ∈ {−4, …, 4, 7}` is `1` at both fixed points and at every `c₀` the first 64 enumerated points
take, so the builder and `ptFuel 64` leave `[log 2, log fE]` uncertified; a proposer's point
`c₀ = 5` certifies it (the gap S2b-P's `ptDyn` and amendment S′ close, v3.8 item 7) -/
def fE : E := (([-4, -3, -2, -1, 0, 1, 2, 3, 4, 7] : List ℚ).foldl
  (fun acc t => .mul acc (.add c0 (q (-t)))) (q 1)).add (q 1)
def gE : E := .mul (.mul l2 (.log fE)) ex2
def ptAt (pts : List (ℕ → ℚ)) : PtProp := fun _ _ _ => pts
#guard ((List.range 64).map fun n => ptEnum n 0).all fun c => decide (-4 ≤ c ∧ c ≤ 3)
-- (v3.4, amendment S′; V-2: was `refused notFree` with `ptNone` and `ptFuel 64`) the builder's second
-- search stage (`Nat.find` over C-S9c) certifies `[log 2, log fE]` at `c₀ = −5`, so S2b answers
-- without a proposer (refusal → answer; no `integral`/`notElementary` flip)
#guard runP ptNone gE == "gen notElementary" && runP (ptFuel 64) gE == "gen notElementary"
#guard runP (ptAt [ptC 5]) gE == "gen notElementary"
/-- v3.9 (M40's guard; rule 9b): a dependent log ledger, `log 2`, `log(c₀+1)`, `log(2c₀+2)`, offered
two hundred points, built by hand. (v3.3, R-4: v3.9 said no honest ledger reaches `freeE` dependent;
that was false, see `gF` below.) -/
def lgDep : List (LedgerE (FQ (0 + 3))) :=
  [.logK 0 1 2 false, .logK 1 1 (FQ.fvar (0 + 3) 0 + 1) false,
    .logK 2 1 (2 * FQ.fvar (0 + 3) 0 + 2) false]
#guard !ledgerFreeAt repT 0 3 ((List.range 200).map ptEnum) lgDep
#guard !freeE repT ptMany 0 3 lgDep
-- the honest control: the first two entries are free, certified at one offered point (`c₀ = 2`)
#guard ledgerFreeAt repT 0 3 [ptC 2] (lgDep.take 2)
#guard !ledgerFreeAt repT 0 3 [ptC 3] (lgDep.take 2)

/-! ### v3.3 (the lead's decisions on the v3.2 re-review, R-1, R-2, R-4) -/

-- **R-2: a dependent prefix does not block a later entry.** v3.1's `decAt` asked `indepAt` of the
-- whole prefix: after `[2, 4]` no point decided `3` (`indepAt` false, `relAt` `none`). Per entry,
-- `3` is outside the span of `[2, 4]`'s vectors at a point.
#guard !FQOps.indepAt repT (ptEnum 0) [(2 : FQ 0), 4] 3 &&
  (FQOps.relAt repT (ptEnum 0) [(2 : FQ 0), 4] 3).isNone && decEntry repT (ptEnum 0) [(2 : FQ 0), 4] 3
-- the review's three lists: every entry decided within 64 points
#guard [([2, 4, 3] : List (FQ 0)), [-1, 2], [2, 2 * FQ.fvar 0 0 + 2, FQ.fvar 0 0 + 1, 3]].all fun L =>
  (ptFuel 64 repT L).length == L.length

/-- **R-1 (ADR 0055 amendment F): `expVecs`' fuel from the size.** Under the count-bound fuel,
`log 2·log 6¹⁴⁰·e^{x²}` (in scope) was refused `notFree` with every proposer, and the free ledger
`lgF` was certified at no point; the dependent `log 2·log 2¹⁴⁰·e^{x²}` got an uncertified entry.
This draft compiles against the amended builder. -/
def f140 : E := .mul (.mul l2 (.log (q (6 ^ 140)))) ex2
def d140 : E := .mul (.mul l2 (.log (q (2 ^ 140)))) ex2
def f140x : E := .mul (.mul l2 (.log (q (6 ^ 140)))) X
#guard [f140, d140].all fun e => runP ptNone e == "gen notElementary" && runP ptMany e == "gen notElementary"
#guard runP ptNone f140x == "gen integral"
/-- C-S9d's guard: the free ledger `[log 2, log 6¹⁴⁰]`, certified by the per-entry check -/
def lgF : List (LedgerE (FQ (0 + 2))) := [.logK 0 1 2 false, .logK 1 1 (6 ^ 140) false]
#guard ledgerFreeAt repT 0 2 [ptEnum 0] lgF && freeE repT (ptFuel 64) 0 2 lgF && freeE repT ptMany 0 2 lgF

/-- **R-4: an honest dependent ledger reaches `freeE` (M40's honest guard).** `f = 2 + Π (c₀ − t)`
over `t ∈ {−4, …, 4, 7}` is `2` at both fixed points and at all 64 searched points, so `relAt` never
sees `2f = 2·f` exactly (at each point `2, 2, 4` has other relations), and the builder keeps
`log(2f)` uncertified: the in-scope `gF` has the dependent ledger `[log 2, log f, log 2f]`. It is
refused `notFree` with every proposer, 200 points included; with M40 (points accepted without
`outSpanAt`) it would answer a false `notElementary`. (v3.4) With amendment S′ it is answered: the
builder's second stage finds the relation, and the ledger is re-based to two free entries.
(The review's `log 2·log 2¹⁴⁰·e^{x²}` played this part before amendment F; it is now re-based,
`d140`.) -/
def fT : E := (([-4, -3, -2, -1, 0, 1, 2, 3, 4, 7] : List ℚ).foldl
  (fun acc t => .mul acc (.add c0 (q (-t)))) (q 1)).add (q 2)
def gF : E := .mul (.mul (.mul l2 (.log fT)) (.log (.mul (q 2) fT))) ex2
/-- the builder's ledger on an input: its number of log entries and `ledgerFreeB` -/
def ledLogsFree (e : E) : Option (ℕ × Bool) := match (towerBuilderFQ 0).build repT e with
  | .ok c => match repOfC (cfFQ repT 0 (nEL e)).ι (nEL e) (cfFQ repT 0 (nEL e)).σ
      (e.mapC (cfFQ repT 0 (nEL e)).ι) c with
    | .ok o => some ((logBs o.ledger).length, ledgerFreeB (cfFQ repT 0 (nEL e)) o.ledger)
    | .error _ => none
  | .error _ => none
-- (v3.4, amendment S′; V-2: was `some (3, false)`) the second stage finds `2fT = 2·fT` and re-bases
#guard ledLogsFree gF == some (2, true)
#guard ledLogsFree gE == some (2, true)
#guard ledLogsFree f140 == some (2, true) && ledLogsFree d140 == some (1, true)
-- (v3.4, amendment S′; V-2: was `refused notFree` with each) answered; so no honest input reaches
-- `freeE` with a dependent ledger, and M40's honest guard is retired (the lead, 2026-12-01): M40
-- is caught by `lgDep`'s forgeries (rule 9b)
#guard [ptNone, ptFuel 64, ptMany].all fun pp => runP pp gF == "gen notElementary"


/-! ### v3.3 degenerate settings of the new statements (checklist item 2) -/

-- C-D17c′/C-S9c: the empty list proposes nothing; a nonzero non-unit is outside the span of nothing
#guard (ptFuel 64 repT ([] : List (FQ 0))).isEmpty
#guard outSpanAt repT (ptEnum 0) [] (2 : FQ 0)
-- torsion: `−1`'s vector is `0`, so never outside a span; `relAt` decides it (`(−1)² = 1`)
#guard !outSpanAt repT (ptEnum 0) [] (-1 : FQ 0) && decEntry repT (ptEnum 0) [] (-1 : FQ 0)
-- a zero value is never certified
#guard !outSpanAt repT (ptEnum 0) [(2 : FQ 0)] 0
-- an entry undefined at the point (`1/c₀` at `c₀ = 0`) is not certified there, and is elsewhere
#guard !outSpanAt repT (ptC 0) [] (1 / FQ.fvar 0 0) && outSpanAt repT (ptC 2) [] (1 / FQ.fvar 0 0)
/-- R-3: a representative that does not check (`rep?` is `none` on every nonzero element) -/
def repZ : FQRep := fun _ => FQpair.zero
#guard !outSpanAt repZ (ptC 2) [] (2 : FQ 0)
-- so C-S2 needs a lawful representative: with `repZ` the in-scope `gA` is refused with every proposer
#guard [ptNone, ptMany].all fun pp =>
  kindR (integrateE PSn relS zrNone pp true (towerBuilderFQ 0) repZ gA) == "refused notFree"


/-! ### v3.4 (the lead's decisions on the v3.3 re-review: amendment S′ in form (a); V-1, V-3) -/

-- V-1 (conservativity over ADR 0055's builder, checklist item 11): amendment S's whole-list search
-- certifies `[log 2, log(c₀+1), log 5]` at `c₀ = 2`; S′'s per-entry point alone (`c₀ = 0`) would not,
-- and `integrateC` would answer `notFree`. Form (a) keeps the first stage.
def v1a : E := .mul (.mul (.mul l2 lc1) (.log (q 5))) X
#guard runC v1a == "gen integral" && runP ptNone v1a == "gen integral"
-- V-3 (known debt): `log 2·log(c₀+1)·log 3·e^{x²}`: the builder leaves `[2, c₀+1, 3]` uncertified
-- (amendment S's points: dependent or a unit value; S′'s point `c₀ = 0`: the whole-list `indepAt`
-- fails), so `integrateC` answers `notFree` and S2b refuses it with `ptNone`; S2b's per-entry points
-- answer it (`ptFuel 64` here, `ptDyn` in the headline)
def v3i : E := .mul (.mul (.mul l2 lc1) (.log (q 3))) ex2
#guard runC v3i == "notFree" && runP ptNone v3i == "refused notFree"
#guard runP (ptFuel 64) v3i == "gen notElementary"

end Risch.S2b.TestsD
