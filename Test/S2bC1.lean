import Risch.S2b.RadDyn
import Risch.S2b.RanRad
import Risch.S2b.E2.DynOrcSound
import Risch.Roots.FQ.Roots
import Risch.FF.Canon

/-!
# ADR 0051 S2b-C1: sanity, degenerate and path rows (pre-sign-off checklist items 2, 3, 5, 10)

(a) `FQ.otherSub` is neither vacuous nor trivial; `evF` reads the variables; constants in the image
of `mapRH` come from the base (theorems). (b) The irreducibility certificate (H): `irrCheck` refuses
`β = 0` and `β = 1` (where `hirr` is false, theorems) and a square; it accepts honest `β` (`2`,
`c₀`); `isPowQ`'s completeness (H′) on concrete powers (theorems), its sign rule (`#guard`s).
(c) A concrete `ranRel` `notElementary` path (the review's `eS = √2·e^{x²}`, the draft's TestsD):
through ADR 0055's builder `towerBuilderFQ` and checker `repOfC`, a stub radical proposer `relS`
(ADR 0064 N1: one cyclic generator; it replaced ADR 0051's relation stub), the radical route's checks
(N1-D2, N1-D3, the tower free of the dependent symbols) pass, the certificate has no witness generator, and
the part run with the **real** run parameters (`RunParamsE.dyn` with ADR 0059's finder over `FQ 3`)
answers `notElementary`; the theorem's hypotheses (except `Hyp`, C2's C-S8) are met on a real input.
(d) Negative controls: perturbed candidates fail the checks (wrong order, order 1, tripled
coefficients, a missing part, a changed `h`, no generator).
-/

namespace Risch.S2b.TestsC1

open Risch Risch.S2 Risch.Run Risch.FF Risch.PF Risch.TB Risch.M2I Risch.S2b Risch.Roots

instance {n : ℕ} : Inhabited (FQpair n) := ⟨FQpair.zero⟩
unsafe def repTU {n : ℕ} (x : FQ n) : FQpair n := Quot.unquot x
@[implemented_by repTU] opaque repTO {n : ℕ} (x : FQ n) : FQpair n
def repT : FQRep := fun x => Risch.FF.repCanon x

/-! ## (a) `FQ.otherSub`, `evF`, constants in the image -/

/-- `c₁ ∈ K₀'` at `m = 1`. -/
theorem c1_mem : FQ.fvar 1 1 ∈ FQ.otherSub 1 0 := Subfield.subset_closure ⟨1, by decide, rfl⟩

/-- `c₀ ∉ K₀'` (it is not even in the shift's fixed field). -/
theorem c0_not_mem : FQ.fvar 1 0 ∉ FQ.otherSub 1 0 := fun h =>
  fvar_not_mem_freeSub (m := 1) (v := 0) (by omega) (otherSub_le_freeSub 1 0 h)

/-- Rationals are in `K₀'`. -/
theorem rat_mem (q : ℚ) : (q : FQ 1) ∈ FQ.otherSub 1 0 := SubfieldClass.ratCast_mem _ q

/-- A nonconstant combination of the other variable: `c₁² + 1/c₁ ∈ K₀'`. -/
theorem comb_mem : FQ.fvar 1 1 ^ 2 + 1 / FQ.fvar 1 1 ∈ FQ.otherSub 1 0 :=
  add_mem (pow_mem c1_mem 2) (div_mem (one_mem _) c1_mem)

/-- `c₀ + c₁ ∉ K₀'`. -/
theorem add_not_mem : FQ.fvar 1 0 + FQ.fvar 1 1 ∉ FQ.otherSub 1 0 := fun h =>
  c0_not_mem (by simpa using sub_mem h c1_mem)

/-- `K₀'`'s ring with every variable: `c₀ ∈ FQ.otherRing 1 0` (so `denFreeOfVar`'s target is not
`K₀'` itself). -/
theorem c0_mem_otherRing : FQ.fvar 1 0 ∈ FQ.otherRing 1 0 :=
  Subring.subset_closure (Or.inr ⟨0, rfl⟩)

/-- `evF` reads `Xᵢ` as `cᵢ`. -/
theorem evF_X (i : Fin 2) : evF 1 (MvPolynomial.X i) = FQ.fvar 1 i := by simp [evF]

/-- Constants in the image come from the base: `cst c₁` is in `mapRH`'s image along `K₀' → FQ 1`… -/
theorem cst_c1_mem : LvlK.cst 0 (FQ.fvar 1 1) ∈
    (LvlK.mapRH (FQ.otherSub 1 0).subtype 0).fieldRange :=
  ⟨LvlK.cst 0 ⟨_, c1_mem⟩, by rw [LvlK.mapRH_cst]; rfl⟩

/-- … and `cst c₀` is not, at every level (`cst_mem_range_mapRH`). -/
theorem cst_c0_not_mem (n : ℕ) : LvlK.cst n (FQ.fvar 1 0) ∉
    (LvlK.mapRH (FQ.otherSub 1 0).subtype n).fieldRange := fun h => by
  obtain ⟨c, hc⟩ := cst_mem_range_mapRH (FQ.otherSub 1 0).subtype n _ h
  exact c0_not_mem (hc ▸ c.2)

-- the certificate side: `freeOfVar` certifies `K₀'`, `denFreeOfVar` accepts a numerator in `c₀`
def c0 : FQ 1 := FQ.fvar 1 0
def c1 : FQ 1 := FQ.fvar 1 1
#guard freeOfVar repT 0 (c1 ^ 2 + 1 / c1) = true
#guard denFreeOfVar repT 0 (c0 / c1) = true
#guard denFreeOfVar repT 0 (c1 / c0) = false

/-! ## (b) The irreducibility certificate -/

def ptA : ℕ → ℚ := fun i => (3 + 2 * i : ℚ)
-- `β = 0` and `β = 1` are refused (zero value; a `p`-th power)
#guard irrCheck repT ptA 2 (0 : FQ 1) = false
#guard irrCheck repT ptA 2 (1 : FQ 1) = false
#guard irrCheck repT ptA 3 (1 : FQ 1) = false
-- … where `hirr` is false
theorem hirr_zero (m p : ℕ) (hp : 0 < p) : ¬ ∀ b : FQ m, b ^ p ≠ 0 :=
  fun h => h 0 (zero_pow hp.ne')
theorem hirr_one (m p : ℕ) : ¬ ∀ b : FQ m, b ^ p ≠ 1 := fun h => h 1 (one_pow p)
-- honest: `2` (not a square in `ℚ`), `c₀` (value 3 at `ptA`), `c₀ + c₁` (value 8, not a square)
#guard irrCheck repT ptA 2 (2 : FQ 1) = true
#guard irrCheck repT ptA 2 c0 = true
#guard irrCheck repT ptA 2 (c0 + c1) = true
-- a square is refused: `4·c₀² = (2c₀)²` (value 36)
#guard irrCheck repT ptA 2 (4 * c0 ^ 2) = false
-- a non-square refused only at an unlucky point (conservative): `c₀` at `c₀ = 4`
#guard irrCheck repT (fun _ => 4) 2 c0 = false
-- `-1` is no square (sign rule), but is a cube
#guard irrCheck repT ptA 2 (-1 : FQ 1) = true
#guard irrCheck repT ptA 3 (-1 : FQ 1) = false
-- H′: `isPowQ` accepts every power (theorems through `isPowQ_complete`)
theorem pow_9_4 : isPowQ (9 / 4) 2 = true := isPowQ_complete _ (3 / 2) 2 (by norm_num) (by norm_num)
theorem pow_neg8 : isPowQ (-8) 3 = true := isPowQ_complete _ (-2) 3 (by norm_num) (by norm_num)
theorem pow_zero' : isPowQ 0 5 = true := isPowQ_complete _ 0 5 (by norm_num) (by norm_num)
theorem pow_big : isPowQ (2 ^ 60) 3 = true :=
  isPowQ_complete _ (2 ^ 20) 3 (by norm_num) (by norm_num)
#guard isPowQ (-4) 2 = false
#guard isPowQ 2 2 = false
#guard isPowQ (8 / 27) 3 = true

/-! ## (c) The path: `eS = √2·e^{x²}` through the builder, the checks and the real run -/

abbrev K0 := FQ 0
abbrev E := ExprK K0
def X : E := .x
def q (r : ℚ) : E := .cst (r : K0)
def s2 : E := .exp (.mul (q (1/2)) (.log (q 2)))      -- `e^{½ log 2}`, the value `√2`
def ex2 : E := .exp (.mul X X)
/-- the review's `eS = s·e^{x²}` -/
def eS : E := .mul s2 ex2

/-- The relation proposer: since ADR 0064 §16.7 (W) the split's witnesses are typed over the free
tower, so the draft's hand-built stub (which divided `top` in the full tower) is replaced by the run's
own proposer `radDyn` (C-D13's body). -/
def relS : RelProp := RadDyn.radDyn

def kd {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n}
    {f : LvlK K₀ n} : RischResultK T f → String
  | .integral .. => "integral" | .notElementary => "notElementary" | .unknown => "unknown"
  | .invalidTower _ => "invalidTower"

/-- The radical route's checks on a candidate (`radRoute`'s `ok` without `freeE`; ADR 0064 N1). -/
def checks4 {m n : ℕ} (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) (T : TowerK (FQ m) n)
    (top : LvlK (FQ m) n) (k : ℕ) (cand : RadCert × SplitCertR m n) : Bool :=
  cand.1.check repT k σ Lg && cand.2.check k σ Lg cand.1 top &&
    cand.1.dep.all (fun j => towerFreeOfVar repT (symVar k j) T)

/-- The path on an input over `FQ 0`: the builder's certificate, checked; its witness flag and
descent; the first `relS` candidate passing the four checks; its parts run with `P`. -/
def path (P : (m : ℕ) → RunParamsE (FQ m)) (e₀ : E) : String :=
  let cf := cfFQ repT 0 (nEL e₀)
  match (towerBuilderFQ 0).build repT e₀ with
  | .error _ => "builder refused"
  | .ok c =>
    match repOfC cf.ι (nEL e₀) cf.σ (e₀.mapC cf.ι) c with
    | .error _ => "unchecked"
    | .ok o =>
      let w := if c.hasW then "hasW " else "noW "
      match o.descent with
      | some _ => w ++ "descent"
      | none =>
        let cands := relS (e₀.mapC cf.ι).subterms c.visit cf.σ o.ledger o.top
        match cands.find? (checks4 cf.σ o.ledger o.T o.top 0) with
        | none => w ++ "no candidate"
        | some (rc, sc) =>
          let parts := sc.parts.map fun fi =>
            kd (rischK₀E (P (0 + nEL e₀)) checkTowerS o.T fi)
          w ++ s!"p={(rc.gens.headD ⟨[], 0, []⟩).n} parts={parts}"

/-- The real run parameters: `dyn` with ADR 0059's finder over `FQ m`. -/
def DY (m : ℕ) : RunParamsE (FQ m) := Risch.S2b.E1b.RunParamsE.dyn (rootFinderFQ (k := m) repT)

-- eS: no witness generator, no descent; the first candidate passing the four checks is `p = 2`,
-- the split `f₀ = 0`, `f₁ = e^{x²}`; the real run answers `notElementary` on `f₁`
#guard path DY eS == "noW p=2 parts=[integral, notElementary]"

/-! ## (d) Negative controls: the checks reject perturbed candidates -/

/-- The same path, the four checks read on a candidate list the caller perturbs; the split's
perturbation sees `σ`, the ledger, the (perturbed) radical certificate and `top`. -/
def pathChkT (e₀ : E) (f : RadCert → RadCert) (g : ∀ {m n : ℕ}, List (FQ m) →
    List (LedgerE (FQ m)) → RadCert → LvlK (FQ m) n → SplitCertR m n → SplitCertR m n) : String :=
  let cf := cfFQ repT 0 (nEL e₀)
  match (towerBuilderFQ 0).build repT e₀ with
  | .error _ => "builder refused"
  | .ok c =>
    match repOfC cf.ι (nEL e₀) cf.σ (e₀.mapC cf.ι) c with
    | .error _ => "unchecked"
    | .ok o =>
      match o.descent with
      | some _ => "descent"
      | none =>
        let cands := (relS (e₀.mapC cf.ι).subterms c.visit cf.σ o.ledger o.top).map fun cand =>
          (f cand.1, g cf.σ o.ledger (f cand.1) o.top cand.2)
        if cands.any (checks4 cf.σ o.ledger o.T o.top 0) then "pass" else "fail"

/-- `pathChkT` with a split perturbation that reads only the split. -/
def pathChk (e₀ : E) (f : RadCert → RadCert) (g : ∀ {m n : ℕ}, SplitCertR m n →
    SplitCertR m n) : String :=
  pathChkT e₀ f (fun _ _ _ _ sc => g sc)

-- unperturbed: some candidate passes
#guard pathChk eS id id == "pass"
-- a wrong order (`n = 3`): the exponent identity fails
#guard pathChk eS (fun rc => ⟨rc.gens.map fun g => { g with n := 3 }, rc.ders⟩) id == "fail"
-- order `1` (not a radical): refused by `2 ≤ n`
#guard pathChk eS (fun rc => ⟨rc.gens.map fun g => { g with n := 1, ns := g.ns.map (2 * ·) }, rc.ders⟩) id == "fail"
-- coefficients tripled (`w = 8`, the exponent identity fails)
#guard pathChk eS (fun rc => ⟨rc.gens.map fun g => { g with ns := g.ns.map (3 * ·) }, rc.ders⟩) id == "fail"
-- a split with one part fewer
#guard pathChk eS id (fun sc => { sc with fs := sc.fs.drop 1 }) == "fail"
-- a split whose `h` is changed: the identity fails
#guard pathChk eS id (fun sc => { sc with hs := sc.hs.map (· ++ [(sc.D.map (fun _ => 0), 1)]) }) == "fail"
-- no generator at all (the ledger stays non-free; the split's identity fails)
#guard pathChk eS (fun _ => ⟨[], []⟩) id == "fail"

-- a derived symbol's exponent changed (`σ = θ²`): its exponent identity fails
#guard pathChk eS (fun rc => ⟨rc.gens, rc.ders.map fun d => { d with cs := d.cs.map (2 * ·) }⟩) id ==
  "fail"
-- a split whose derived term `k` is changed: still passes, since here `θ = σ_j` and the derived
-- term's factor `σ_j − θ` is zero in `FQ` (any `k` reads to `0`; N1-S1′)
#guard pathChk eS id (fun sc => { sc with ks := sc.ks.map (· ++ [(sc.D.map (fun _ => 0), 1)]) }) == "pass"
-- no derived symbol (the ledger's radical left unaccounted): the split's identity fails
#guard pathChk eS (fun rc => ⟨rc.gens, []⟩) id == "fail"

/-! ## (d′) ADR 0064 §13 (F4) and §16.7 (W): the multiplier `d`, `d = N₀ + rels(hs′, ks′)`

The witnesses are structured (`RDE`, coefficients in the free tower), so §13's forgeries that put a
radical into `N₀` or into a denominator of `d` or `hs′` can no longer be written: the free tower has
no dependent symbol (`subD`). Each forgery below satisfies as many of the remaining checks as it can
(rule 9b), beside a passing sibling. -/

/-- A structured element times a free constant. -/
def sc2 {m n : ℕ} {D : List ℕ} (c : LvlK ↥(subD m D) n) (p : RDE m D n) : RDE m D n :=
  p.map fun t => (t.1, c * t.2)

/-- The generator's relation `θ² − w` as an `RDE` (`θ = σ_j`, `w` from the ledger), or `[]`. -/
def R1W {m n : ℕ} (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) (rc : RadCert) (D : List ℕ) :
    RDE m D n :=
  match rc.gens.head?, RadDyn.toKF repT D (freeMono σ Lg ((rc.gens.headD ⟨[], 0, []⟩).ns)) with
  | some _, some w => [(D.map fun _ => 2, 1), (D.map fun _ => 0, -LvlK.cst n w)]
  | _, _ => []

/-- The split with `d`, `N₀`, every numerator and every cofactor zero. -/
def zeroSplit {m n : ℕ} (sc : SplitCertR m n) : SplitCertR m n :=
  { sc with fs := sc.fs.map (fun _ => 0), hs := sc.hs.map (fun _ => []), ks := sc.ks.map (fun _ => []), d := [], n0 := 0 }

-- honest, `N₀` doubled: `d`, `N₀`, every numerator and every cofactor doubled (the parts unchanged)
#guard pathChk eS id (fun sc => { sc with d := sc2 2 sc.d, n0 := 2 * sc.n0, fs := sc.fs.map (2 * ·), hs := sc.hs.map (sc2 2), ks := sc.ks.map (sc2 2), hs' := sc.hs'.map (sc2 2), ks' := sc.ks'.map (sc2 2) }) == "pass"
-- `d` changed by the relation `R₁` with `hs′` unchanged: `d = N₀ + rels(hs′, ks′)` fails
#guard pathChkT eS id (fun σ Lg rc _ sc => { sc with d := sc.d ++ R1W σ Lg rc sc.D }) == "fail"
-- and with `hs′` shifted by `1` (the multiplier identity holds): `d·top` changes by `R₁·top`, the
-- split identity fails
#guard pathChkT eS id (fun σ Lg rc _ sc => { sc with d := sc.d ++ R1W σ Lg rc sc.D, hs' := sc.hs'.map (· ++ [(sc.D.map (fun _ => 0), 1)]) }) == "fail"
-- the zero split: `0·top = 0` holds; `N₀ = 0` is refused
#guard pathChk eS id zeroSplit == "fail"
-- `N₀ = 0` alone
#guard pathChk eS id (fun sc => { sc with n0 := 0 }) == "fail"
-- `D` not the dependent symbols (`[]`: every symbol would be "free")
#guard pathChk eS id (fun sc => ({ D := [], fs := [], hs := [], ks := [], d := [], n0 := 1, hs' := [], ks' := [] } : SplitCertR _ _)) ==
  "fail"
-- an exponent vector of the wrong length in `d`
#guard pathChk eS id (fun sc => { sc with d := sc.d.map fun t => (t.1 ++ [0], t.2) }) == "fail"
-- wrong lengths of `hs′`, `ks′`
#guard pathChk eS id (fun sc => { sc with hs' := [] }) == "fail"
#guard pathChk eS id (fun sc => { sc with ks' := [[], []] }) == "fail"
-- the identity without the multiplier: `d` doubled alone fails
#guard pathChk eS id (fun sc => { sc with d := sc2 2 sc.d }) == "fail"

/-! ## (e) ADR 0064 §11: a generator read by list position (amendment A1)

`Lg = [expK 1 0, logK 0 1 2 false]`, `dep = [1]`, the generator `us = [0, 1]`, `n = 2`, `ns = [0, 2]`:
read by position, its monomial is `σ₁` and its exponent the log entry's `σ₀`, so `2·σ₀ = 2·σ₀` holds
and the generator would claim `σ₁² = 2²` with `σ₁ = e⁰ = 1`. Read through the entries (A1), the
monomial exponent sits on a log entry and the check fails. -/

def σ11 : List (FQ 2) := (cfFQ repT 0 2).σ
def Lg11 : List (LedgerE (FQ 2)) := [.expK 1 0, .logK 0 1 2 false]
def rc11 : RadCert := ⟨[⟨[0, 1], 2, [0, 2]⟩], [⟨1, [0], [0, 0]⟩]⟩
-- the certificate fails its checks
#guard rc11.check repT 0 σ11 Lg11 == false
-- and it is the generator's check that refuses it (the derived symbol's passes)
#guard (rc11.gens.headD ⟨[], 0, []⟩).check repT 0 rc11.dep σ11 Lg11 == false
#guard (rc11.ders.headD ⟨0, [], []⟩).check repT 0 rc11.dep σ11 Lg11 rc11.gens == true
-- the position reading would have accepted the generator: its exponent identity and coefficients hold
#guard ((2 : FQ 2) * (([0, 1] : List ℕ).zipIdx.map fun ui =>
    (ui.1 : FQ 2) * (Lg11.getD ui.2 (.expK 0 0)).a σ11).sum ==
  (Lg11.zip ([0, 2] : List ℤ)).foldr (fun en acc => (en.2 : FQ 2) * en.1.a σ11 + acc) 0)
-- honest-input control: `σ₁ = √2` (`Lg = [logK 0 1 2 false, expK 1 (σ₀/2)]`) passes
def Lg11h : List (LedgerE (FQ 2)) := [.logK 0 1 2 false, .expK 1 (σ11.getD 0 0 / 2)]
def rc11h : RadCert := ⟨[⟨[0, 1], 2, [1, 0]⟩], [⟨1, [1], [0, 0]⟩]⟩
#guard rc11h.check repT 0 σ11 Lg11h == true

end Risch.S2b.TestsC1
