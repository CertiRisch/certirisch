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

/-- The draft's stub relation proposer `relS` (TestsD; stand-in for `relDyn`, the `notFree` ADR's),
copied verbatim. -/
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

/-- The radical route's checks on a candidate (`radRoute`'s `ok` without `freeE`; ADR 0064 N1). -/
def checks4 {m n : ℕ} (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) (T : TowerK (FQ m) n)
    (top : LvlK (FQ m) n) (k : ℕ) (cand : RadCert × SplitCertR m n) : Bool :=
  cand.1.check repT k σ Lg && cand.2.check repT k σ Lg cand.1 top &&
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
        let cands := relS cf.σ o.ledger o.top
        match cands.find? (checks4 cf.σ o.ledger o.T o.top 0) with
        | none => w ++ "no candidate"
        | some (rc, sc) =>
          let parts := (sc.parts cf.σ o.ledger rc).map fun fi =>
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
        let cands := (relS cf.σ o.ledger o.top).map fun cand =>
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
#guard pathChk eS id (fun sc => { sc with hs := sc.hs.map (· + 1) }) == "fail"
-- no generator at all (the ledger stays non-free; the split's identity fails)
#guard pathChk eS (fun _ => ⟨[], []⟩) id == "fail"

-- a derived symbol's exponent changed (`σ = θ²`): its exponent identity fails
#guard pathChk eS (fun rc => ⟨rc.gens, rc.ders.map fun d => { d with cs := d.cs.map (2 * ·) }⟩) id ==
  "fail"
-- a split whose derived term `k` is changed: still passes, since here `θ = σ_j` and the derived
-- term's factor `σ_j − θ` is zero in `FQ` (any `k` reads to `0`; N1-S1′)
#guard pathChk eS id (fun sc => { sc with ks := sc.ks.map (· + 1) }) == "pass"
-- no derived symbol (the ledger's radical left unaccounted): the split's identity fails
#guard pathChk eS (fun rc => ⟨rc.gens, []⟩) id == "fail"

/-! ## (d′) ADR 0064 §13 (F4): the split's multiplier `d`, `N₀ = d − rels(hs′, ks′)`

`R₁ := rels σ Lg rc [1] [0]` is the generator's relation `θ² − 2`. Each forgery below satisfies as
many of the checks as it can (rule 9b). -/

/-- The generator's relation `θ² − w`, as `rels` with cofactor `1`. -/
def R1 {m n : ℕ} (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) (rc : RadCert) : LvlK (FQ m) n :=
  rels σ Lg rc [1] [0]

/-- The split with `d`, every numerator and every cofactor `h`, `k` zero. -/
def zeroSplit {m n : ℕ} (sc : SplitCertR m n) : SplitCertR m n :=
  ⟨sc.fs.map (fun _ => 0), sc.hs.map (fun _ => 0), sc.ks.map (fun _ => 0), 0, sc.hs', sc.ks'⟩

-- honest, a nontrivial multiplier: `d = 1 + R₁`, `hs′ = [1]` (so `N₀ = 1`), `h` shifted by `top`
-- (`(1 + R₁)·top = Σ θ^e f_e + rels(h + top, k)`): passes
#guard pathChkT eS id (fun σ Lg rc top sc =>
  { sc with d := 1 + R1 σ Lg rc, hs' := [1], hs := sc.hs.map (· + top) }) == "pass"
-- honest, `N₀ = 2`: `d = 2`, every numerator and cofactor doubled; the parts `2f_e/2 = f_e`
#guard pathChkT eS id (fun _ _ _ _ sc =>
  { sc with d := 2, fs := sc.fs.map (2 * ·), hs := sc.hs.map (2 * ·), ks := sc.ks.map (2 * ·) }) ==
  "pass"
-- `N₀` mentions the radical: as the first, but `hs′ = [0]`, so `N₀ = 1 + R₁` (the identity holds;
-- `N₀`'s freeness clause refuses)
#guard pathChkT eS id (fun σ Lg rc top sc =>
  { sc with d := 1 + R1 σ Lg rc, hs' := [0], hs := sc.hs.map (· + top) }) == "fail"
-- the zero multiplier, everything zero: the identity `0·top = 0` holds; `N₀ = 0` is refused
#guard pathChkT eS id (fun _ _ _ _ sc => zeroSplit sc) == "fail"
-- the zero multiplier with `N₀ = −R₁ ≠ 0` (`hs′ = [1]`): refused (`N₀` mentions the radical)
#guard pathChkT eS id (fun _ _ _ _ sc => { zeroSplit sc with hs' := [1] }) == "fail"
-- a multiplier with a radical in its denominator: `d = 1 + R₁/σ_j`, `hs′ = [1/σ_j]` (`N₀ = 1`),
-- `h` shifted by `top/σ_j` (the identity holds): refused by the side conditions on `d` and `hs′`
#guard pathChkT eS id (fun σ Lg rc top sc =>
  let u := (LvlK.cst _ (σ.getD (rc.dep.headD 0) 0))⁻¹
  { sc with d := 1 + R1 σ Lg rc * u, hs' := [u], hs := sc.hs.map (· + top * u) }) == "fail"
-- its control, `σ_j` replaced by the free `2`: passes
#guard pathChkT eS id (fun σ Lg rc top sc =>
  let u := (2 : LvlK _ _)⁻¹
  { sc with d := 1 + R1 σ Lg rc * u, hs' := [u], hs := sc.hs.map (· + top * u) }) == "pass"
-- wrong lengths of `hs′`, `ks′`
#guard pathChk eS id (fun sc => { sc with hs' := [] }) == "fail"
#guard pathChk eS id (fun sc => { sc with ks' := [0, 0] }) == "fail"
-- the identity without the multiplier: `d = 2` alone (numerators not doubled) fails
#guard pathChk eS id (fun sc => { sc with d := 2 }) == "fail"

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
