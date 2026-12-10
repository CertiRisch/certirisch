import Risch.S2b.RanRel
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
through ADR 0055's builder `towerBuilderFQ` and checker `repOfC`, the draft's stub relation proposer
`relS` (copied: `integrateE` itself stays in the draft, its `freeE` is ADR 0055 amendment S′'s), the
four checks `ranRel_notElementary_sound` assumes pass, the certificate has no witness generator, and
the part run with the **real** run parameters (`RunParamsE.dyn` with ADR 0059's finder over `FQ 3`)
answers `notElementary`; the theorem's hypotheses (except `Hyp`, C2's C-S8) are met on a real input.
(d) Negative controls: perturbed candidates fail the checks.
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

def kd {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n}
    {f : LvlK K₀ n} : RischResultK T f → String
  | .integral .. => "integral" | .notElementary => "notElementary" | .unknown => "unknown"
  | .invalidTower _ => "invalidTower"

/-- `ranRel_notElementary_sound`'s four checks on a candidate (`relRoute`'s `ok` without `freeE`). -/
def checks4 {m n : ℕ} (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) (T : TowerK (FQ m) n)
    (top : LvlK (FQ m) n) (k : ℕ) (cand : RelCert × SplitCert (m := m) n × (ℕ → ℚ)) : Bool :=
  let rc := cand.1
  let v := symVar k rc.j
  let β := rc.beta σ Lg
  rc.check repT v σ Lg && irrCheck repT cand.2.2 rc.p β &&
    cand.2.1.check repT v rc.p (σ.getD rc.j 0) β top && towerFreeOfVar repT v T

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
        let cands := (relS cf.σ o.ledger o.top).map fun cand =>
          (cand.1, cand.2.1, cand.2.2)
        match cands.find? (checks4 cf.σ o.ledger o.T o.top 0) with
        | none => w ++ "no candidate"
        | some (rc, sc, _) =>
          let parts := sc.fs.map fun fi => kd (rischK₀E (P (0 + nEL e₀)) checkTowerS o.T fi)
          w ++ s!"p={rc.p} parts={parts}"

/-- The real run parameters: `dyn` with ADR 0059's finder over `FQ m`. -/
def DY (m : ℕ) : RunParamsE (FQ m) := Risch.S2b.E1b.RunParamsE.dyn (rootFinderFQ (k := m) repT)

-- eS: no witness generator, no descent; the first candidate passing the four checks is `p = 2`,
-- the split `f₀ = 0`, `f₁ = e^{x²}`; the real run answers `notElementary` on `f₁`
#guard path DY eS == "noW p=2 parts=[integral, notElementary]"

/-! ## (d) Negative controls: the checks reject perturbed candidates -/

/-- The same path, the four checks read on a candidate list the caller perturbs. -/
def pathChk (e₀ : E) (f : RelCert → RelCert) (g : ∀ {m n : ℕ}, SplitCert (m := m) n →
    SplitCert (m := m) n) (pt : Option (ℕ → ℚ)) : String :=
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
          (f cand.1, g cand.2.1, pt.getD cand.2.2)
        if cands.any (checks4 cf.σ o.ledger o.T o.top 0) then "pass" else "fail"

-- unperturbed: some candidate passes
#guard pathChk eS id id none == "pass"
-- a wrong prime (`p = 3`): the exponent identity fails
#guard pathChk eS (fun rc => { rc with p := 3 }) id none == "fail"
-- a split with one part fewer
#guard pathChk eS id (fun sc => { sc with fs := sc.fs.drop 1 }) none == "fail"
-- a split whose `g` is changed: the identity fails
#guard pathChk eS id (fun sc => { sc with g := sc.g + 1 }) none == "fail"
-- an irreducibility point where `β = 2` is not checked: every point gives `2` here, so a point
-- cannot break it; the zero-value refusal is (b)'s `β = 0` row

end Risch.S2b.TestsC1
