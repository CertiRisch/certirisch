import Risch.GC.C6c3b.S10
import Risch.GC.C6c4.Total
import Risch.GC.C6c4.Sound
import Risch.GC.C6c4.BaseNF
import Risch.GC.C4.HBs
import Risch.GC.C6c.SemSound5
import Risch.GC.C6c.CompRun
import Risch.NumField.ServiceNF
import Risch.GC.C6c.PrinFast  -- integrateMCc speed-up D2: @[csimp] prinOfC_eq_F (compiled code only)


/-!
# ADR 0065 C6c-5 (part 2): the run at genus ≥ 1, definitions

Copied from the signed statement draft v2 (`~/scratch/adr65/c6c/d5/v2/Draft.lean`, signed off by the lead):
the helpers H1–H3, H5–H6, the definitions D1 `ordAtC`, D2 `rbFactorC1`, D3 `ratBranchC1`, D4 `rbAtC1`/`rbBranchC1`,
D5 `integrateMC1`, and S4 `ordAtC_spec`, S5 `ordAtC_isSome`. S13/S14 (`hbase_runK`, `hbase_runQ`) are in
`Risch/GC/C6c5/BaseRun.lean` (no body uses them: the base-point guard is a run-time check).
The draft's two compiled-evaluation proofs (`piQi_deg`, `Qi_irr`'s certificate check) are replaced by kernel
proofs (rule 3).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c.D5

open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField Polynomial
open Risch.GC.K (DegOnePrime DegOnePrimeSystem degOnePrimeNF)
open Risch.GC.C5c.OverK (redCurveK redDivK)
open Risch.GC.C5c (Kbar genusC)
open Risch.GC.C6c.Ord Risch.GC.C6c.Srch
open scoped Differential Risch

/-! ## H1–H6: proof terms the bodies use -/

section Helpers

/-- **H1.** The gate is a conjunct of `primeTestC` (read off the Bool conjunction). -/
theorem gate_of_primeTestC {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K']
    [CharZero K'] {W : Type} [Inhabited W] (D' : DegOnePrimeSystem K') (k : ℕ) (ι : K →+* K') (C : Curve K)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (Bs : OrderBasis K) (mcs : MaxCert K)
    (δ : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults) (xA yA : K') (a : List K') (b : ℕ)
    (h : primeTestC D' k ι C B mc Bi mci Bs mcs δ s m xA yA a b = true) :
    haveI : Fact (D'.find b k).p.Prime := ⟨D'.prime b k⟩
    redGateC (comapF ι (D'.find b k)) C B mc Bi mci Bs mcs δ s m = true := by
  simp only [primeTestC, primeTestAt, Bool.and_eq_true] at h
  exact h.1.2

/-- **H2.** An accepted curve stays irreducible over every field of characteristic `0` it is mapped to. -/
theorem irr_mapC_of_accept {K' : Type} [Field K'] [DecidableEq K'] [CharZero K'] (ι : ℚ →+* K') {C : Curve}
    {B : OrderBasis} {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) : Irreducible (CM.mapC ι C).toPolyK :=
  R2.irreducible_toPolyK_of_absIrr (AC.accept_sound_any _ _ _ _ _ _ (by rw [AC.checkAccept_map]; exact hA))

/-- **H2b.** The same for the base-changed curve over `Kᵢ = NF P`, mapped on by `ι : NF P →+* K′`. -/
theorem irr_mapC_bc_of_accept (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    {K' : Type} [Field K'] [DecidableEq K'] [CharZero K'] (ι : NF P →+* K') {C : Curve}
    {B : OrderBasis} {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) : Irreducible (CM.mapC ι (C.baseChange (NF P))).toPolyK :=
  R2.irreducible_toPolyK_of_absIrr (AC.accept_sound_any _ _ _ _ _ _
    (by rw [AC.checkAccept_map]; exact checkAccept_bc (NF P) hA))

/-- **H3.** The run's residue support over `Kᵢ` has `SuppFacts` on **the run's pair** `(bc Bs, bc mcs)`,
`R2.finite C.atInf = some (Bs, mcs)` (C6a-4's `resDivCK_spec`, which fixes that pair). -/
theorem suppFacts_runK {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis} {mc : MaxCert}
    {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hn : 2 ≤ inp.C.n) (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) (i : ℕ)
    (hi : i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length)
    (h2 : 2 ≤ ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree)
    [Fact (Irreducible (C6a.resFieldC inp.C B mc (remC inp B mc) i).poly)]
    [Fact (Irreducible (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))).toPolyK)] {m : ℕ}
    {s : Risch.GC.K.WSuppK (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)) Unit} {mDs : List Mults}
    (hs : C6a.resDivCK inp.C B mc (remC inp B mc) i = some (m, s, mDs)) {Bs : OrderBasis} {mcs : MaxCert}
    (hf : R2.finite inp.C.atInf = some (Bs, mcs)) :
    Risch.GC.K.SuppFacts (C4.F (C6a.resFieldC inp.C B mc (remC inp B mc) i)).toIrrCert
      (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) (OrderBasis.bc B) (MaxCert.bc mc)
      (OrderBasis.bc Bs) (MaxCert.bc mcs) s := by
  have hB := checkMax_of_accept hA
  have hV := C4.hermC_V hB (gC inp B mc) hd
  obtain ⟨m', s0, mDs', Bi', mci', hsome, hfin, -, hsF, -⟩ :=
    C6a.resDivCK_spec inp.C B mc hB hn hl (remC inp B mc) hV.2 hV.1 i hi h2
  rw [hsome] at hs
  cases hs
  rw [hf] at hfin
  cases hfin
  exact hsF


/-- **H5.** `ℚ(i)`, the field ℚ residues take their base point through (C6c-4 departure 5): `x² + 1`. -/
def piQi : PQ := CompPoly.CPolynomial.X ^ 2 + 1

/-- `piQi` as a Mathlib polynomial (build helper, not in the draft). -/
theorem toPoly_piQi : CPolynomial.toPoly piQi = (Polynomial.X : ℚ[X]) ^ 2 + 1 := by
  simp [piQi, CPolynomial.toPoly_add, CPolynomial.toPoly_pow, CPolynomial.X_toPoly, CPolynomial.toPoly_one]

theorem piQi_deg : 2 ≤ piQi.natDegree := by
  rw [CPolynomial.natDegree_toPoly, toPoly_piQi, show (1 : ℚ[X]) = Polynomial.C 1 from rfl, natDegree_X_pow_add_C]

/-- `piQi` is monic (build helper, not in the draft). -/
theorem piQi_lc : piQi.leadingCoeff = 1 := by
  rw [CPolynomial.leadingCoeff_toPoly, toPoly_piQi]; exact (monic_X_pow_add_C 1 two_ne_zero).leadingCoeff

/-- `X² + 1` is irreducible over ℚ: degree `2` and no rational root (build helper, not in the draft). -/
theorem irreducible_X_sq_add_one : Irreducible ((Polynomial.X : ℚ[X]) ^ 2 + 1) := by
  have hd : ((Polynomial.X : ℚ[X]) ^ 2 + 1).natDegree = 2 := by
    rw [show (1 : ℚ[X]) = Polynomial.C 1 from rfl, natDegree_X_pow_add_C]
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) fun x hx => ?_
  simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one] at hx
  nlinarith [sq_nonneg x]

/-- **H5b.** The parameters of `ℚ(i)`. -/
abbrev Qi : CompPoly.Extension.ExtensionParams ℚ := nfParams piQi piQi_deg

/-- **H5c.** `x² + 1` is irreducible over ℚ (a library proof: no `native_decide` in `Risch/`). -/
instance Qi_irr : Fact (Irreducible Qi.poly) :=
  ⟨by rw [nfParams_poly piQi piQi_deg piQi_lc, toPoly_piQi]; exact irreducible_X_sq_add_one⟩

/-- **H6.** The checked acceptance certificate over `Kᵢ` (`checkAccept_map`). -/
theorem checkAccept_runK (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] {C : Curve}
    {B : OrderBasis} {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) :
    AC.checkAccept (C.baseChange (NF P)) (OrderBasis.bc B) (MaxCert.bc mc) (OrderBasis.bc Bi) (MaxCert.bc mci) δ
      = true :=
  checkAccept_bc (NF P) hA

end Helpers

/-! ## D1 `ordAtC`: the order of one coordinate at the searched good prime -/

section Ord

variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K'] [CharZero K']
  {W : Type} [Inhabited W]

/-- **C6c-5-D1 `ordAtC`.** For a residue-divisor coordinate `m` on the support `s` over `K`, with the run's pair
`(Bs, mcs)` at infinity and a checked base point over `K′`: the coordinate guards (`hBs`, `hm`, `hdeg`, `hone`; each
proved never to fail on the run's data, S5), the least good prime `b` (`primeSearchC`, C6c-4b S7) and C6c-3's
`ordC` at `comapF ι (D′.find b 1)`. Every input is computed by the run (rule 9c table, DESIGN §2). -/
def ordAtC (D' : DegOnePrimeSystem K') (ι : K →+* K') (S : IrrCertSystem K W) (C : Curve K)
    [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CM.mapC ι C).toPolyK)]
    {B Bi Bs : OrderBasis K} {mc mci mcs : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true)
    (s : Risch.GC.K.WSuppK K W) (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (xA yA : K') (a : List K')
    (hbase : baseCheckC (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a = true) (m : Mults) : Option ℕ :=
  if hBs : Risch.GC.checkMaxAt C.atInf Bs mcs = true then
    if hm : Risch.GC.K.checkMults s m = true then
      if hdeg : degWK s m = 0 then
        if hone : mc.one.length ≤ C.n then
          haveI : Fact (D'.find (primeSearchC D' 1 ι S C hA s hs hBs m hm hdeg hone xA yA a hbase) 1).p.Prime :=
            ⟨D'.prime _ 1⟩
          some (ordC (comapF ι (D'.find (primeSearchC D' 1 ι S C hA s hs hBs m hm hdeg hone xA yA a hbase) 1))
            C B mc Bi mci Bs mcs δ s m
            (gate_of_primeTestC D' 1 ι C B mc Bi mci Bs mcs δ s m xA yA a _
              (primeSearchC_spec D' 1 ι S C hA s hs hBs m hm hdeg hone xA yA a hbase).1))
        else none
      else none
    else none
  else none

/-- **C6c-5-S4 `ordAtC_spec`.** An answer `N` is `≥ 1`, and there is a degree-one prime `R′` of `K′`, realized,
at which the gate passes at `R′ ∘ ι`, the witness rows pass, and `N·D̄` is principal on the reduced curve over
`𝔽_p` (C6c-3's S6) and over `𝔽̄_p` for `D̄ = redDivK` of any `D` with `⇑D = wdivFun s m` (C6c-3b's S11c). -/
theorem ordAtC_spec (D' : DegOnePrimeSystem K') (ι : K →+* K') (S : IrrCertSystem K W) (C : Curve K)
    [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CM.mapC ι C).toPolyK)]
    {B Bi Bs : OrderBasis K} {mc mci mcs : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true)
    (s : Risch.GC.K.WSuppK K W) (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (xA yA : K') (a : List K')
    (hbase : baseCheckC (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a = true) (m : Mults) (N : ℕ)
    (h : ordAtC D' ι S C hA s hs xA yA a hbase m = some N) :
    1 ≤ N ∧ Risch.GC.K.checkMults s m = true ∧ degWK s m = 0 ∧
      ∃ b : ℕ, primeTestC D' 1 ι C B mc Bi mci Bs mcs δ s m xA yA a b = true ∧
        (haveI : Fact (D'.find b 1).p.Prime := ⟨D'.prime b 1⟩
         ordTestC (comapF ι (D'.find b 1)) C B mc Bi mci Bs mcs δ s m N = true) := by
  unfold ordAtC at h
  split_ifs at h with hBs hm hdeg hone
  cases h
  have hP := primeSearchC_spec D' 1 ι S C hA s hs hBs m hm hdeg hone xA yA a hbase
  have : Fact (D'.find (primeSearchC D' 1 ι S C hA s hs hBs m hm hdeg hone xA yA a hbase) 1).p.Prime :=
    ⟨D'.prime _ 1⟩
  have hO := ordC_spec (comapF ι (D'.find (primeSearchC D' 1 ι S C hA s hs hBs m hm hdeg hone xA yA a hbase) 1))
    C B mc Bi mci Bs mcs δ s m (gate_of_primeTestC D' 1 ι C B mc Bi mci Bs mcs δ s m xA yA a _ hP.1)
  exact ⟨hO.1, hm, hdeg, _, hP.1, hO.2.1⟩

/-- **C6c-5-S5 `ordAtC_isSome`** (totality per coordinate, from C6c-4b's S5–S7 through `primeSearchC`, and C6c-3's
S5 through `ordC`): on the run's data (`hBs`, `hm`, `hdeg`, `hone` all hold), `ordAtC` answers. -/
theorem ordAtC_isSome (D' : DegOnePrimeSystem K') (ι : K →+* K') (S : IrrCertSystem K W) (C : Curve K)
    [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CM.mapC ι C).toPolyK)]
    {B Bi Bs : OrderBasis K} {mc mci mcs : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true)
    (s : Risch.GC.K.WSuppK K W) (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (xA yA : K') (a : List K')
    (hbase : baseCheckC (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a = true) (m : Mults)
    (hBs : Risch.GC.checkMaxAt C.atInf Bs mcs = true) (hm : Risch.GC.K.checkMults s m = true)
    (hdeg : degWK s m = 0) (hone : mc.one.length ≤ C.n) :
    (ordAtC D' ι S C hA s hs xA yA a hbase m).isSome = true := by
  simp [ordAtC, hBs, hm, hdeg, hone]

end Ord

/-! ## D2–D5 the run at genus ≥ 1 -/

/-- **C6c-5-D2 `rbFactorC1` (body for sign-off; pins the pair).** One nonlinear residue factor over
`Kᵢ = NF (resFieldC … i)`. -/
def rbFactorC1 (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (δ : List ℤ)
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n) (hl : inp.C.low.length = inp.C.n)
    (hd : inp.den ≠ 0) (i : ℕ) (hi : i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length)
    (h2 : 2 ≤ ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree)
    [Fact (Irreducible (C6a.resFieldC inp.C B mc (remC inp B mc) i).poly)] : RBOut :=
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_accept hA⟩
  let P := C6a.resFieldC inp.C B mc (remC inp B mc) i
  haveI : Fact (Irreducible (inp.C.baseChange (NF P)).toPolyK) := ⟨irreducible_bc_of_accept P hA⟩
  let CK := inp.C.baseChange (NF P)
  let BK : OrderBasis (NF P) := OrderBasis.bc B
  let mcK : MaxCert (NF P) := MaxCert.bc mc
  let BiK : OrderBasis (NF P) := OrderBasis.bc Bi
  match hr : C6a.resDivCK inp.C B mc (remC inp B mc) i with
  | none => .noOrder
  | some (m, s, mDs) =>
    let ds : List (ℕ × Mults) := mDs.map fun Δ => (scaleOf Δ, divMults (scaleOf Δ) Δ)
    if ds.any (fun gd => degWK s gd.2 != 0) then .notPrin
    else
      match hf : R2.finite inp.C.atInf with
      | none => .noOrder
      | some (Bs, mcs) =>
        let x := xASearch (P := P) inp.C hn hl hA
        let q := fibFacNF (P := P) inp.C (x : ℚ)
        if hfl : C6a.checkFlat q (C6a.flattenNF q) = true then
          haveI := (C6a.checkFlat_sound q (C6a.flattenNF q) hfl).1
          let ι := embOf q (C6a.flattenNF q) hfl
          haveI : Fact (Irreducible (CM.mapC ι CK).toPolyK) := ⟨irr_mapC_bc_of_accept P ι hA⟩
          let xA : NF (C6a.flatField (C6a.flattenNF q)) := ((x : ℕ) : NF _)
          let yA : NF (C6a.flatField (C6a.flattenNF q)) := NF.ofCPoly (C6a.flattenNF q).α
          let a := aOfY (CM.mapC ι CK) (CM.mapB ι BK) xA yA
          if hbase : baseCheckC (CM.mapC ι CK) (CM.mapB ι BK) (CM.mapMC ι mcK) δ xA yA a = true then
          let Nks := ds.map fun gd =>
            ordAtC (degOnePrimeNF (C6a.flatField (C6a.flattenNF q))) ι (C4.F P).toIrrCert CK
              (checkAccept_runK P hA) s (suppFacts_runK hA hn hl hd i hi h2 hr hf) xA yA a hbase gd.2
          if Nks.all Option.isSome then
            let N := (Nks.map (·.getD 1)).foldl Nat.lcm 1
            let s' := liftSuppC CK s
              ((ds.map fun gd => precNC CK BK BiK δ s (Risch.AlgC.M1.Mults.smul (N : ℤ) gd.2)).foldl max 0)
            let us := ds.map fun gd =>
              (prinOfC CK BK mcK BiK δ s' (Risch.AlgC.M1.Mults.smul (N : ℤ) gd.2)).map fun pc =>
                aeltOfBK inp.C.n BK pc.u (piPow (s'.fins.map (·.π)) pc.aexp)
            if us.all Option.isSome then .ok m N (ds.map (·.1)) (us.map (·.getD default)) else .notPrin
          else .noOrder
          else .noOrder
        else .noOrder

/-- **C6c-5-D4a `rbAtC1`** (as `rbAtC0`). -/
def rbAtC1 (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (δ : List ℤ)
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n) (hl : inp.C.low.length = inp.C.n)
    (hd : inp.den ≠ 0) (i : ℕ) : RBOut :=
  let Rs := C6a.resFactorsC inp.C B mc (remC inp B mc)
  if hi : i < Rs.length then
    if hc : 2 ≤ (Rs.getD i 0).natDegree ∧ checkIrrZ (Rs.getD i 0) (zcertOf (Rs.getD i 0)) = true then
      haveI := factResFieldC inp.C B mc (remC inp B mc) i hc.1 hc.2
      rbFactorC1 inp B mc Bi mci δ hA hn hl hd i hi hc.1
    else if (Rs.getD i 0).natDegree ≤ 1 then .ok 1 1 [] [] else .noOrder
  else .noOrder

/-- **C6c-5-D4b `rbBranchC1`** (as `rbBranchC0`, with `rbAtC1`). -/
def rbBranchC1 (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (δ : List ℤ)
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n) (hl : inp.C.low.length = inp.C.n)
    (hd : inp.den ≠ 0) : AlgResult2 inp :=
  let Rs := C6a.resFactorsC inp.C B mc (remC inp B mc)
  match psiOf C4.F Rs with
  | none => .refused .outOfScope
  | some cs =>
    let outs := (List.range Rs.length).map (rbAtC1 inp B mc Bi mci δ hA hn hl hd)
    if outs.any RBOut.isNoOrder then .refused .outOfScope
    else if outs.any RBOut.isNotPrin then .notElementary
    else
      let lb := logBlocksC0 Rs cs (outs.map RBOut.mOf) (outs.map RBOut.NOf) (outs.map RBOut.gsOf)
        (outs.map RBOut.usOf)
      match residueFreeC (M1.remIn inp (bReduce (M4.P8.remBlocksP inp lb))) B mc δ with
      | .integral a => .integral ⟨a.v, a.blocks ++ lb⟩
      | .notElementary => .notElementary
      | .refused why => .refused why

/-- **C6c-5-D3 `ratBranchC1` (body for sign-off; pins the pair).** All residues rational: C4's `resDivC`, the degree
gate, the run's pair from `R2.finite inp.C.atInf` behind the support re-check (`checkSuppK`: `SuppFacts`), the base
point through `ℚ(i)`, `ordAtC` with `ι = embOf … ∘ algebraMap ℚ (NF ℚ(i))`, `prinOfC` on `N·m₁`, the tail. -/
def ratBranchC1 (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (δ : List ℤ)
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n) (hl : inp.C.low.length = inp.C.n) :
    AlgResult2 inp :=
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_accept hA⟩
  match C4.resDivC inp.C B mc (remC inp B mc) with
  | none => .refused .outOfScope
  | some (m, s, Δ) =>
    let g := scaleOf Δ
    let m₁ := divMults g Δ
    if degWK s m₁ != 0 then .notElementary
    else
      match R2.finite inp.C.atInf with
      | none => .refused .outOfScope
      | some (Bs, mcs) =>
        if hcs : Risch.GC.K.checkSuppK C4.S inp.C B mc Bs mcs s = true then
          let x := xASearch (P := Qi) inp.C hn hl hA
          let q := fibFacNF (P := Qi) inp.C (x : ℚ)
          if hfl : C6a.checkFlat q (C6a.flattenNF q) = true then
            haveI := (C6a.checkFlat_sound q (C6a.flattenNF q) hfl).1
            let ι := (embOf q (C6a.flattenNF q) hfl).comp (algebraMap ℚ (NF Qi))
            haveI : Fact (Irreducible (CM.mapC ι inp.C).toPolyK) := ⟨irr_mapC_of_accept ι hA⟩
            let xA : NF (C6a.flatField (C6a.flattenNF q)) := ((x : ℕ) : NF _)
            let yA : NF (C6a.flatField (C6a.flattenNF q)) := NF.ofCPoly (C6a.flattenNF q).α
            let a := aOfY (CM.mapC ι inp.C) (CM.mapB ι B) xA yA
            if hbase : baseCheckC (CM.mapC ι inp.C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a = true then
            match ordAtC (degOnePrimeNF (C6a.flatField (C6a.flattenNF q))) ι C4.S inp.C hA s
                (Risch.GC.K.checkSupp_facts inp.C hcs) xA yA a hbase m₁ with
            | none => .refused .outOfScope
            | some N =>
              let mN := Risch.AlgC.M1.Mults.smul (N : ℤ) m₁
              let s' := liftSuppC inp.C s (precNC inp.C B Bi δ s mN)
              match prinOfC inp.C B mc Bi δ s' mN with
              | none => .notElementary
              | some pc =>
                let bs : List (PQ × List (PQ × AElt)) :=
                  [(pX, [(pC ((g : ℚ) / ((m : ℚ) * N)), aeltOfB inp.C.n B ⟨pc.u, piPow (s'.fins.map (·.π)) pc.aexp⟩)])]
                match residueFreeC (M1.remIn inp (bReduce (M4.P8.remBlocksP inp bs))) B mc δ with
                | .integral a => .integral ⟨a.v, a.blocks ++ bs⟩
                | .notElementary => .notElementary
                | .refused why => .refused why
            else .refused .outOfScope
          else .refused .outOfScope
        else .refused .outOfScope

/-- **C6c-5-D5 `integrateMC1`: the run at genus ≥ 1** (C6c-7 takes `integrateMC0` at genus `0` and this otherwise).
Valid curve, `den ≠ 0`, accepted and checked (dependent: the proof goes down to `xASearch`, `primeSearchC`), genus
`≠ 0`: zero residues ↦ C4b, all rational ↦ `ratBranchC1`, otherwise `rbBranchC1`; anything else refused. -/
def integrateMC1 (inp : AlgInput) : AlgResult2 inp :=
  if hv : inp.C.Valid = false then .refused .invalidCurve else
  if hd : inp.den = 0 then .refused .zeroDenominator else
  match R2.absIrrDecide inp.C with
  | .accept B mc Bi mci δ =>
    if hA : AC.checkAccept inp.C B mc Bi mci δ = true then
      if hn : 2 ≤ inp.C.n then
        if hl : inp.C.low.length = inp.C.n then
          if C5c.genusC δ != 0 then
            if C4.resZeroC inp.C B mc (remC inp B mc) then residueFreeC inp B mc δ
            else if C4.resRatC inp.C B mc (remC inp B mc) then ratBranchC1 inp B mc Bi mci δ hA hn hl
            else rbBranchC1 inp B mc Bi mci δ hA hn hl hd
          else .refused .outOfScope
        else .refused .outOfScope
      else .refused .outOfScope
    else .refused .outOfScope
  | _ => .refused .outOfScope

end Risch.GC.C6c.D5
