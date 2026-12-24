import Risch.GK.C6c5.BaseSearchK
import Risch.GK.C6c5.RatK1
import Risch.GK.C6c.MixedK
import Risch.GK.C6c.SemResSpec
import Risch.GK.C6c.SemRunA
import Risch.GK.BC.BCSupp
import Risch.GC.C4.LiftFast  -- class C speed-up D1: @[csimp] liftWN_eq_F (compiled code only)
import Risch.GC.C6c.PrinFast  -- class C speed-up: @[csimp] prinOfC_eq_F (compiled code only)

/-!
# ADR 0065 GK group 4 (over a constant field `K`): the root-block run at genus ≥ 1 over `K`

Port of C6c-5-H3, H6, D2, D4 (`suppFacts_runK`, `checkAccept_runK`, `rbFactorC1`, `rbAtC1`, `rbBranchC1`;
`Risch/GC/C6c5/Defs.lean`) over `K` with decisions (5)–(7) (lead, 2026-12-22, §28.53), base change written generically
(§28.53 db0e7dc57):

* **`checkAccept_runK`** (H6): the acceptance certificate mapped along any `ι : K →+* L` (`checkAccept_map`);
* **`suppFacts_runK`** (H3): the run's residue support over `Kᵢ = NF (presField w)` (`resDivCK`'s, `bcSupp` along
  `presHom`) has `SuppFacts` on the run's pair at infinity, by the generic `Risch.GK.BC.suppFacts_bcSupp` at
  `φ = presHom` from the support over `K` (`checkSupp_resSuppK`); no run-time check;
* **`rbFactorC1K`** (D2): `rbFactorC0K`'s steps with, per divisor, the order `N` from `ordAtC` at the base point of the
  curve over `Kᵢ` (`baseSearchK` over `Kᵢ`, a number field: `ClassCBase`/`PresComplete (NF P)`), `ordAtC` carrying
  `checkAccept_runK` and `suppFacts_runK` as ℚ's `rbFactorC1` does; `prinOfC` on `N·mⱼ`;
* **`rbAtC1K`**, **`rbCoreC1K`**, **`rbBranchC1K`** (D4): as at genus 0;
* **`logBranchC1K`**: the genus ≥ 1 dispatch (zero residues ↦ `residueFreeC`; all residues in `K` ↦ `ratBranchC1Ks`;
  otherwise ↦ `rbBranchC1K`), ℚ's `integrateMC1` (removed in ADR 0065 §28.59) past acceptance and the genus test.

The base point is not a run-time check: `baseSearchK_spec` proves it passes `baseCheckC` (the ℚ body's `hbase` test is
replaced by its proof; the flattening `checkFlat` test has no counterpart over `K`). Definitions and their proof terms.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GK.C6c

open CompPoly Risch Risch.GC Risch.NumField Risch.AlgCK Risch.GK.GCInt
open Risch.GC.C6c (liftSuppC precNC prinOfC)
open Risch.GC.K (DegOnePrimeSystem)
open Risch.GC.C6c.Srch (aOfY baseCheckC)
open scoped Differential

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K] [PresComplete K]

/-- The empty log argument as the default (for `getD`). -/
local instance instInhabitedAEltK1 : Inhabited (AEltK K) := ⟨⟨[], []⟩⟩

omit [ClassCBase K] [PresComplete K] in
/-- **H6 over `K`.** The checked acceptance certificate, mapped along `ι` (`checkAccept_map`). -/
theorem checkAccept_runK {L : Type} [Field L] [DecidableEq L] [CharZero L] (ι : K →+* L) {C : Curve K}
    {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) :
    AC.checkAccept (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) (CM.mapB ι Bi) (CM.mapMC ι mci) δ = true := by
  rw [AC.checkAccept_map]; exact hA

omit [ClassCBase K] [PresComplete K] [DecidableEq K] in
/-- `NF M` is algebraic over `K` along any `ι` (finite over ℚ). -/
theorem isAlgebraic_NF (M : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible M.poly)] (ι : K →+* NF M) :
    letI := ι.toAlgebra; Algebra.IsAlgebraic K (NF M) := by
  letI := ι.toAlgebra
  haveI : Algebra.IsAlgebraic ℚ (NF M) := Algebra.IsAlgebraic.of_finite ℚ (NF M)
  exact Algebra.IsAlgebraic.tower_top (K := ℚ) K

/-- **H3 over `K` (`suppFacts_runK`).** The run's residue support over `Kᵢ = NF (presField w)` has `SuppFacts` on the
run's pair `(Bs, mcs) = R2.finite C.atInf`, mapped along `presHom` (the generic `suppFacts_bcSupp` at `φ = presHom`). -/
theorem suppFacts_runK {inp : AlgInputK K} {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K}
    {mci : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) (i : ℕ) (w : PresW)
    (h : checkPres ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0) w = true)
    [Fact (Irreducible (presField w).poly)] [Fact (Irreducible inp.C.toPolyK)]
    [Fact (Irreducible (CM.mapC (Risch.GK.M2.presHom _ w h) inp.C).toPolyK)] {m : ℕ}
    {s : Risch.GC.K.WSuppK (NF (presField w)) Unit} {mDs : List Mults}
    (hs : Risch.GK.C6a.resDivCK inp.C B mc (remC inp B mc) i w h = some (m, s, mDs)) {Bs : OrderBasis K}
    {mcs : MaxCert K} (hf : R2.finite inp.C.atInf = some (Bs, mcs)) :
    Risch.GC.K.SuppFacts (Risch.GK.C4.FDk (presField w)).toIrrCert (CM.mapC (Risch.GK.M2.presHom _ w h) inp.C)
      (CM.mapB (Risch.GK.M2.presHom _ w h) B) (CM.mapMC (Risch.GK.M2.presHom _ w h) mc)
      (CM.mapB (Risch.GK.M2.presHom _ w h) Bs) (CM.mapMC (Risch.GK.M2.presHom _ w h) mcs) s := by
  let _ : Differential K := ⟨0⟩
  have : Fact (∀ c : K, c′ = 0) := ⟨fun _ => rfl⟩
  have hB := checkMax_of_acceptK hA
  have hg : (gC inp B mc).d ≠ 0 := hd
  obtain ⟨hVm, -⟩ := Risch.GK.C4.hermC_V hB (gC inp B mc) hg
  have hRd : (remC inp B mc).d ≠ 0 := fun h0 => hVm.ne_zero (by
    show CPolynomial.toPoly (remC inp B mc).d = 0; rw [h0]; rfl)
  have hcs := Risch.GK.C4.checkSupp_resSuppK hB hn hl (remC inp B mc) hRd hf
  have hsK : Risch.GC.K.SuppFacts (Risch.GK.C4.Sk K) inp.C B mc Bs mcs
      (Risch.GK.C4.resSuppK inp.C B mc (remC inp B mc) Bs mcs) := by
    unfold Risch.GK.C4.resSuppK
    rw [Risch.GK.C4.factorK_eq hRd]
    exact Risch.GC.K.checkSupp_facts inp.C hcs
  have hBs : checkMaxAt inp.C.atInf Bs mcs = true := by
    have h' := hcs
    simp only [Risch.GC.K.checkSuppK, Bool.and_eq_true] at h'
    exact h'.1.1.1.1.2
  have hsupp : Risch.GK.C6a.suppK inp.C B mc (remC inp B mc) =
      some (Bs, mcs, Risch.GK.C4.resSuppK inp.C B mc (remC inp B mc) Bs mcs) := by
    rw [Risch.GK.C6a.suppK, hf]; rfl
  unfold Risch.GK.C6a.resDivCK at hs
  dsimp only at hs
  rw [hsupp] at hs
  dsimp only at hs
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hs
  obtain ⟨avg, -, avgI, -, hEq⟩ := hs
  have hs' : s = Risch.GK.BC.bcSupp (Risch.GK.M2.presHom _ w h) (Risch.GK.C4.FDk (presField w)).toIrrCert
      (Risch.GK.C4.FDk (presField w)) inp.C mc mcs (Risch.GK.C4.resSuppK inp.C B mc (remC inp B mc) Bs mcs) :=
    (congrArg (fun t => t.2.1) hEq).symm
  subst hs'
  exact Risch.GK.BC.suppFacts_bcSupp (Risch.GK.M2.presHom _ w h) (Risch.GK.C4.FDk (presField w))
    (Risch.GK.C4.Sk K) inp.C hn (isAlgebraic_NF _ _) hB hBs _ hsK

omit [ClassCBase K] [PresComplete K] in
/-- The mapped curve keeps its shape (`n`, the length of `low`). -/
theorem mapC_shape {L : Type} [Field L] [DecidableEq L] (ι : K →+* L) {C : Curve K} (hn : 2 ≤ C.n)
    (hl : C.low.length = C.n) : 2 ≤ (CM.mapC ι C).n ∧ (CM.mapC ι C).low.length = (CM.mapC ι C).n :=
  ⟨hn, by simp only [CM.mapC, CM.LM, List.length_map]; exact hl⟩

/-- **`rbFactorC1K`** (C6c-5-D2 over `K`; see the module docstring). One factor `Rᵢ` nonlinear over `K`, its residue
field `Kᵢ = NF (presField w)` presented by a passing `w`: `rbFactorC0K`'s steps with the order `N` of the divisors at
the base point of `C_{Kᵢ}` (`baseSearchK` over `Kᵢ`), `ordAtC` carrying `checkAccept_runK` and `suppFacts_runK`. -/
def rbFactorC1K (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (δ : List ℤ) (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) (i : ℕ) (w : PresW)
    (h : checkPres ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0) w = true) :
    Risch.GK.M2.RBOut K :=
  haveI := Risch.GK.M2.fact_presField _ w h
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irr_of_accept hA⟩
  let ι := Risch.GK.M2.presHom _ w h
  haveI : Fact (Irreducible (CM.mapC ι inp.C).toPolyK) := ⟨irr_mapC_of_acceptK ι hA⟩
  let dR := ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree
  let CK := CM.mapC ι inp.C
  let BK : OrderBasis (NF (presField w)) := CM.mapB ι B
  let mcK : MaxCert (NF (presField w)) := CM.mapMC ι mc
  let BiK : OrderBasis (NF (presField w)) := CM.mapB ι Bi
  match hr : Risch.GK.C6a.resDivCK inp.C B mc (remC inp B mc) i w h with
  | none => .noOrder
  | some (m, s, mDs) =>
    let ds : List (ℕ × Mults) :=
      mDs.map fun Δ => (Risch.AlgC.M2.scaleOf Δ, Risch.AlgC.M2.divMults (Risch.AlgC.M2.scaleOf Δ) Δ)
    if ds.any (fun gd => Risch.AlgC.M2.degWK s gd.2 != 0) then .notPrin
    else
      match hf : R2.finite inp.C.atInf with
      | none => .noOrder
      | some (Bs, mcs) =>
        let hAK := checkAccept_runK ι hA
        let bp := baseSearchK CK (mapC_shape ι hn hl).1 (mapC_shape ι hn hl).2 hAK
        haveI := bp.hw
        haveI : Fact (Irreducible (CM.mapC bp.ι CK).toPolyK) := ⟨irr_mapC_of_acceptK bp.ι hAK⟩
        let Nks := ds.map fun gd =>
          Risch.GC.C6c.D5.ordAtC (Risch.GC.K.degOnePrimeNF (presField bp.w)) bp.ι
            (Risch.GK.C4.FDk (presField w)).toIrrCert CK hAK s (suppFacts_runK hA hn hl hd i w h hr hf)
            bp.xA bp.yA (aOfY (CM.mapC bp.ι CK) (CM.mapB bp.ι BK) bp.xA bp.yA)
            (baseSearchK_spec CK (mapC_shape ι hn hl).1 (mapC_shape ι hn hl).2 hAK).1 gd.2
        if Nks.all Option.isSome then
          let N := (Nks.map (·.getD 1)).foldl Nat.lcm 1
          let s' := liftSuppC CK s
            ((ds.map fun gd => precNC CK BK BiK δ s (Risch.AlgC.M1.Mults.smul (N : ℤ) gd.2)).foldl max 0)
          let us := ds.map fun gd => (prinOfC CK BK mcK BiK δ s' (Risch.AlgC.M1.Mults.smul (N : ℤ) gd.2)).map
            fun pc => aeltOfBKK dR w inp.C.n BK pc.u (piPow (s'.fins.map (·.π)) pc.aexp)
          if us.all Option.isSome then .ok m N (ds.map (·.1)) (us.map (·.getD default)) else .notPrin
        else .noOrder

/-- **`rbAtC1K`** (C6c-5-D4a over `K`, as `rbAtC0K`): a factor nonlinear over `K` whose presentation passes goes to
`rbFactorC1K`; a linear factor gives an empty `ok`; otherwise `noOrder` (unreachable under `PresComplete`). -/
def rbAtC1K (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (δ : List ℤ) (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) (i : ℕ) : Risch.GK.M2.RBOut K :=
  let Rs := Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)
  if hc : Risch.GK.C6a.resOkC inp.C B mc (remC inp B mc) i then
    rbFactorC1K inp B mc Bi mci δ hA hn hl hd i _ hc.2
  else if (Rs.getD i 0).natDegree ≤ 1 then .ok 1 1 [] [] else .noOrder

/-- **`rbCoreC1K`** (C6c-5-D4b over `K` up to the tail, as `rbCoreC0K`). -/
def rbCoreC1K (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (δ : List ℤ) (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) : RBCoreOut K :=
  let Rs := Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)
  match Risch.GK.M2.psiOf Rs with
  | none => .refused
  | some cs =>
    let outs := (List.range Rs.length).map (rbAtC1K inp B mc Bi mci δ hA hn hl hd)
    if outs.any Risch.GK.M2.RBOut.isNoOrder then .refused
    else if outs.any Risch.GK.M2.RBOut.isNotPrin then .notElem
    else .blocks (logBlocksC0K Rs cs (outs.map Risch.GK.M2.RBOut.mOf) (outs.map Risch.GK.M2.RBOut.NOf)
      (outs.map Risch.GK.M2.RBOut.gsOf) (outs.map Risch.GK.M2.RBOut.usOf))

/-- **`rbBranchC1K`** (C6c-5-D4b over `K`): the root-block run at genus ≥ 1, finished by the tail. -/
def rbBranchC1K (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (δ : List ℤ) (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) : AlgResult2K K inp :=
  match rbCoreC1K inp B mc Bi mci δ hA hn hl hd with
  | .refused => .refused .outOfScope
  | .notElem => .notElementary
  | .blocks lb => finishC inp B mc δ lb

/-- **`logBranchC1K`: the log-part dispatch at genus ≥ 1 over `K`** (ℚ's `integrateMC1`, removed in ADR 0065 §28.59, past acceptance and the genus
test): zero residues ↦ `residueFreeC`; every residue in `K` ↦ `ratBranchC1Ks`; otherwise ↦ `rbBranchC1K`. -/
def logBranchC1K (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (δ : List ℤ) (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) : AlgResult2K K inp :=
  if Risch.GK.C4.resZeroC inp.C B mc (remC inp B mc) then residueFreeC inp B mc δ
  else if Risch.GK.C4.resRatC inp.C B mc (remC inp B mc) then ratBranchC1Ks inp B mc Bi mci δ hA hn hl
  else rbBranchC1K inp B mc Bi mci δ hA hn hl hd

end Risch.GK.C6c
