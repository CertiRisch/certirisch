import Risch.GK.C6c5.SemCases1
import Risch.GK.C6c.SemComp
import Risch.Algebraic.Generic.AlgC.M2.Defs
import Risch.Algebraic.Generic.AlgC.M2.RB.RBNotElemAux

/-!
# ADR 0065 GK group 5 (over a constant field `K`): `ratBranchC1K` refuses only on a failing base point

Port of the old run's `Risch/GC/C6c5/Refused.lean` (removed in ADR 0065 §28.59)'s `ratBranchC1_ne_refused`, over `K` (decision 1): by `ratBranchC1K_refused` a
refusal needs a missing residue divisor or a failed support re-check (both excluded by `resSharedK_spec` under
`resRatC`), a base point failing `baseCheckC` (excluded by hypothesis: the base point is the run's witness, checked
here), or a coordinate where `ordAtC` does not answer (excluded by S5 `ordAtC_isSome`: the pair passes `checkMaxAt`
(`checkMaxAt_of_checkSuppK`), each coordinate divisor passes `checkMults` (`resSharedK_spec`, `checkMults_divMults`),
the degree gate has passed, and `mc.one.length ≤ n`). Internal, unsigned.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GK.C6c

open CompPoly Risch Risch.GC Risch.AlgCK Risch.GK.GCInt
open Risch.GC.K (DegOnePrimeSystem)
open scoped Differential Risch

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K] [PresComplete K]

/-- **`ratBranchC1K` never refuses** on the run's path (a curve `absIrrDecide` accepts with these certificates, so
`mc.one.length ≤ n` by `absIrrDecide_one_length`; `checkAccept`, valid shape, `den ≠ 0`, `resRatC`) at a base point
that passes `baseCheckC`. -/
theorem ratBranchC1K_ne_refused (inp : AlgInputK K) {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K}
    {mci : MaxCert K} {δ : List ℤ} (hacc : R2.absIrrDecide inp.C = .accept B mc Bi mci δ)
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0)
    (hrat : Risch.GK.C4.resRatC inp.C B mc (remC inp B mc) = true) {K' : Type} [Field K'] [DecidableEq K']
    [CharZero K'] (D' : DegOnePrimeSystem K') (ι : K →+* K') (xA yA : K')
    (hbase : Risch.GC.C6c.Srch.baseCheckC (CM.mapC ι inp.C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA
      (Risch.GC.C6c.Srch.aOfY (CM.mapC ι inp.C) (CM.mapB ι B) xA yA) = true) (why : Risch.AlgC.AlgRefuse) :
    ratBranchC1K inp B mc Bi mci δ hA D' ι xA yA ≠ .refused why := by
  let _ : Differential K := ⟨0⟩
  have : Fact (∀ c : K, c′ = 0) := ⟨fun _ => rfl⟩
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irr_of_accept hA⟩
  have : Fact (Irreducible (CM.mapC ι inp.C).toPolyK) := ⟨irr_mapC_of_acceptK ι hA⟩
  have hone := Risch.GC.C6c.absIrrDecide_one_length inp.C hacc
  intro h
  have hB := checkMax_of_acceptK hA
  have hg : (gC inp B mc).d ≠ 0 := hd
  obtain ⟨hVm, hR⟩ := Risch.GK.C4.hermC_V hB (gC inp B mc) hg
  obtain ⟨sh, Bs, mcs, hres, -, hBs, hmcs, -, -, hsupp, hmults, -⟩ :=
    Risch.GK.C4.resSharedK_spec hB hn hl (remC inp B mc) hR hVm hrat
  have hres' : Risch.GK.C4.resSharedK inp.C B mc (remC inp B mc) = some sh := hres
  subst hBs hmcs
  rcases ratBranchC1K_refused inp B mc Bi mci δ hA D' ι xA yA why h with hnone | ⟨sh', hsh', hdeg, hcase⟩
  · rw [hres'] at hnone; cases hnone
  rw [hres', Option.some.injEq] at hsh'
  subst hsh'
  rcases hcase with hcs | hb | ⟨hcs, hbase', gd, hgd, hnone⟩
  · rw [hsupp] at hcs; cases hcs
  · rw [hbase] at hb; cases hb
  · rw [← Option.not_isSome_iff_eq_none] at hnone
    apply hnone
    obtain ⟨Δ, hjΔ, -, hg2⟩ := mem_coordDivs hgd
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 (List.of_mem_zip hjΔ).2
    refine Risch.GC.C6c.D5.ordAtC_isSome D' ι (Risch.GK.C4.Sk K) inp.C hA sh.s _ xA yA _ hbase' gd.2.2
      (Risch.GC.C4.checkMaxAt_of_checkSuppK hcs) ?_ (hdeg gd hgd) hone
    rw [hg2]
    exact Risch.AlgC.M2.checkMults_divMults sh.s _ _ (hmults j)

end Risch.GK.C6c
