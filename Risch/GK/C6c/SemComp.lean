import Risch.GK.C6c.SemSound

/-!
# ADR 0065 GK group 5 (over a constant field `K`): `ratBranchC0K` refuses only out of scope

Port of the rational half of `Risch/GC/C6c/RunARef.lean` (`ratBranchC0_refused` with `resDivC_spec_hermC`), over `K`:
the branch refuses only when `resDivK` is `none` (`ratBranchC0K_refused`), which `resSharedK_spec` excludes on an
accepted curve of valid shape with a nonzero denominator and every residue in `K`. Internal, unsigned.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GK.C6c

open CompPoly Risch Risch.GC Risch.AlgCK Risch.GK.GCInt
open scoped Differential Risch

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K] [PresComplete K]

/-- **`ratBranchC0K` never refuses** on the run's path (accepted curve of valid shape, `den ≠ 0`, `resRatC`). -/
theorem ratBranchC0K_ne_refused (inp : AlgInputK K) {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K}
    {mci : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0)
    (hrat : Risch.GK.C4.resRatC inp.C B mc (remC inp B mc) = true) (why : Risch.AlgC.AlgRefuse) :
    ratBranchC0K inp B mc Bi δ ≠ .refused why := by
  let _ : Differential K := ⟨0⟩
  have : Fact (∀ c : K, c′ = 0) := ⟨fun _ => rfl⟩
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irr_of_accept hA⟩
  intro h
  have hnone := ratBranchC0K_refused inp B mc Bi δ why h
  have hB := checkMax_of_acceptK hA
  have hg : (gC inp B mc).d ≠ 0 := hd
  obtain ⟨hVm, hR⟩ := Risch.GK.C4.hermC_V hB (gC inp B mc) hg
  obtain ⟨sh, -, -, hres, -⟩ := Risch.GK.C4.resSharedK_spec hB hn hl (remC inp B mc) hR hVm hrat
  have hres' : Risch.GK.C4.resSharedK inp.C B mc (remC inp B mc) = some sh := hres
  rw [Risch.GK.C4.resDivK, hres'] at hnone
  cases hnone

end Risch.GK.C6c
