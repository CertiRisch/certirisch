import Risch.GC.C6c.SemRes8
import Risch.GC.C6c.SemTorsCK

/-!
# ADR 0065 C6c-6, S9 and S10 (signed form): the structure argument

`torsion_of_elementary_CQ` (S9) is `torsion_of_elementary_CQ_of` with S1 (`resDivC_res`);
`torsion_of_elementary_CK` (S10) is `torsion_of_elementary_CK_of` with S2 (`resDivCK_res`) and the algebraicity of
the residues (`res_isAlgebraic_C`, at `P = Kᵢ`). Statements verbatim from draft v2.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField
open scoped Differential Risch

local instance instFactMonicSS1 (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

section Torsion

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

/-- **C6c-6-S9 `torsion_of_elementary_CQ`** (the structure argument, ℚ branch). If `g` has an elementary integral in a
realization, some positive multiple of the residue divisor `Δ` (`resDivC` of the Hermite remainder) is principal on
`C` (`trager_span_any` at `λ = id` on ℚ, S1, and the descent of `u` to `FF C`). -/
theorem torsion_of_elementary_CQ [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) (hrat : C4.resRatC inp.C B mc (remC inp B mc) = true) {m : ℕ}
    {s : Risch.GC.K.WSuppK ℚ (IrrCert × Option ZCert)} {Δ : Mults}
    (hs : C4.resDivC inp.C B mc (remC inp B mc) = some (m, s, Δ))
    (R : AlgReal inp Ck L) (hel : HasElementaryIntegralAnyConstants L R.gVal)
    (D : Risch.GC.K.Divisor inp.C) (hD : ⇑D = Risch.GC.K.wdivFun inp.C s Δ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ a, Risch.GC.K.PrincipalRel inp.C (N • D) 0 a :=
  torsion_of_elementary_CQ_of hC hA R hel (fun p Q e h => resDivC_res hC hA hd hrat hs R p Q e h) D hD

/-- **C6c-6-S10 `torsion_of_elementary_CK`** (the structure argument over `Kᵢ`; P8's `torsion_of_elementary_PK` for
class C). If `g` has an elementary integral, for each coordinate `k` some positive multiple of `D_k` (`resDivCK`) is
principal on `C_{Kᵢ}` (`trager_span_any` at `lamK`, S2, and the descent over `Kᵢ`). -/
theorem torsion_of_elementary_CK [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) (i : ℕ) (hi : i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length)
    (h2 : 2 ≤ ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree)
    [Fact (Irreducible (C6a.resFieldC inp.C B mc (remC inp B mc) i).poly)]
    [Fact (Irreducible (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))).toPolyK)] {m : ℕ}
    {s : Risch.GC.K.WSuppK (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)) Unit} {mDs : List Mults}
    (hs : C6a.resDivCK inp.C B mc (remC inp B mc) i = some (m, s, mDs)) (k : ℕ) (hk : k < mDs.length)
    (R : AlgReal inp Ck L) (hel : HasElementaryIntegralAnyConstants L R.gVal)
    (D : Risch.GC.K.Divisor (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))))
    (hD : ⇑D = Risch.GC.K.wdivFun (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) s
      (mDs.getD k default)) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ a, Risch.GC.K.PrincipalRel
      (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) (N • D) 0 a :=
  torsion_of_elementary_CK_of hC hA _ k R hel
    (fun τ p Q e h => resDivCK_res hC hA hd i hi h2 hs k hk R τ p Q e h)
    (res_isAlgebraic_C hC hA hd _ R) D hD

end Torsion

end Risch.GC.C6c
