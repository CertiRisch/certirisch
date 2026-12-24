import Risch.GK.C6c.SemTors2
import Risch.Algebraic.Generic.AlgC.M2.Defs
import Risch.Algebraic.Generic.AlgC.M2.RB.RBFactor
import Risch.Algebraic.Generic.AlgC.M2.RB.RBNotElemAux
import Risch.Algebraic.Generic.GCInt.Family

/-!
# ADR 0065 GK group 5 (over a constant field `K`): the generalized rational branch's gates under an elementary
integral

Ported from `Risch/GC/C6c/SemSound3.lean` (`ratCore`, `ratGate`, `ratPrin`), per coordinate (decision 1): for every
nonzero coordinate `(j, gⱼ, Δⱼ/gⱼ)` of `coordDivs`, an elementary integral makes `D₁ = wdiv s (Δⱼ/gⱼ)` of degree `0`
(S1 by coordinates `resDivK_res`, S9 by coordinates `torsion_of_elementary_K`, `deg_divOf`), so the degree gate passes
(`deg_wdiv_eq_degWK`) and, at genus `0`, `D₁` is principal (CG-2 `principal_of_genus0`) and `prinOfC` answers on the
lifted support (`prinOfC_complete`, `precC_liftSuppC`). Internal, unsigned.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GK.C6c

open Polynomial CompPoly Risch Risch.GC Risch.AlgCK Risch.GK.GCInt
open Risch.GCInt (DPlace)
open Risch.GC.C6c (liftSuppC precNC prinOfC liftSuppC_spec precC_liftSuppC prinOfC_complete deg_zero_of_torsion
  deg_wdiv_eq_degWK)
open Risch.AlgC.M2 (scaleOf divMults degWK)
open scoped Differential Risch

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K] [PresComplete K]
variable [Differential K] [Fact (∀ c : K, c′ = 0)]

local instance instFactMonicSG (C : Curve K) : Fact C.toPolyK.Monic := ⟨Risch.GK.GCInt.monic_toPolyK C⟩

/-- A member of `coordDivs`: a coordinate `j` with its divisor's scale and scaled divisor. -/
lemma mem_coordDivs {Δs : List Mults} {gd : Fin (ClassCBase.d K) × ℕ × Mults} (h : gd ∈ coordDivs (K := K) Δs) :
    ∃ Δ, (gd.1, Δ) ∈ (List.finRange (ClassCBase.d K)).zip Δs ∧ gd.2.1 = scaleOf Δ ∧
      gd.2.2 = divMults (scaleOf Δ) Δ := by
  obtain ⟨jΔ, hjΔ, he⟩ := List.mem_filterMap.1 h
  split_ifs at he
  cases he
  exact ⟨jΔ.2, hjΔ, rfl, rfl⟩

/-- The coordinate divisors of `resDivK`: coordinate `j`'s is `resCoordK sh m j`. -/
lemma coord_of_resDivK {C : Curve K} {B : OrderBasis K} {mc : MaxCert K} {R : BElt K} {m : ℕ}
    {s : Risch.GC.K.WSuppK K Unit} {Δs : List Mults} (h : Risch.GK.C4.resDivK C B mc R = some (m, s, Δs))
    {j : Fin (ClassCBase.d K)} {Δ : Mults} (hj : (j, Δ) ∈ (List.finRange (ClassCBase.d K)).zip Δs) :
    ∃ sh, Risch.GK.C4.resSharedK C B mc R = some sh ∧ m = Risch.GK.C4.resDenK sh ∧ s = sh.s ∧
      Δ = Risch.GK.C4.resCoordK sh (Risch.GK.C4.resDenK sh) j := by
  obtain ⟨sh, hsh, rfl, rfl, rfl⟩ := Risch.GK.C4.resDivK_eq h
  refine ⟨sh, hsh, rfl, rfl, ?_⟩
  obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hj
  simp only [List.getElem_zip, List.getElem_map, List.getElem_finRange, Prod.mk.injEq] at hkeq
  obtain ⟨h1, h2⟩ := hkeq
  rw [← h2]
  congr 1

section Core

variable {inp : AlgInputK K} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L] (R : AlgRealK inp Ck L)
  [Fact (Irreducible inp.C.toPolyK)]

/-- **The branch's core, per coordinate.** Under an elementary integral, every nonzero coordinate's scaled divisor
`D₁ = wdiv s (Δⱼ/gⱼ)` has degree `0` (with the support facts and the shape). -/
theorem ratCoreK (hC : CHypK inp.C) {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K}
    {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hd : inp.den ≠ 0)
    (hrat : Risch.GK.C4.resRatC inp.C B mc (remC inp B mc) = true) {m : ℕ} {s : Risch.GC.K.WSuppK K Unit}
    {Δs : List Mults} (hs : Risch.GK.C4.resDivK inp.C B mc (remC inp B mc) = some (m, s, Δs))
    (hel : HasElementaryIntegralAnyConstants L R.gVal) {gd : Fin (ClassCBase.d K) × ℕ × Mults}
    (hgd : gd ∈ coordDivs (K := K) Δs) :
    ∃ Bs mcs, Risch.GC.K.SuppFacts (Risch.GK.C4.Sk K) inp.C B mc Bs mcs s ∧
      Risch.GC.K.checkMults s gd.2.2 = true ∧
      ∃ D₁ : Risch.GC.K.Divisor inp.C, ⇑D₁ = Risch.GC.K.wdivFun inp.C s gd.2.2 ∧
        C5c.Divisor.deg inp.C D₁ = 0 := by
  have hB := checkMax_of_acceptK hA
  have hg : (gC inp B mc).d ≠ 0 := hd
  obtain ⟨hVm, hR⟩ := Risch.GK.C4.hermC_V hB (gC inp B mc) hg
  obtain ⟨Δ, hjΔ, hg1, hg2⟩ := mem_coordDivs hgd
  obtain ⟨sh, hsh, rfl, rfl, rfl⟩ := coord_of_resDivK hs hjΔ
  obtain ⟨sh', Bs, mcs, hres, -, -, -, -, -, hsupp, hmults, -⟩ :=
    Risch.GK.C4.resSharedK_spec hB hC.hn hC.hl (remC inp B mc) hR hVm hrat
  have hres' : Risch.GK.C4.resSharedK inp.C B mc (remC inp B mc) = some sh' := hres
  rw [hsh, Option.some.injEq] at hres'
  subst hres'
  have hsF : Risch.GC.K.SuppFacts (Risch.GK.C4.Sk K) inp.C B mc Bs mcs sh.s :=
    Risch.GC.K.checkSupp_facts inp.C hsupp
  set Δ := Risch.GK.C4.resCoordK sh (Risch.GK.C4.resDenK sh) gd.1
  have hm₁ := Risch.AlgC.M2.checkMults_divMults sh.s Δ (scaleOf Δ) (hmults gd.1)
  obtain ⟨D₁, hD₁⟩ := Risch.GC.K.wdiv_exists_of inp.C _ _ _ _ sh.s _ hsF hm₁
  rw [hg2]
  refine ⟨Bs, mcs, hsF, hm₁, D₁, hD₁, ?_⟩
  obtain ⟨D, hD⟩ := Risch.GC.K.wdiv_exists_of inp.C _ _ _ _ sh.s _ hsF (hmults gd.1)
  have hDs : ⇑(scaleOf Δ • D₁) = ⇑D := by
    funext Q
    rw [Finsupp.smul_apply, nsmul_eq_mul, congrFun hD₁ Q, congrFun hD Q]
    rw [show Risch.GK.C4.resCoordK sh (Risch.GK.C4.resDenK sh) gd.1 = Δ from rfl]
    conv_rhs => rw [← Risch.AlgC.M2.scaleM_divMults Δ]
    exact (Risch.GC.K.wdivFun_scaleM (C := inp.C) _ _ _ _).symm
  obtain ⟨N, hN, a, ha⟩ := torsion_of_elementary_K R hC hA gd.1 (Risch.GK.C4.resDenK sh) hel D
    (fun p Q e hpQ => by
      obtain ⟨q, hq, hw⟩ := resDivK_res R hC hA hd hrat hsh p Q e hpQ
      exact ⟨q, hq, by rw [congrFun hD Q]; exact hw gd.1⟩)
  rw [← DFunLike.coe_injective hDs] at ha
  exact deg_zero_of_torsion hA D₁ _ N (Risch.AlgC.M2.scaleOf_pos Δ) hN a ha

/-- **E2 per coordinate**: under an elementary integral the degree gate passes at every coordinate. -/
theorem ratGateK (hC : CHypK inp.C) {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K}
    {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hd : inp.den ≠ 0)
    (hrat : Risch.GK.C4.resRatC inp.C B mc (remC inp B mc) = true) {m : ℕ} {s : Risch.GC.K.WSuppK K Unit}
    {Δs : List Mults} (hs : Risch.GK.C4.resDivK inp.C B mc (remC inp B mc) = some (m, s, Δs))
    (hel : HasElementaryIntegralAnyConstants L R.gVal) {gd : Fin (ClassCBase.d K) × ℕ × Mults}
    (hgd : gd ∈ coordDivs (K := K) Δs) : degWK s gd.2.2 = 0 := by
  obtain ⟨Bs, mcs, hsF, hm₁, D₁, hD₁, hdeg⟩ := ratCoreK R hC hA hd hrat hs hel hgd
  rw [← deg_wdiv_eq_degWK (Risch.GK.C4.Sk K) inp.C s hsF _ hm₁ D₁ hD₁, hdeg]

/-- **E3 per coordinate**: under an elementary integral, at genus `0`, `prinOfC` answers on any support lifted far
enough. -/
theorem ratPrinK (hC : CHypK inp.C) {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K}
    {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hone : mc.one.length ≤ inp.C.n)
    (hg : C5c.genusC δ = 0) (hd : inp.den ≠ 0) (hrat : Risch.GK.C4.resRatC inp.C B mc (remC inp B mc) = true)
    {m : ℕ} {s : Risch.GC.K.WSuppK K Unit} {Δs : List Mults}
    (hs : Risch.GK.C4.resDivK inp.C B mc (remC inp B mc) = some (m, s, Δs))
    (hel : HasElementaryIntegralAnyConstants L R.gVal) {gd : Fin (ClassCBase.d K) × ℕ × Mults}
    (hgd : gd ∈ coordDivs (K := K) Δs) (Nl : ℕ) (hNl : precNC inp.C B Bi δ s gd.2.2 ≤ Nl) :
    (prinOfC inp.C B mc Bi δ (liftSuppC inp.C s Nl) gd.2.2).isSome := by
  obtain ⟨Bs, mcs, hsF, hm₁, D₁, hD₁, hdeg⟩ := ratCoreK R hC hA hd hrat hs hel hgd
  obtain ⟨-, φ, hφ⟩ := C5c.principal_of_genus0 hA hg D₁ hdeg
  obtain ⟨hs', hcm, hw, -⟩ := liftSuppC_spec (Risch.GK.C4.Sk K) inp.C s hsF Nl
  exact prinOfC_complete (Risch.GK.C4.Sk K) inp.C hA hone _ hs' _ (by rw [hcm]; exact hm₁)
    (precC_liftSuppC (Risch.GK.C4.Sk K) inp.C hA s hsF _ hm₁ _ hNl) ⟨D₁, φ, by rw [hw]; exact hD₁, hφ⟩

end Core

end Risch.GK.C6c
