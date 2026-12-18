import Risch.GC.C6c.SemTail4
import Risch.GC.C6c.SemLiou
import Risch.GC.C6c.SemLiouDeg
import Risch.GC.C6c.SemLiouDesc

/-!
# ADR 0065 C6c-6, toward S13: C4b's `notElementary` answers, on the input and on a remainder

* `notElem_of_rf`: if `residueFreeC` answers `notElementary` and `g` has zero residue at every `DPlace`, `g` has no
  elementary integral: S6 (`elementary_iff_of_residueFree_C`) gives an antiderivative in `L`, S7
  (`antideriv_descentC`) one in `FF C`, hence of the Hermite remainder, and C6c-1's S3 (`residueFreeC_complete`) an
  `integral` answer.
* `tail_notElem`: the same on the remainder `g − Σ blocks` (`gVal_remBlocksPC`, `eVal_bReduce_PC`), with
  `hasElem_sub_blocks` (subtracting the blocks keeps elementary integrability).
* `deg_zero_of_principalRel`: a principal divisor has degree `0` (`deg_divOf`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField
open scoped Differential Risch

local instance instFactMonicSS2 (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

section NotElem

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

/-- **C4b's `notElementary` on a residue-free integrand holds.** -/
theorem notElem_of_rf {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) (h : residueFreeC inp B mc δ = .notElementary) (R : AlgReal inp Ck L)
    (h0 : ∀ p : DPlace Ck L, p.res R.gVal = 0) : ¬ HasElementaryIntegralAnyConstants L R.gVal := by
  intro hel
  have hv := (elementary_iff_of_residueFree_C hC hA R h0).1 hel
  have hgv : R.gVal = M1.embR R (gF inp) := by rw [embR_eq_phiC R hC, phiC_gF R hC]
  rw [hgv] at hv
  obtain ⟨w, hw⟩ := antideriv_descentC hC R (gF inp) hv
  have hB := checkMax_of_accept hA
  have hg : (gC inp B mc).d ≠ 0 := hd
  obtain ⟨hval, -⟩ := herm_sound (C3.checkHerm_hermC hB (gC inp B mc) hg)
  obtain ⟨a, ha⟩ := (residueFreeC_complete inp hA hC.hn hC.hl hd).2
    ⟨w - BElt.val inp.C B (C3.hermC inp.C B (gC inp B mc)).h, by
      rw [Derivation.map_sub, hw, ← gC_val inp hB, hval]
      ring⟩
  rw [ha] at h
  cases h

/-- **C4b's `notElementary` on the remainder after log blocks holds**, if the remainder is residue-free. -/
theorem tail_notElem {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) (bs : List (PQ × List (PQ × AElt))) (R : AlgReal inp Ck L)
    (hblk : ∀ b ∈ bs, ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0)
    (hlen : ∀ b ∈ bs, ∀ cu ∈ b.2, cu.2.num.length ≤ inp.C.n)
    (h0 : ∀ p : DPlace Ck L, p.res (R.gVal - (bs.map (blockVal R)).sum) = 0)
    (h : residueFreeC (M1.remIn inp (bReduce (M4.P8.remBlocksP inp bs))) B mc δ = .notElementary) :
    ¬ HasElementaryIntegralAnyConstants L R.gVal := by
  obtain ⟨hd', hv⟩ := gVal_remBlocksPC hC hd bs R hblk hlen
  obtain ⟨hbd, hbv⟩ := eVal_bReduce_PC R hC _ hd'
  have hg : (R.toRem (bReduce (M4.P8.remBlocksP inp bs))).gVal = R.gVal - (bs.map (blockVal R)).sum := by
    rw [gVal_remIn_PC R hC, hbv, ← gVal_remIn_PC R hC, hv]
  have : Fact (Irreducible (M1.remIn inp (bReduce (M4.P8.remBlocksP inp bs))).C.toPolyK) := ‹_›
  have h1 := notElem_of_rf (inp := M1.remIn inp (bReduce (M4.P8.remBlocksP inp bs))) hC hA hbd h
    (R.toRem (bReduce (M4.P8.remBlocksP inp bs))) (fun p => by rw [hg]; exact h0 p)
  rw [hg, hasElem_sub_blocks] at h1
  exact h1

end NotElem

/-- A principal divisor has degree `0`. -/
lemma deg_zero_of_principalRel {K : Type} [Field K] [DecidableEq K] [CharZero K] {C : Curve K}
    [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K}
    {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true) {D : Risch.GC.K.Divisor C} {a : FF C}
    (h : Risch.GC.K.PrincipalRel C D 0 a) : C5c.Divisor.deg C D = 0 := by
  have h1 := C5c.deg_divOf hA h.1
  rwa [C5c.divOf_of_principalRel h, sub_zero] at h1

end Risch.GC.C6c
