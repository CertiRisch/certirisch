import Risch.GK.C6c.SemLiouDesc
import Risch.GC.C6c.SemSound4
import Risch.AlgC.M2.RB.LogBlocks
import Risch.GK.M2.RB.RemTailNE

/-!
# ADR 0065 GK group 5 (over a constant field `K`): the tail of the generalized rational branch

Ported from `Risch/GC/C6c/SemSound2.lean` (`notElem_of_rf`, `tail_notElem`) and `Risch/GC/C6c/SemTail1.lean`
(S11 `ratTail_residueFree`), over `K` (ADR 0065 §28.49–§28.52, route R). Internal, unsigned.

* `notElem_of_rfK`, `tail_notElemK`: C4b's `notElementary` on a residue-free integrand (or remainder) holds (S6, S7
  over `K`, `residueFreeC_completeK`);
* **`ratTail_residueFreeK`** (S11 by coordinates, decision 1): in `ratBranchC0K`'s final branch, `g` minus the block
  `(z, [(basisⱼ·gⱼ/m, uⱼ)]ⱼ)` has zero residue at every `DPlace`: over a place `Q` (index `e`) `res_p(g) = e·q` with
  `Δⱼ(Q) = m·coordQ(q)ⱼ` (S1), and the block's residue is `Σⱼ basisⱼ·(gⱼ/m)·e·(Δⱼ/gⱼ)(Q) = e·Σⱼ basisⱼ·coordQ(q)ⱼ = e·q`
  (`coordQ_sum_basis`; zero coordinates are skipped and contribute `0`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GK.C6c

open Polynomial CompPoly Risch Risch.GC Risch.AlgCK Risch.GK.GCInt
open Risch.GCInt (DPlace)
open Risch.GC.C6c (liftSuppC precNC prinOfC liftSuppC_spec prinOfC_sound dover_gen wdivFun_zeroOnK)
open Risch.AlgC.M2 (scaleOf divMults degWK)
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K] [PresComplete K]
variable [Differential K] [Fact (∀ c : K, c′ = 0)]

local instance instFactMonicST1 (C : Curve K) : Fact C.toPolyK.Monic := ⟨Risch.GK.GCInt.monic_toPolyK C⟩

/-! ## Lists -/

lemma zip_map_self {α β : Type*} (f : α → β) : ∀ l : List α, l.zip (l.map f) = l.map fun a => (a, f a)
  | [] => rfl
  | a :: l => by simp [zip_map_self f l]

/-- A sum over `coordDivs` of the map of `f` is the sum over all coordinates, zero coordinates giving `0`. -/
lemma sum_coordDivs {M : Type*} [AddCommMonoid M] (f : Fin (ClassCBase.d K) → Mults)
    (F : Fin (ClassCBase.d K) × ℕ × Mults → M) (G : Fin (ClassCBase.d K) → M)
    (hF : ∀ j, multsZero (f j) = false → F (j, scaleOf (f j), divMults (scaleOf (f j)) (f j)) = G j)
    (hG : ∀ j, multsZero (f j) = true → G j = 0) :
    ((coordDivs (K := K) ((List.finRange (ClassCBase.d K)).map f)).map F).sum = ∑ j, G j := by
  rw [Fin.sum_univ_def, coordDivs]
  have hz : ((List.finRange (ClassCBase.d K)).zip ((List.finRange (ClassCBase.d K)).map f)) =
      (List.finRange (ClassCBase.d K)).map fun j => (j, f j) := zip_map_self f _
  rw [hz]
  generalize List.finRange (ClassCBase.d K) = l
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.map_cons, List.filterMap_cons, List.sum_cons]
    by_cases h : multsZero (f j) = true
    · simp only [h, if_true]; rw [ih, hG j h, zero_add]
    · simp only [Bool.not_eq_true] at h
      simp only [h, Bool.false_eq_true, if_false, List.map_cons, List.sum_cons]
      rw [ih, hF j h]

omit [DecidableEq K] [CharZero K] [ClassCBase K] [PresComplete K] [Differential K] [Fact (∀ c : K, c′ = 0)] in
/-- A divisor with all multiplicities `0` is `0` at every place. -/
lemma wdivFun_multsZero {C : Curve K} [DecidableEq K] [Fact (Irreducible C.toPolyK)] (s : Risch.GC.K.WSuppK K Unit)
    (m : Mults) (h : multsZero m = true) (Q : Risch.GC.K.Place C) : Risch.GC.K.wdivFun C s m Q = 0 := by
  classical
  simp only [multsZero, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨hf, hi⟩ := h
  rcases Q with v | w
  · simp only [Risch.GC.K.wdivFun]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨wk, hwk, rfl⟩ := List.mem_map.1 hx
    obtain ⟨fm, hfm, hwk'⟩ := List.mem_flatMap.1 hwk
    have h2 : wk.2 ∈ fm.2 := (List.of_mem_zip hwk').2
    have h3 : fm.2 ∈ m.fin := (List.of_mem_zip hfm).2
    split_ifs <;> simp [hf _ h3 _ h2]
  · simp only [Risch.GC.K.wdivFun]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨wk, hwk, rfl⟩ := List.mem_map.1 hx
    have h2 : wk.2 ∈ m.inf := (List.of_mem_zip hwk).2
    split_ifs <;> simp [hi _ h2]

omit [CharZero K] [ClassCBase K] [PresComplete K] [Differential K] [Fact (∀ c : K, c′ = 0)] in
lemma wdivFun_scale_divMultsK (C : Curve K) [CharZero K] [Fact (Irreducible C.toPolyK)] (s : Risch.GC.K.WSuppK K Unit)
    (Δ : Mults) (Q : Risch.GC.K.Place C) :
    Risch.GC.K.wdivFun C s Δ Q = (scaleOf Δ : ℤ) * Risch.GC.K.wdivFun C s (divMults (scaleOf Δ) Δ) Q := by
  conv_lhs => rw [← Risch.AlgC.M2.scaleM_divMults Δ]
  exact Risch.GC.K.wdivFun_scaleM (C := C) _ _ _ _

section NotElem

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L]

/-- **C4b's `notElementary` on a residue-free integrand holds** (over `K`). -/
theorem notElem_of_rfK {inp : AlgInputK K} [Fact (Irreducible inp.C.toPolyK)] (hC : CHypK inp.C) {B : OrderBasis K}
    {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) (h : residueFreeC inp B mc δ = .notElementary) (R : AlgRealK inp Ck L)
    (h0 : ∀ p : DPlace Ck L, p.res R.gVal = 0) : ¬ HasElementaryIntegralAnyConstants L R.gVal := by
  intro hel
  have hv := (elementary_iff_of_residueFree_K R hC h0).1 hel
  rw [← phiK_gF R hC] at hv
  obtain ⟨w, hw⟩ := antideriv_descentK hC R (gFK inp) hv
  have hB := checkMax_of_acceptK hA
  have hg : (gC inp B mc).d ≠ 0 := hd
  obtain ⟨hval, -⟩ := herm_sound (Risch.GK.C3.checkHerm_hermC hB (gC inp B mc) hg)
  obtain ⟨a, ha⟩ := (residueFreeC_completeK inp hA hC.hn hC.hl hd).2
    ⟨w - BElt.val inp.C B (Risch.GK.C3.hermC inp.C B (gC inp B mc)).h, by
      rw [Derivation.map_sub, hw, ← gC_valK inp hB, hval]
      ring⟩
  rw [ha] at h
  cases h

/-- **C4b's `notElementary` on the remainder after log blocks holds** (over `K`), if the remainder is
residue-free. -/
theorem tail_notElemK {inp : AlgInputK K} [Fact (Irreducible inp.C.toPolyK)] (hC : CHypK inp.C) {B : OrderBasis K}
    {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hd : inp.den ≠ 0)
    (bs : List (Poly K × List (Poly K × AEltK K))) (R : AlgRealK inp Ck L)
    (hblk : ∀ b ∈ bs, ∀ ρ ∈ rootsZK Ck b.1, ∀ cu ∈ b.2, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0)
    (hlen : ∀ b ∈ bs, ∀ cu ∈ b.2, cu.2.num.length ≤ inp.C.n)
    (h0 : ∀ p : DPlace Ck L, p.res (R.gVal - (bs.map (blockValK R)).sum) = 0)
    (h : residueFreeC (Risch.GK.M1.remIn inp (Risch.GK.M2.bReduce (Risch.GK.M4.P8.remBlocksP inp bs))) B mc δ =
      .notElementary) :
    ¬ HasElementaryIntegralAnyConstants L R.gVal := by
  obtain ⟨hd', hv⟩ := gVal_remBlocksPC hC hd bs R hblk hlen
  obtain ⟨hbd, hbv⟩ := eVal_bReduce_PC R hC _ hd'
  have hg : (R.toRem (Risch.GK.M2.bReduce (Risch.GK.M4.P8.remBlocksP inp bs))).gVal =
      R.gVal - (bs.map (blockValK R)).sum := by
    rw [gVal_remIn_PC R hC, hbv, ← gVal_remIn_PC R hC, hv]
  have : Fact (Irreducible (Risch.GK.M1.remIn inp
    (Risch.GK.M2.bReduce (Risch.GK.M4.P8.remBlocksP inp bs))).C.toPolyK) := ‹_›
  have h1 := notElem_of_rfK (inp := Risch.GK.M1.remIn inp (Risch.GK.M2.bReduce (Risch.GK.M4.P8.remBlocksP inp bs)))
    hC hA hbd h (R.toRem (Risch.GK.M2.bReduce (Risch.GK.M4.P8.remBlocksP inp bs))) (fun p => by rw [hg]; exact h0 p)
  rw [hg, Risch.GK.M2.hasElem_sub_blocks] at h1
  exact h1

end NotElem

end Risch.GK.C6c
