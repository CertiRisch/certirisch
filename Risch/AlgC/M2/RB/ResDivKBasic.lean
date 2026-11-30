import Risch.AlgC.M2.RB.ResDivK
import Risch.AlgC.M1.ResDivSupp

/-!
# ADR 0058 part B, B3: `resDivNF`'s shape (towards M2-S19K)

At unit witnesses `resDivNF` is its computable core (`resDivNF_unit`); `1 ≤ m`; there are `deg Rᵢ`
multiplicity lists, each of the support's shape (`checkMults`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.NumField

variable (F : FactorDeliverable) (inp : AlgInput) (i : ℕ) [Fact (Irreducible (resField inp i).poly)]

lemma PlaceWK.mapWit_unit {K : Type} [Zero K] (g : Unit → Unit) (w : Risch.GC.K.PlaceWK K Unit) :
    PlaceWK.mapWit g w = w := by
  cases w; simp [PlaceWK.mapWit]

lemma FibreWK.mapWit_unit {K : Type} [Zero K] (g : Unit → Unit) (fw : Risch.GC.K.FibreWK K Unit) :
    FibreWK.mapWit g fw = fw := by
  cases fw
  simp only [FibreWK.mapWit]
  congr 1
  exact (List.map_congr_left fun w _ => PlaceWK.mapWit_unit g w).trans (List.map_id _)

lemma WSuppK.mapWit_unit {K : Type} [Zero K] (g : Unit → Unit) (s : Risch.GC.K.WSuppK K Unit) :
    WSuppK.mapWit g s = s := by
  cases s
  simp only [WSuppK.mapWit, FibreWK.mapWit_unit]
  congr 1
  exact (List.map_congr_left fun w _ => FibreWK.mapWit_unit g w).trans (List.map_id _)

/-- The cache changes nothing: `resDivNFC = resDivNFU`. -/
theorem resDivNFC_eq : resDivNFC F inp i = resDivNFU F inp i := by
  simp only [resDivNFC, resDivNFU, Risch.AlgC.FactorSystem.cached_eq]

/-- At unit witnesses `resDivNF` is `resDivNFU`. -/
theorem resDivNF_unit : resDivNF F Unit inp i = resDivNFU F inp i := by
  rw [resDivNF, dif_pos ⟨()⟩, WSuppK.mapWit_unit, resDivNFC_eq]

lemma resDivNFU_m : 1 ≤ (resDivNFU F inp i).1 := denLcmL_pos _

lemma resDivNFU_length :
    (resDivNFU F inp i).2.2.length = ((resFactors inp).getD i 0).natDegree := by
  simp [resDivNFU]

omit [Fact (Irreducible (resField inp i).poly)] in
lemma avgK_length {K : Type} [Field K] [DecidableEq K] [CharZero K] [Inhabited K] {W : Type}
    (S : IrrCertSystem K W) (Fs : FactorSystem K) {W₀ : Type} (n : ℕ) (hw : HermW)
    (z : Risch.GC.K.FibreWK ℚ W₀ × List ℤ) (πj : Poly K) :
    (avgK Fs n hw z πj).length = ((b2_H S Fs z πj).map Prod.fst).length := by
  simp [avgK, b2_H, List.length_flatMap]

omit [Fact (Irreducible (resField inp i).poly)] in
lemma zip_map_same {α β γ : Type*} (l : List α) (f : α → β) (g : α → γ) :
    (l.map f).zip (l.map g) = l.map fun a => (f a, g a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

omit [Fact (Irreducible (resField inp i).poly)] in
lemma flatMap_map_pair {α β γ : Type*} (Z : List α) (fs : α → List β) (h : α → β → γ) :
    Z.flatMap (fun z => (fs z).map (h z)) =
      (Z.flatMap fun z => (fs z).map fun b => (z, b)).map fun zb => h zb.1 zb.2 := by
  induction Z with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

lemma resDivNFU_checkMults (k : ℕ) (hk : k < ((resFactors inp).getD i 0).natDegree) :
    Risch.GC.K.checkMults (resDivNFU F inp i).2.1 ((resDivNFU F inp i).2.2.getD k default) = true := by
  have hl : k < (resDivNFU F inp i).2.2.length := by rw [resDivNFU_length]; exact hk
  rw [List.getD_eq_getElem _ _ hl]
  simp only [resDivNFU, List.getElem_map, List.getElem_range, b2_sK, b2_G]
  rw [flatMap_map_pair, flatMap_map_pair (h := fun z πj => avgK _ _ _ z πj), List.map_map, List.map_map]
  simp only [Risch.GC.K.checkMults, Bool.and_eq_true, beq_iff_eq, List.length_map, List.all_eq_true,
    and_true]
  refine ⟨trivial, fun fm hfm => ?_⟩
  rw [zip_map_same, List.mem_map] at hfm
  obtain ⟨zb, -, rfl⟩ := hfm
  simp only [Function.comp_apply, List.length_map]
  rw [avgK_length (F (resField inp i)).toIrrCert, List.length_map]

end Risch.AlgC.M2
