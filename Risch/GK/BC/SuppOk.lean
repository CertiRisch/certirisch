import Risch.GK.BC.ResDivKSep
set_option linter.unusedSectionVars false
open Polynomial CompPoly Risch.GC Risch.AlgC IsDedekindDomain
open Risch.AlgC (IrrCertSystem FactorSystem FactorDeliverable)
namespace Risch.GK.BC
variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K] [CharZero K]
variable (φ : K₀ →+* K) {W : Type} [Inhabited W]
  {W₀ : Type} [Inhabited W₀]
lemma plK_ws (S : IrrCertSystem K W) (Fs : FactorSystem K) (z : Risch.GC.K.FibreWK K₀ W₀ × List ℤ)
    (πj : Poly K) :
    (b2_H φ S Fs z πj).map Prod.fst =
      (plK φ Fs z πj).map fun a => (PlaceWK.bcAt φ) S (z.1.places.getD a.1 default) a.2 πj := by
  unfold b2_H plK
  rw [List.map_flatMap, List.map_flatMap]
  conv_lhs => rw [← List.zipIdx_map_fst 0 (z.1.places.zip z.2), List.flatMap_map]
  refine List.flatMap_congr fun pr hpr => ?_
  rw [List.map_map, List.map_map]
  obtain ⟨-, hi, hx⟩ := List.mem_zipIdx hpr
  have hp : z.1.places.getD pr.2 default = pr.1.1 := by
    rw [hx]; simp only [Nat.sub_zero]
    rw [List.getElem_zip, List.getD_eq_getElem]
  refine List.map_congr_left fun μk _ => ?_
  show (PlaceWK.bcAt φ) S pr.1.1 μk πj = (PlaceWK.bcAt φ) S (z.1.places.getD pr.2 default) μk πj
  rw [hp]

lemma plK_sorted (Fs : FactorSystem K) (z : Risch.GC.K.FibreWK K₀ W₀ × List ℤ) (πj : Poly K) :
    ((plK φ Fs z πj).map Prod.fst).Pairwise (· ≤ ·) := by
  unfold plK
  rw [List.map_flatMap, List.pairwise_flatMap]
  refine ⟨fun pr _ => ?_, ?_⟩
  · rw [List.map_map]
    simp only [Function.comp_def]
    exact List.pairwise_map.2 (List.Pairwise.imp (fun _ => le_rfl) (List.pairwise_of_forall (fun _ _ => trivial)))
  · have h := List.pairwise_lt_range' (s := 0) (n := (z.1.places.zip z.2).length)
    rw [← List.zipIdx_map_snd 0 (z.1.places.zip z.2), List.pairwise_map] at h
    refine h.imp fun {a b} hab x hx y hy => ?_
    simp only [List.map_map, List.mem_map, Function.comp_apply] at hx hy
    obtain ⟨_, -, rfl⟩ := hx
    obtain ⟨_, -, rfl⟩ := hy
    exact hab.le

lemma mem_plK {Fs : FactorSystem K} {z : Risch.GC.K.FibreWK K₀ W₀ × List ℤ} {πj : Poly K}
    {a : ℕ × Poly K} (ha : a ∈ plK φ Fs z πj) :
    a.1 < z.1.places.length ∧ a.2 ∈ b2_facs Fs ((CM.pm φ) (z.1.places.getD a.1 default).μ) ∧
      b2_piOf φ Fs z.1.π (z.1.places.getD a.1 default).α a.2 = πj := by
  unfold plK at ha
  obtain ⟨pr, hpr, ha⟩ := List.mem_flatMap.1 ha
  obtain ⟨μk, hμk, rfl⟩ := List.mem_map.1 ha
  obtain ⟨hm, hp⟩ := List.mem_filter.1 hμk
  rw [decide_eq_true_eq] at hp
  obtain ⟨-, hi, hx⟩ := List.mem_zipIdx hpr
  simp only [Nat.zero_add, Nat.sub_zero, List.length_zip] at hi hx
  have hg : z.1.places.getD pr.2 default = pr.1.1 := by
    rw [hx, List.getElem_zip, List.getD_eq_getElem]
  refine ⟨by omega, ?_, ?_⟩ <;> simp only [hg] <;> assumption

end Risch.GK.BC
