import Risch.AlgC.M4.P8.ResDivPKStruct
import Risch.AlgC.M4.P7.ResDivFinThm

/-!
# ADR 0062 P8-D3: `resDivPK`'s entries

`checkMults` for each coordinate, and the entry at a listed `Kᵢ`-place: the place is `bcAt w μₖ πⱼ` for a ℚ-place `w`
of `supportP` and a factor `μₖ` of `μ_w`, and the entry is `m·crd_k(avg(w, μₖ))`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P8

open Polynomial CompPoly Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P6 Risch.NumField

variable (F : FactorDeliverable) {W₀ : Type} [Inhabited W₀] (S₀ : IrrCertSystem ℚ W₀) (inp : AlgInput) (i N : ℕ)
  [Fact (Irreducible (resFieldP inp i).poly)]

lemma zip_map_same {α β γ : Type*} (l : List α) (f : α → β) (g : α → γ) :
    (l.map f).zip (l.map g) = l.map fun x => (f x, g x) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

lemma resDivPK_checkMults (k : ℕ) (hk : k < ((resFactorsP inp).getD i 0).natDegree) :
    Risch.GC.K.checkMults (resDivPK F S₀ inp i N).2.1 ((resDivPK F S₀ inp i N).2.2.getD k default) = true := by
  simp only [Risch.GC.K.checkMults, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  rw [resDivPK_mults_fin F S₀ inp i N k hk, resDivPK_mults_inf F S₀ inp i N k hk, resDivPK_s, supportPK_fins,
    supportPK_inf_places, zip_map_same]
  refine ⟨⟨by simp, fun fm hfm => ?_⟩, by simp⟩
  obtain ⟨zb, -, rfl⟩ := List.mem_map.1 hfm
  simp

/-- **The entry at a listed finite `Kᵢ`-place.** -/
lemma resDivPK_entry_fin (k : ℕ) (hk : k < ((resFactorsP inp).getD i 0).natDegree) (a : ℕ)
    (ha : a < (supportPK F (resFieldP inp i) S₀ inp N).fins.length) (b : ℕ)
    (hb : b < ((supportPK F (resFieldP inp i) S₀ inp N).fins[a]).places.length) :
    ∃ z ∈ (supportP F S₀ inp N).fins, ∃ w ∈ z.places, ∃ μk ∈ b2_facs (F (resFieldP inp i)) (mapP w.μ),
      ((supportPK F (resFieldP inp i) S₀ inp N).fins[a]).π ∈ b2_facs (F (resFieldP inp i)) (mapP z.π) ∧
      b2_piOf (F (resFieldP inp i)) z.π w.α μk = ((supportPK F (resFieldP inp i) S₀ inp N).fins[a]).π ∧
      ((supportPK F (resFieldP inp i) S₀ inp N).fins[a]).places[b] =
        PlaceWK.bcAt (F (resFieldP inp i)).toIrrCert w μk ((supportPK F (resFieldP inp i) S₀ inp N).fins[a]).π ∧
      (((((resDivPK F S₀ inp i N).2.2.getD k default).fin.getD a []).getD b 0 : ℤ) : ℚ) =
        ((resDivPK F S₀ inp i N).1 : ℚ) * crdK (resFieldP inp i) (avgFinP inp i w μk) k := by
  have hu : a < (uPK F S₀ inp i N).length := by
    have := ha; rw [supportPK_fins, List.length_map] at this; exact this
  obtain ⟨zb, hzb⟩ : ∃ zb, zb = (uPK F S₀ inp i N)[a] := ⟨_, rfl⟩
  have hzbm : zb ∈ uPK F S₀ inp i N := hzb ▸ List.getElem_mem hu
  have hfa : (supportPK F (resFieldP inp i) S₀ inp N).fins[a] =
      (⟨zb.2, (tPK (F (resFieldP inp i)) zb.1 zb.2).map fun a =>
        PlaceWK.bcAt (F (resFieldP inp i)).toIrrCert a.1 a.2 zb.2,
        sepFK (F (resFieldP inp i)) inp.C.n (MaxCert.bc (mcPowP inp.C)) (zb.1, zb.1.places.map fun _ => (0 : ℤ)) zb.2⟩ :
        Risch.GC.K.FibreWK (NF (resFieldP inp i)) Unit) := by
    rw [List.getElem_of_eq (supportPK_fins F S₀ inp i N) ha, List.getElem_map, hzb]
  have hbt : b < (tPK (F (resFieldP inp i)) zb.1 zb.2).length := by
    have := hb; rw [hfa] at this; simpa using this
  obtain ⟨pr, hpr⟩ : ∃ pr, pr = (tPK (F (resFieldP inp i)) zb.1 zb.2)[b] := ⟨_, rfl⟩
  have hprm : pr ∈ tPK (F (resFieldP inp i)) zb.1 zb.2 := hpr ▸ List.getElem_mem hbt
  obtain ⟨z, hz, hzb'⟩ := List.mem_flatMap.1 hzbm
  obtain ⟨πj, hπj, rfl⟩ := List.mem_map.1 hzb'
  obtain ⟨hw, hμk, hpi⟩ := mem_tPK hprm
  have hπa : ((supportPK F (resFieldP inp i) S₀ inp N).fins[a]).π = πj := by rw [hfa]
  refine ⟨z, hz, pr.1, hw, pr.2, hμk, by rw [hπa]; exact hπj, by rw [hπa]; exact hpi, ?_, ?_⟩
  · have : ((supportPK F (resFieldP inp i) S₀ inp N).fins[a]).places[b] =
        PlaceWK.bcAt (F (resFieldP inp i)).toIrrCert pr.1 pr.2 πj := by
      simp only [List.getElem_of_eq (congrArg Risch.GC.K.FibreWK.places hfa) hb, List.getElem_map, hpr]
    rw [this, hπa]
  · have hfin := resDivPK_mults_fin F S₀ inp i N k hk
    have hdvd := resDivPK_den_fin F S₀ inp i N hzbm hprm hk
    have h1 : ((resDivPK F S₀ inp i N).2.2.getD k default).fin.getD a [] =
        (tPK (F (resFieldP inp i)) z πj).map fun a =>
          (((resDivPK F S₀ inp i N).1 : ℚ) * crdK (resFieldP inp i) (avgFinP inp i a.1 a.2) k).num := by
      rw [hfin, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hu), List.getElem_map, ← hzb]
    rw [h1, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hbt), List.getElem_map, ← hpr]
    rw [mul_comm ((resDivPK F S₀ inp i N).1 : ℚ)]
    exact M4.P7.num_mul_of_den_dvd _ _ hdvd

end Risch.AlgC.M4.P8
