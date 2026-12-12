import Risch.AlgC.M4.P8.ResDivPK

/-!
# ADR 0062 P8-D3: `resDivPK`'s structure

The support places and the multiplicities of `resDivPK` are maps of one list of pairs (ℚ-place `w`, `Kᵢ`-factor `μₖ`)
(`tPK`), per `Kᵢ`-fibre (`uPK`): the place is `bcAt w μₖ πⱼ`, the entry is `m·crd_k(Tr(r_w mod μₖ)/deg μₖ)`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P8

open Polynomial CompPoly Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P6 Risch.NumField

lemma zip_map_self {α β : Type*} (l : List α) (f : α → β) : l.zip (l.map f) = l.map fun x => (x, f x) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

section Gen

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Inhabited K] {W₀ W : Type} [Inhabited W₀] [Inhabited W]

/-- The pairs (place, `K`-factor) of the `K`-fibre `πⱼ` over the ℚ-fibre `z`, in `b2_H`'s order. -/
def tPK (Fs : FactorSystem K) (z : Risch.GC.K.FibreWK ℚ W₀) (πj : Poly K) : List (Risch.GC.K.PlaceWK ℚ W₀ × Poly K) :=
  z.places.flatMap fun w => ((b2_facs Fs (mapP w.μ)).filter fun μk => decide (b2_piOf Fs z.π w.α μk = πj)).map
    fun μk => (w, μk)

lemma b2_H_tPK (S : IrrCertSystem K W) (Fs : FactorSystem K) (z : Risch.GC.K.FibreWK ℚ W₀) (πj : Poly K) :
    (b2_H S Fs (z, z.places.map fun _ => (0 : ℤ)) πj).map Prod.fst =
      (tPK Fs z πj).map fun a => PlaceWK.bcAt S a.1 a.2 πj := by
  unfold b2_H tPK
  rw [zip_map_self, List.flatMap_map, List.map_flatMap, List.map_flatMap]
  refine List.flatMap_congr fun w _ => ?_
  rw [List.map_map, List.map_map]; rfl

lemma avgInfK_tPK (Fs : FactorSystem K) (z : Risch.GC.K.FibreWK ℚ W₀) (r : Risch.GC.K.PlaceWK ℚ W₀ → PQ)
    (πj : Poly K) :
    M3.avgInfK Fs z (z.places.map r) πj =
      (tPK Fs z πj).map fun a => trK a.2 (nred a.2 (mapP (r a.1))) / (a.2.natDegree : K) := by
  unfold M3.avgInfK tPK
  rw [zip_map_self, List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun w _ => ?_
  rw [List.map_map]; rfl

lemma mem_tPK {Fs : FactorSystem K} {z : Risch.GC.K.FibreWK ℚ W₀} {πj : Poly K} {a : Risch.GC.K.PlaceWK ℚ W₀ × Poly K}
    (ha : a ∈ tPK Fs z πj) : a.1 ∈ z.places ∧ a.2 ∈ b2_facs Fs (mapP a.1.μ) ∧ b2_piOf Fs z.π a.1.α a.2 = πj := by
  unfold tPK at ha
  obtain ⟨w, hw, ha⟩ := List.mem_flatMap.1 ha
  obtain ⟨μk, hμk, rfl⟩ := List.mem_map.1 ha
  obtain ⟨hm, hp⟩ := List.mem_filter.1 hμk
  exact ⟨hw, hm, of_decide_eq_true hp⟩

lemma mem_tPK_of {Fs : FactorSystem K} {z : Risch.GC.K.FibreWK ℚ W₀} {w : Risch.GC.K.PlaceWK ℚ W₀} (hw : w ∈ z.places)
    {μk : Poly K} (hμk : μk ∈ b2_facs Fs (mapP w.μ)) : (w, μk) ∈ tPK Fs z (b2_piOf Fs z.π w.α μk) := by
  unfold tPK
  exact List.mem_flatMap.2 ⟨w, hw, List.mem_map.2 ⟨μk, List.mem_filter.2 ⟨hμk, decide_eq_true rfl⟩, rfl⟩⟩

end Gen

section Run

variable (F : FactorDeliverable) {W₀ : Type} [Inhabited W₀] (S₀ : IrrCertSystem ℚ W₀) (inp : AlgInput) (i N : ℕ)
  [Fact (Irreducible (resFieldP inp i).poly)]

/-- The (ℚ-fibre, `Kᵢ`-factor) pairs indexing `supportPK`'s finite fibres. -/
def uPK : List (Risch.GC.K.FibreWK ℚ W₀ × Poly (NF (resFieldP inp i))) :=
  (supportP F S₀ inp N).fins.flatMap fun z => (b2_facs (F (resFieldP inp i)) (mapP z.π)).map fun πj => (z, πj)

/-- The averaged value at a pair (ℚ-place, `Kᵢ`-factor), finite fibres. -/
def avgFinP (w : Risch.GC.K.PlaceWK ℚ W₀) (μk : Poly (NF (resFieldP inp i))) : NF (resFieldP inp i) :=
  trK μk (nred μk (mapP (resPolyFinP inp w))) / (μk.natDegree : NF (resFieldP inp i))

/-- The averaged value at a pair, the fibre at infinity. -/
def avgInfP (w : Risch.GC.K.PlaceWK ℚ W₀) (μk : Poly (NF (resFieldP inp i))) : NF (resFieldP inp i) :=
  trK μk (nred μk (mapP (resPolyInfP inp w))) / (μk.natDegree : NF (resFieldP inp i))

lemma resDivPK_s : (resDivPK F S₀ inp i N).2.1 = supportPK F (resFieldP inp i) S₀ inp N := rfl

lemma supportPK_fins : (supportPK F (resFieldP inp i) S₀ inp N).fins = (uPK F S₀ inp i N).map fun zb =>
    (⟨zb.2, (tPK (F (resFieldP inp i)) zb.1 zb.2).map fun a => PlaceWK.bcAt (F (resFieldP inp i)).toIrrCert a.1 a.2 zb.2,
      sepFK (F (resFieldP inp i)) inp.C.n (MaxCert.bc (mcPowP inp.C)) (zb.1, zb.1.places.map fun _ => (0 : ℤ)) zb.2⟩ :
      Risch.GC.K.FibreWK (NF (resFieldP inp i)) Unit) := by
  unfold supportPK uPK b2_G zeroOnK
  dsimp only
  rw [zip_map_self, List.flatMap_map, List.map_flatMap, List.map_flatMap]
  refine List.flatMap_congr fun z _ => ?_
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun πj _ => ?_
  simp only [Function.comp_apply]
  rw [b2_H_tPK]

lemma supportPK_inf_places : (supportPK F (resFieldP inp i) S₀ inp N).inf.places =
    (tPK (F (resFieldP inp i)) (supportP F S₀ inp N).inf (supportPK F (resFieldP inp i) S₀ inp N).inf.π).map
      fun a => PlaceWK.bcAt (F (resFieldP inp i)).toIrrCert a.1 a.2 (supportPK F (resFieldP inp i) S₀ inp N).inf.π := by
  unfold supportPK zeroOnK
  dsimp only
  rw [b2_H_tPK]

lemma resDivPK_length : (resDivPK F S₀ inp i N).2.2.length = ((resFactorsP inp).getD i 0).natDegree := by
  simp [resDivPK]

lemma resDivPK_mults_fin (k : ℕ) (hk : k < ((resFactorsP inp).getD i 0).natDegree) :
    ((resDivPK F S₀ inp i N).2.2.getD k default).fin = (uPK F S₀ inp i N).map fun zb =>
      (tPK (F (resFieldP inp i)) zb.1 zb.2).map fun a =>
        (((resDivPK F S₀ inp i N).1 : ℚ) * crdK (resFieldP inp i) (avgFinP inp i a.1 a.2) k).num := by
  have hl : k < (resDivPK F S₀ inp i N).2.2.length := by rw [resDivPK_length]; exact hk
  rw [List.getD_eq_getElem _ _ hl]
  simp only [resDivPK, List.getElem_map, List.getElem_range, uPK, List.map_flatMap, List.map_map]
  refine List.flatMap_congr fun z _ => List.map_congr_left fun πj _ => ?_
  simp only [Function.comp_apply]
  rw [avgInfK_tPK (F (resFieldP inp i)) z (resPolyFinP inp) πj, List.map_map]; rfl

lemma resDivPK_mults_inf (k : ℕ) (hk : k < ((resFactorsP inp).getD i 0).natDegree) :
    ((resDivPK F S₀ inp i N).2.2.getD k default).inf =
      (tPK (F (resFieldP inp i)) (supportP F S₀ inp N).inf (supportPK F (resFieldP inp i) S₀ inp N).inf.π).map fun a =>
        (((resDivPK F S₀ inp i N).1 : ℚ) * crdK (resFieldP inp i) (avgInfP inp i a.1 a.2) k).num := by
  have hl : k < (resDivPK F S₀ inp i N).2.2.length := by rw [resDivPK_length]; exact hk
  rw [List.getD_eq_getElem _ _ hl]
  simp only [resDivPK, List.getElem_map, List.getElem_range]
  rw [avgInfK_tPK, List.map_map]; rfl

lemma resDivPK_den_fin {zb : Risch.GC.K.FibreWK ℚ W₀ × Poly (NF (resFieldP inp i))} (hzb : zb ∈ uPK F S₀ inp i N)
    {a : Risch.GC.K.PlaceWK ℚ W₀ × Poly (NF (resFieldP inp i))} (ha : a ∈ tPK (F (resFieldP inp i)) zb.1 zb.2)
    {k : ℕ} (hk : k < ((resFactorsP inp).getD i 0).natDegree) :
    (crdK (resFieldP inp i) (avgFinP inp i a.1 a.2) k).den ∣ (resDivPK F S₀ inp i N).1 := by
  obtain ⟨z, hz, hzb⟩ := List.mem_flatMap.1 hzb
  obtain ⟨πj, hπj, rfl⟩ := List.mem_map.1 hzb
  unfold resDivPK
  apply M1.den_dvd_denLcmL
  simp only [List.mem_flatMap, List.mem_append, List.mem_flatten, List.mem_map, List.mem_range]
  refine ⟨avgFinP inp i a.1 a.2, Or.inl ⟨_, ⟨z, hz, πj, hπj, rfl⟩, ?_⟩, k, hk, rfl⟩
  rw [avgInfK_tPK]; exact List.mem_map.2 ⟨a, ha, rfl⟩

lemma resDivPK_den_inf {a : Risch.GC.K.PlaceWK ℚ W₀ × Poly (NF (resFieldP inp i))}
    (ha : a ∈ tPK (F (resFieldP inp i)) (supportP F S₀ inp N).inf (supportPK F (resFieldP inp i) S₀ inp N).inf.π)
    {k : ℕ} (hk : k < ((resFactorsP inp).getD i 0).natDegree) :
    (crdK (resFieldP inp i) (avgInfP inp i a.1 a.2) k).den ∣ (resDivPK F S₀ inp i N).1 := by
  unfold resDivPK
  apply M1.den_dvd_denLcmL
  simp only [List.mem_flatMap, List.mem_append, List.mem_flatten, List.mem_map, List.mem_range]
  refine ⟨avgInfP inp i a.1 a.2, Or.inr ?_, k, hk, rfl⟩
  rw [avgInfK_tPK]; exact List.mem_map.2 ⟨a, ha, rfl⟩

end Run

end Risch.AlgC.M4.P8
