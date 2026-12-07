import Risch.AlgC.M3.ResDivNF3Supp
import Risch.AlgC.M2.RB.ResDivKBasic
import Risch.AlgC.M2.RB.ResDivKRes
import Risch.AlgC.M2.RB.ResDivKDeg

/-!
# ADR 0060 stage S3: the shape of `resDivNF3` (M3-D15) — its fibres, multiplicities, denominators

Milestone 2's `resDivNFU_fins`/`_mults`/`_den_dvd`/`_checkMults` for K1's core `resDivNFU3'`, with the
fibre at infinity (its places, its multiplicities from the averaged residues `avgInfK`).
-/

set_option linter.unusedSectionVars false

open Polynomial CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.NumField

namespace Risch.AlgC.M3

lemma avgInfK_length {K : Type} [Field K] [DecidableEq K] [CharZero K] [Inhabited K] {W : Type}
    (S : IrrCertSystem K W) (Fs : FactorSystem K) {W₀ : Type} (z : Risch.GC.K.FibreWK ℚ W₀) (ms : List ℤ)
    (rs : List PQ) (hms : ms.length = z.places.length) (hrs : rs.length = z.places.length) (πj : Poly K) :
    (avgInfK Fs z rs πj).length = ((b2_H S Fs (z, ms) πj).map Prod.fst).length := by
  simp only [avgInfK, b2_H, List.length_map, List.length_flatMap]
  have hz1 : ∀ (l : List PQ) (hl : l.length = z.places.length) (g : Risch.GC.K.PlaceWK ℚ W₀ → ℕ),
      ((z.places.zip l).map fun p => g p.1).sum = (z.places.map g).sum := by
    intro l hl g
    rw [show (fun p : Risch.GC.K.PlaceWK ℚ W₀ × PQ => g p.1) = g ∘ Prod.fst from rfl, ← List.map_map,
      List.map_fst_zip (by omega)]
  have hz2 : ∀ (g : Risch.GC.K.PlaceWK ℚ W₀ → ℕ),
      ((z.places.zip ms).map fun p => g p.1).sum = (z.places.map g).sum := by
    intro g
    rw [show (fun p : Risch.GC.K.PlaceWK ℚ W₀ × ℤ => g p.1) = g ∘ Prod.fst from rfl, ← List.map_map,
      List.map_fst_zip (by omega)]
  exact (hz1 rs hrs (fun w => (List.filter (fun μk => decide (b2_piOf Fs z.π w.α μk = πj)) (b2_facs Fs (mapP w.μ))).length)).trans
    (hz2 _).symm

/-- The averaged residues at infinity, indexed by `plK`. -/
lemma avgInfK_plK {K : Type} [Field K] [DecidableEq K] [CharZero K] [Inhabited K]
    (Fs : FactorSystem K) {W₀ : Type} (z : Risch.GC.K.FibreWK ℚ W₀) (ms : List ℤ) (rs : List PQ)
    (hms : ms.length = z.places.length) (hrs : rs.length = z.places.length) (πj : Poly K) :
    avgInfK Fs z rs πj = (plK Fs (z, ms) πj).map fun a =>
      trK a.2 (nred a.2 (mapP (rs.getD a.1 0))) / (a.2.natDegree : K) := by
  have hzip : z.places.zip rs = ((z.places.zip ms).zipIdx).map fun pr => (pr.1.1, rs.getD pr.2 0) := by
    apply List.ext_getElem
    · simp [List.length_zip, hms, hrs]
    · intro n h1 h2
      simp only [List.getElem_zip, List.getElem_map, List.getElem_zipIdx, zero_add]
      rw [List.getD_eq_getElem]
  unfold avgInfK plK
  rw [hzip, List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun pr _ => ?_
  rw [List.map_map]
  rfl

section Run

variable (F : FactorDeliverable) (inp : AlgInput) (i : ℕ) [Fact (Irreducible (resField3 inp i).poly)]

/-- The pairs (ℚ-fibre, `Kᵢ`-factor) indexing `resDivNFU3'`'s finite fibres. -/
def zbOf3 : List (Risch.GC.K.FibreWK ℚ (GC.IrrCert × Option NumField.ZCert) × List ℤ × Poly (NF (resField3 inp i))) :=
  (((Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).fins.zip (resDivOf3 F inp).2.2.fin).flatMap fun z =>
    (b2_facs (F (resField3 inp i)) (mapP z.1.π)).map fun b => (z.1, z.2, b))

lemma resDivNFU3'_length :
    (resDivNFU3' F inp i).2.2.length = ((resFactors3 inp).getD i 0).natDegree := by
  simp [resDivNFU3']

lemma resDivNFU3'_fins : (resDivNFU3' F inp i).2.1.fins = (zbOf3 F inp i).map fun zb =>
    (⟨zb.2.2, (b2_H (F (resField3 inp i)).toIrrCert (F (resField3 inp i)) (zb.1, zb.2.1) zb.2.2).map Prod.fst,
      sepFK (F (resField3 inp i)) inp.C.n (MaxCert.bc (mcPow inp.C)) (zb.1, zb.2.1) zb.2.2⟩ :
      Risch.GC.K.FibreWK (NF (resField3 inp i)) Unit) := by
  simp only [resDivNFU3', b2_G, zbOf3, List.map_flatMap, List.map_map]
  rfl

/-- The fibre at infinity of `resDivNFU3'`. -/
lemma resDivNFU3'_inf : (resDivNFU3' F inp i).2.1.inf =
    ⟨pXK, (b2_H (F (resField3 inp i)).toIrrCert (F (resField3 inp i))
        ((Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).inf, (resDivOf3 F inp).2.2.inf) pXK).map Prod.fst,
      sepFK (F (resField3 inp i)) inp.C.n (MaxCert.bc (mcInf inp.C))
        ((Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).inf, (resDivOf3 F inp).2.2.inf) pXK⟩ := by
  show (⟨(b2_facs (F (resField3 inp i)) (mapP (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).inf.π)).headD pXK, _, _⟩ :
    Risch.GC.K.FibreWK (NF (resField3 inp i)) Unit) = _
  rw [show (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).inf.π = pX from rfl, b2_facs_pX]
  rfl

lemma resDivNFU3'_mults (k : ℕ) (hk : k < ((resFactors3 inp).getD i 0).natDegree) :
    ((resDivNFU3' F inp i).2.2.getD k default).fin = (zbOf3 F inp i).map fun zb =>
      (avgK (F (resField3 inp i)) inp.C.n (hermOf inp.C (gOf inp)) (zb.1, zb.2.1) zb.2.2).map fun a =>
        (((resDivNFU3' F inp i).1 : ℚ) * crdK (resField3 inp i) a k).num := by
  have hl : k < (resDivNFU3' F inp i).2.2.length := by rw [resDivNFU3'_length]; exact hk
  rw [List.getD_eq_getElem _ _ hl]
  simp only [resDivNFU3', List.getElem_map, List.getElem_range, zbOf3, List.map_flatMap, List.map_map]
  rfl

lemma resDivNFU3'_inf_mults (k : ℕ) (hk : k < ((resFactors3 inp).getD i 0).natDegree) :
    ((resDivNFU3' F inp i).2.2.getD k default).inf =
      (avgInfK (F (resField3 inp i)) (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).inf (infResPolys3 inp) pXK).map
        fun a => (((resDivNFU3' F inp i).1 : ℚ) * crdK (resField3 inp i) a k).num := by
  have hl : k < (resDivNFU3' F inp i).2.2.length := by rw [resDivNFU3'_length]; exact hk
  rw [List.getD_eq_getElem _ _ hl]
  simp only [resDivNFU3', List.getElem_map, List.getElem_range]
  rw [show (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).inf.π = pX from rfl, b2_facs_pX]
  rfl

lemma resDivNFU3'_den_dvd_fin {z : Risch.GC.K.FibreWK ℚ (GC.IrrCert × Option NumField.ZCert) × List ℤ}
    (hz : z ∈ (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).fins.zip (resDivOf3 F inp).2.2.fin)
    {πj : Poly (NF (resField3 inp i))} (hπj : πj ∈ b2_facs (F (resField3 inp i)) (mapP z.1.π))
    {a : NF (resField3 inp i)}
    (ha : a ∈ avgK (F (resField3 inp i)) inp.C.n (hermOf inp.C (gOf inp)) z πj)
    {k : ℕ} (hk : k < ((resFactors3 inp).getD i 0).natDegree) :
    (crdK (resField3 inp i) a k).den ∣ (resDivNFU3' F inp i).1 := by
  unfold resDivNFU3'
  apply den_dvd_denLcmL
  simp only [List.mem_flatMap, List.mem_append, List.mem_flatten, List.mem_map, List.mem_range]
  exact ⟨a, Or.inl ⟨_, ⟨z, hz, πj, hπj, rfl⟩, ha⟩, k, hk, rfl⟩

lemma resDivNFU3'_den_dvd_inf {a : NF (resField3 inp i)}
    (ha : a ∈ avgInfK (F (resField3 inp i)) (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).inf (infResPolys3 inp) pXK)
    {k : ℕ} (hk : k < ((resFactors3 inp).getD i 0).natDegree) :
    (crdK (resField3 inp i) a k).den ∣ (resDivNFU3' F inp i).1 := by
  unfold resDivNFU3'
  apply den_dvd_denLcmL
  simp only [List.mem_flatMap, List.mem_append, List.mem_flatten, List.mem_map, List.mem_range]
  refine ⟨a, Or.inr ?_, k, hk, rfl⟩
  rw [show (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).inf.π = pX from rfl, b2_facs_pX]
  exact ha

lemma resDivNFU3'_checkMults (hS : kumSqf inp.C = true) (k : ℕ) (hk : k < ((resFactors3 inp).getD i 0).natDegree) :
    Risch.GC.K.checkMults (resDivNFU3' F inp i).2.1 ((resDivNFU3' F inp i).2.2.getD k default) = true := by
  simp only [Risch.GC.K.checkMults, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  refine ⟨⟨?_, fun fm hfm => ?_⟩, ?_⟩
  · rw [resDivNFU3'_mults F inp i k hk, resDivNFU3'_fins, List.length_map, List.length_map]
  · rw [resDivNFU3'_mults F inp i k hk, resDivNFU3'_fins, zip_map_same, List.mem_map] at hfm
    obtain ⟨zb, -, rfl⟩ := hfm
    simp only [List.length_map]
    rw [avgK_length (F (resField3 inp i)).toIrrCert, List.length_map]
  · rw [resDivNFU3'_inf_mults F inp i k hk, resDivNFU3'_inf, List.length_map]
    have hlen := checkMults_resDivOf3 F inp
    simp only [checkMults, Bool.and_eq_true, beq_iff_eq] at hlen
    refine avgInfK_length (F (resField3 inp i)).toIrrCert _ _ _ _ ?_ ?_ _
    · simpa [Risch.GC.K.WSupp.toK, Risch.GC.K.FibreW.toK] using hlen.2
    · simp [infResPolys3, Risch.GC.K.WSupp.toK, Risch.GC.K.FibreW.toK, resDivOf3_s, fibreInfOf3_places]

end Run

end Risch.AlgC.M3
