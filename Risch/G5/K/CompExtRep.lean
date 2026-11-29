import Risch.G5.K.CompRep

/-!
# G5c milestone 4 (C5a-3, ADR 0038 amendment F): `Risch.GC.K.exists_rep`'s replacement, explicitly

`extRep_spec`: C0-S3's proof with its witness `Risch.GC.K.extRep S C B Bi s (N₀ + 1)` exposed (the proof is
`Risch.GC.K.exists_rep`'s, verbatim), and `extRep_witness`: every witness of the replaced support is
`Risch.GC.K.extW w Z k` of the old witness `w` (so `μ`, `α`, `e` and the prefix of `ys` are kept).
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open Polynomial Risch.GC CompPoly

section ExtRep

variable {C : Curve K} [Fact (Irreducible C.toPolyK)]

theorem extRep_spec (B : OrderBasis K) (mc : MaxCert K)
    (Bi : OrderBasis K) (mci : MaxCert K) (s : (WSuppK K W)) (hs : checkSuppK S C B mc Bi mci s = true) (N₀ : ℕ) :
    checkSuppK S C B mc Bi mci (Risch.GC.K.repS s (Risch.GC.K.extRep S C B Bi s (N₀ + 1))) = true ∧
      Risch.GC.K.precAtLeast (Risch.GC.K.repS s (Risch.GC.K.extRep S C B Bi s (N₀ + 1))) N₀ = true := by
  obtain ⟨hB, hBi, hf, hi, hX, -⟩ := Risch.GC.K.checkSupp_spec C hs
  have hπ := Risch.GC.K.repS_map_π s (Risch.GC.K.extRep S C B Bi s (N₀ + 1))
  have hlen : (Risch.GC.K.repS s (Risch.GC.K.extRep S C B Bi s (N₀ + 1))).fins.length = s.fins.length := by simp [Risch.GC.K.repS]
  have hinf : (Risch.GC.K.repS s (Risch.GC.K.extRep S C B Bi s (N₀ + 1))).inf =
      Risch.GC.K.repFibre s.inf (some (s.inf.places.map fun w => Risch.GC.K.extend S C.atInf Bi s.inf.π w (N₀ + 1))) := rfl
  refine ⟨?_, ?_⟩
  · have hs' := hs
    simp only [checkSuppK, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      beq_iff_eq] at hs' ⊢
    obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hd⟩ := hs'
    refine ⟨⟨⟨⟨⟨hB, hBi⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro fw' hfw'
      obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hfw'
      have hi'' : i < s.fins.length := by omega
      rw [Risch.GC.K.repS_extRep_fins B Bi s (N₀ + 1) i hi'']
      exact Risch.GC.K.checkFibre_extend (hf _ (List.getElem_mem _)) (by omega)
    · rw [hinf]
      exact Risch.GC.K.checkFibre_extend hi (by omega)
    · rw [hinf, Risch.GC.K.repFibre_π]; exact hX
    · intro i hi' j hj'
      have := hd i (by simpa [Risch.GC.K.repS] using hi') j (by simpa [Risch.GC.K.repS] using hj')
      rcases this with h | h
      · exact Or.inl h
      · right
        rw [hπ]; exact h
  · simp only [Risch.GC.K.precAtLeast, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨fun fw' hfw' w' hw' => ?_, fun w' hw' => ?_⟩
    · obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hfw'
      have hi'' : i < s.fins.length := by omega
      rw [Risch.GC.K.repS_extRep_fins B Bi s (N₀ + 1) i hi''] at hw'
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hw'
      have hc := (Risch.GC.K.checkFibre_spec (hf _ (List.getElem_mem hi''))).1 w hw
      rw [Risch.GC.K.extend_ys_length hc (by omega)]; omega
    · rw [hinf] at hw'
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hw'
      have hc := (Risch.GC.K.checkFibre_spec hi).1 w hw
      rw [Risch.GC.K.extend_ys_length hc (by omega)]; omega

/-- `extRep_spec` on support facts (route (b); restated: the facts of the re-witnessed support). -/
theorem extRep_spec_of (B : OrderBasis K) (mc : MaxCert K)
    (Bi : OrderBasis K) (mci : MaxCert K) (s : (WSuppK K W)) (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (N₀ : ℕ) :
    Risch.GC.K.SuppFacts S C B mc Bi mci (Risch.GC.K.repS s (Risch.GC.K.extRep S C B Bi s (N₀ + 1))) ∧
      Risch.GC.K.precAtLeast (Risch.GC.K.repS s (Risch.GC.K.extRep S C B Bi s (N₀ + 1))) N₀ = true := by
  have hf := hs.fibs
  have hi := hs.fibInf
  have hX := hs.piInf
  have hπ := Risch.GC.K.repS_map_π s (Risch.GC.K.extRep S C B Bi s (N₀ + 1))
  have hlen : (Risch.GC.K.repS s (Risch.GC.K.extRep S C B Bi s (N₀ + 1))).fins.length = s.fins.length := by simp [Risch.GC.K.repS]
  have hinf : (Risch.GC.K.repS s (Risch.GC.K.extRep S C B Bi s (N₀ + 1))).inf =
      Risch.GC.K.repFibre s.inf (some (s.inf.places.map fun w => Risch.GC.K.extend S C.atInf Bi s.inf.π w (N₀ + 1))) := rfl
  refine ⟨⟨hs.fin, hs.span, hs.inf, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro fw' hfw'
    obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hfw'
    have hi'' : i < s.fins.length := by omega
    rw [Risch.GC.K.repS_extRep_fins B Bi s (N₀ + 1) i hi'']
    exact Risch.GC.K.checkFibre_extend (hf _ (List.getElem_mem _)) (by omega)
  · rw [hinf]
    exact Risch.GC.K.checkFibre_extend hi (by omega)
  · rw [hinf, Risch.GC.K.repFibre_π]; exact hX
  · intro i j hi' hj' hij
    have e : ∀ k : ℕ, ((Risch.GC.K.repS s (Risch.GC.K.extRep S C B Bi s (N₀ + 1))).fins[k]?.map (fun fw : (FibreWK K W) => fw.π)) = (s.fins[k]?.map (fun fw : (FibreWK K W) => fw.π)) := by
      intro k; rw [← List.getElem?_map, ← List.getElem?_map, hπ]
    rw [e, e]
    exact hs.dist i j (by omega) (by omega) hij
  · simp only [Risch.GC.K.precAtLeast, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨fun fw' hfw' w' hw' => ?_, fun w' hw' => ?_⟩
    · obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hfw'
      have hi'' : i < s.fins.length := by omega
      rw [Risch.GC.K.repS_extRep_fins B Bi s (N₀ + 1) i hi''] at hw'
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hw'
      have hc := (Risch.GC.K.checkFibre_spec (hf _ (List.getElem_mem hi''))).1 w hw
      rw [Risch.GC.K.extend_ys_length hc (by omega)]; omega
    · rw [hinf] at hw'
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hw'
      have hc := (Risch.GC.K.checkFibre_spec hi).1 w hw
      rw [Risch.GC.K.extend_ys_length hc (by omega)]; omega


/-- Every witness of `Risch.GC.K.repS s (Risch.GC.K.extRep … k)` is an `Risch.GC.K.extW` of the old one. -/
lemma extRep_witness_of (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : (WSuppK K W))
    (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (k : ℕ) (hk : 1 ≤ k) (i : ℕ) (hi : i < s.fins.length)
    (j : ℕ) (hj : j < s.fins[i].places.length) :
    ∃ Z : PowerSeries (Risch.GC.K.Kμ (s.fins[i].places[j]).μ),
      ((Risch.GC.K.repS s (Risch.GC.K.extRep S C B Bi s k)).fins.getD i default).places.getD j default =
        Risch.GC.K.extW (s.fins[i].places[j]) Z k := by
  have hf := hs.fibs
  have hc := (Risch.GC.K.checkFibre_spec (hf _ (List.getElem_mem hi))).1 _ (List.getElem_mem hj)
  obtain ⟨Z, hZ, -⟩ := Risch.GC.K.extend_spec hc hk
  refine ⟨Z, ?_⟩
  have h1 : (Risch.GC.K.repS s (Risch.GC.K.extRep S C B Bi s k)).fins.getD i default =
      Risch.GC.K.repFibre s.fins[i] (some (s.fins[i].places.map fun w => Risch.GC.K.extend S C B s.fins[i].π w k)) := by
    rw [List.getD_eq_getElem _ _ (by simpa [Risch.GC.K.repS] using hi)]
    exact Risch.GC.K.repS_extRep_fins B Bi s k i hi
  rw [h1]
  simp only [Risch.GC.K.repFibre]
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, hZ]

lemma extRep_witness (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : (WSuppK K W))
    (hs : checkSuppK S C B mc Bi mci s = true) (k : ℕ) (hk : 1 ≤ k) (i : ℕ) (hi : i < s.fins.length)
    (j : ℕ) (hj : j < s.fins[i].places.length) :
    ∃ Z : PowerSeries (Risch.GC.K.Kμ (s.fins[i].places[j]).μ),
      ((Risch.GC.K.repS s (Risch.GC.K.extRep S C B Bi s k)).fins.getD i default).places.getD j default =
        Risch.GC.K.extW (s.fins[i].places[j]) Z k := by
  classical
  exact extRep_witness_of (hs := Risch.GC.K.checkSupp_facts _ hs) (B := B) (mc := mc) (Bi := Bi) (mci := mci) (s := s) (k := k) (hk := hk) (i := i) (hi := hi) (j := j) (hj := hj)

omit [Fact (Irreducible C.toPolyK)] in
/-- `Risch.GC.K.extRep` keeps the number of places of every fibre. -/
lemma extRep_places_length (B Bi : OrderBasis K) (s : (WSuppK K W)) (k i : ℕ) (hi : i < s.fins.length) :
    ((Risch.GC.K.repS s (Risch.GC.K.extRep S C B Bi s k)).fins.getD i default).places.length = s.fins[i].places.length := by
  have h1 : (Risch.GC.K.repS s (Risch.GC.K.extRep S C B Bi s k)).fins.getD i default =
      Risch.GC.K.repFibre s.fins[i] (some (s.fins[i].places.map fun w => Risch.GC.K.extend S C B s.fins[i].π w k)) := by
    rw [List.getD_eq_getElem _ _ (by simpa [Risch.GC.K.repS] using hi)]
    exact Risch.GC.K.repS_extRep_fins B Bi s k i hi
  rw [h1]
  simp [Risch.GC.K.repFibre]

end ExtRep

end Risch.G5.K
