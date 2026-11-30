import Risch.G5.CompRep

/-!
# G5c milestone 4 (C5a-3, ADR 0038 amendment F): `exists_rep`'s replacement, explicitly

`extRep_spec`: C0-S3's proof with its witness `extRep C B Bi s (N₀ + 1)` exposed (the proof is
`exists_rep`'s, verbatim), and `extRep_witness`: every witness of the replaced support is
`extW w Z k` of the old witness `w` (so `μ`, `α`, `e` and the prefix of `ys` are kept).
-/

namespace Risch.G5

open Polynomial Risch.GC CompPoly

section ExtRep

variable {C : Curve} [Fact (Irreducible C.toPolyK)]

theorem extRep_spec (B : OrderBasis) (mc : MaxCert)
    (Bi : OrderBasis) (mci : MaxCert) (s : WSupp) (hs : checkSupp C B mc Bi mci s = true) (N₀ : ℕ) :
    checkSupp C B mc Bi mci (repS s (extRep C B Bi s (N₀ + 1))) = true ∧
      precAtLeast (repS s (extRep C B Bi s (N₀ + 1))) N₀ = true := by
  obtain ⟨hB, hBi, hf, hi, hX, -⟩ := checkSupp_spec C hs
  have hπ := repS_map_π s (extRep C B Bi s (N₀ + 1))
  have hlen : (repS s (extRep C B Bi s (N₀ + 1))).fins.length = s.fins.length := by simp [repS]
  have hinf : (repS s (extRep C B Bi s (N₀ + 1))).inf =
      repFibre s.inf (some (s.inf.places.map fun w => extend C.atInf Bi s.inf.π w (N₀ + 1))) := rfl
  refine ⟨?_, ?_⟩
  · have hs' := hs
    simp only [checkSupp, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      beq_iff_eq] at hs' ⊢
    obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hd⟩ := hs'
    refine ⟨⟨⟨⟨⟨hB, hBi⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro fw' hfw'
      obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hfw'
      have hi'' : i < s.fins.length := by omega
      rw [repS_extRep_fins B Bi s (N₀ + 1) i hi'']
      exact checkFibre_extend (hf _ (List.getElem_mem _)) (by omega)
    · rw [hinf]
      exact checkFibre_extend hi (by omega)
    · rw [hinf, repFibre_π]; exact hX
    · intro i hi' j hj'
      have := hd i (by simpa [repS] using hi') j (by simpa [repS] using hj')
      rcases this with h | h
      · exact Or.inl h
      · right
        rw [hπ]; exact h
  · simp only [precAtLeast, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨fun fw' hfw' w' hw' => ?_, fun w' hw' => ?_⟩
    · obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hfw'
      have hi'' : i < s.fins.length := by omega
      rw [repS_extRep_fins B Bi s (N₀ + 1) i hi''] at hw'
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hw'
      have hc := (checkFibre_spec (hf _ (List.getElem_mem hi''))).1 w hw
      rw [extend_ys_length hc (by omega)]; omega
    · rw [hinf] at hw'
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hw'
      have hc := (checkFibre_spec hi).1 w hw
      rw [extend_ys_length hc (by omega)]; omega

/-- `extRep_spec` on support facts (route (b); restated: the facts of the re-witnessed support). -/
theorem extRep_spec_of (B : OrderBasis) (mc : MaxCert)
    (Bi : OrderBasis) (mci : MaxCert) (s : WSupp) (hs : SuppFacts C B mc Bi mci s) (N₀ : ℕ) :
    SuppFacts C B mc Bi mci (repS s (extRep C B Bi s (N₀ + 1))) ∧
      precAtLeast (repS s (extRep C B Bi s (N₀ + 1))) N₀ = true := by
  have hf := hs.fibs
  have hi := hs.fibInf
  have hX := hs.piInf
  have hπ := repS_map_π s (extRep C B Bi s (N₀ + 1))
  have hlen : (repS s (extRep C B Bi s (N₀ + 1))).fins.length = s.fins.length := by simp [repS]
  have hinf : (repS s (extRep C B Bi s (N₀ + 1))).inf =
      repFibre s.inf (some (s.inf.places.map fun w => extend C.atInf Bi s.inf.π w (N₀ + 1))) := rfl
  refine ⟨⟨hs.fin, hs.span, hs.inf, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro fw' hfw'
    obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hfw'
    have hi'' : i < s.fins.length := by omega
    rw [repS_extRep_fins B Bi s (N₀ + 1) i hi'']
    exact checkFibre_extend (hf _ (List.getElem_mem _)) (by omega)
  · rw [hinf]
    exact checkFibre_extend hi (by omega)
  · rw [hinf, repFibre_π]; exact hX
  · intro i j hi' hj' hij
    have e : ∀ k : ℕ, ((repS s (extRep C B Bi s (N₀ + 1))).fins[k]?.map (fun fw : FibreW => fw.π)) = (s.fins[k]?.map (fun fw : FibreW => fw.π)) := by
      intro k; rw [← List.getElem?_map, ← List.getElem?_map, hπ]
    rw [e, e]
    exact hs.dist i j (by omega) (by omega) hij
  · simp only [precAtLeast, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨fun fw' hfw' w' hw' => ?_, fun w' hw' => ?_⟩
    · obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hfw'
      have hi'' : i < s.fins.length := by omega
      rw [repS_extRep_fins B Bi s (N₀ + 1) i hi''] at hw'
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hw'
      have hc := (checkFibre_spec (hf _ (List.getElem_mem hi''))).1 w hw
      rw [extend_ys_length hc (by omega)]; omega
    · rw [hinf] at hw'
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hw'
      have hc := (checkFibre_spec hi).1 w hw
      rw [extend_ys_length hc (by omega)]; omega


/-- Every witness of `repS s (extRep … k)` is an `extW` of the old one. -/
lemma extRep_witness_of (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hs : SuppFacts C B mc Bi mci s) (k : ℕ) (hk : 1 ≤ k) (i : ℕ) (hi : i < s.fins.length)
    (j : ℕ) (hj : j < s.fins[i].places.length) :
    ∃ Z : PowerSeries (Kμ (s.fins[i].places[j]).μ),
      ((repS s (extRep C B Bi s k)).fins.getD i default).places.getD j default =
        extW (s.fins[i].places[j]) Z k := by
  have hf := hs.fibs
  have hc := (checkFibre_spec (hf _ (List.getElem_mem hi))).1 _ (List.getElem_mem hj)
  obtain ⟨Z, hZ, -⟩ := extend_spec hc hk
  refine ⟨Z, ?_⟩
  have h1 : (repS s (extRep C B Bi s k)).fins.getD i default =
      repFibre s.fins[i] (some (s.fins[i].places.map fun w => extend C B s.fins[i].π w k)) := by
    rw [List.getD_eq_getElem _ _ (by simpa [repS] using hi)]
    exact repS_extRep_fins B Bi s k i hi
  rw [h1]
  simp only [repFibre]
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, hZ]

lemma extRep_witness (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hs : checkSupp C B mc Bi mci s = true) (k : ℕ) (hk : 1 ≤ k) (i : ℕ) (hi : i < s.fins.length)
    (j : ℕ) (hj : j < s.fins[i].places.length) :
    ∃ Z : PowerSeries (Kμ (s.fins[i].places[j]).μ),
      ((repS s (extRep C B Bi s k)).fins.getD i default).places.getD j default =
        extW (s.fins[i].places[j]) Z k := by
  classical
  exact extRep_witness_of (hs := checkSupp_facts _ hs) (B := B) (mc := mc) (Bi := Bi) (mci := mci) (s := s) (k := k) (hk := hk) (i := i) (hi := hi) (j := j) (hj := hj)

omit [Fact (Irreducible C.toPolyK)] in
/-- `extRep` keeps the number of places of every fibre. -/
lemma extRep_places_length (B Bi : OrderBasis) (s : WSupp) (k i : ℕ) (hi : i < s.fins.length) :
    ((repS s (extRep C B Bi s k)).fins.getD i default).places.length = s.fins[i].places.length := by
  have h1 : (repS s (extRep C B Bi s k)).fins.getD i default =
      repFibre s.fins[i] (some (s.fins[i].places.map fun w => extend C B s.fins[i].π w k)) := by
    rw [List.getD_eq_getElem _ _ (by simpa [repS] using hi)]
    exact repS_extRep_fins B Bi s k i hi
  rw [h1]
  simp [repFibre]

end ExtRep

end Risch.G5
