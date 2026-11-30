import Risch.G5.PrinComplete

/-!
# G5c milestone 4 (C5a-3, ADR 0038 amendment F): a divisor's multiplicities on a checked support

* `placeIs_unique`: a witness of a checked fibre names one prime.
* `exists_mults_of_div`: a divisor zero at infinity whose finite places are all listed on a checked
  support `s` is `wdivFun s m` for the multiplicities `m` read off the listed witnesses (`0` at
  infinity), each entry being `E` at the place its witness names.
-/

namespace Risch.G5

open Polynomial Risch.GC CompPoly IsDedekindDomain

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}

/-- A witness of a checked fibre names one prime. -/
lemma placeIs_unique (hmax : BasisFacts C B mc) (fw : FibreW) (h : checkFibre C B fw = true)
    (i : Fin fw.places.length) {Q₁ Q₂ : Ideal (OC C)} (h₁ : PlaceIs C (fw.places.get i) Q₁)
    (h₂ : PlaceIs C (fw.places.get i) Q₂) : Q₁ = Q₂ := by
  obtain ⟨P, -, hP, -, hcomp⟩ := fibre_complete_of_basis B mc hmax fw h
  obtain ⟨e₁, he₁, hv₁⟩ := h₁
  obtain ⟨e₂, he₂, hv₂⟩ := h₂
  rw [eq_of_expansion hmax fw h P hP hcomp i he₁ hv₁, eq_of_expansion hmax fw h P hP hcomp i he₂ hv₂]

/-- A witness of a checked fibre names some height-one prime. -/
lemma exists_placeIs (hmax : BasisFacts C B mc) (fw : FibreW) (h : checkFibre C B fw = true)
    (i : Fin fw.places.length) : ∃ v : HeightOneSpectrum (OC C), PlaceIs C (fw.places.get i) v.asIdeal := by
  obtain ⟨P, -, hP, hmx, -⟩ := fibre_complete_of_basis B mc hmax fw h
  obtain ⟨hM, hLO, -, -⟩ := hmx i
  have hne : P i ≠ ⊥ := by
    intro hb
    have hπ := hLO.over
    have pc := placeCheck_of ((checkFibre_spec h).1 (fw.places.get i) (List.get_mem _ _))
    have hirr := irreducible_of_checkIrrQZ _ _ _ pc.πIrr
    rw [hb] at hπ
    have : Ideal.span {CPolynomial.toPoly fw.π} = ⊥ := by
      rw [hπ]; exact Ideal.comap_bot_of_injective _ (algebraMap_OC_injective C)
    rw [Ideal.span_singleton_eq_bot] at this
    exact hirr.ne_zero this
  exact ⟨⟨P i, hM.isPrime, hne⟩, hP i⟩

open Classical in
/-- **A divisor's multiplicities on a checked support.** -/
theorem exists_mults_of_div_of {Bi : OrderBasis} {mci : MaxCert} {s : WSupp}
    (hs : SuppFacts C B mc Bi mci s) (E : Divisor C) (hinf : ∀ w, E (.inr w) = 0)
    (hlist : ∀ v, E (.inl v) ≠ 0 → ∃ (k : ℕ) (hk : k < s.fins.length) (i : ℕ)
      (hi : i < s.fins[k].places.length), PlaceIs C s.fins[k].places[i] v.asIdeal) :
    ∃ m : Mults, checkMults s m = true ∧ ⇑E = wdivFun C s m ∧ (∀ x ∈ m.inf, x = 0) ∧
      ∀ (k : ℕ) (hk : k < s.fins.length) (i : ℕ) (hi : i < s.fins[k].places.length),
        ∃ v : HeightOneSpectrum (OC C), PlaceIs C s.fins[k].places[i] v.asIdeal ∧
          (m.fin.getD k []).getD i 0 = E (.inl v) := by
  have hB_basis := hs.fin
  have hB_span := hs.span
  have hfib := hs.fibs
  have hmax := hB_basis
  set g : PlaceW → ℤ := fun w =>
    if h : ∃ v : HeightOneSpectrum (OC C), PlaceIs C w v.asIdeal then E (.inl h.choose) else 0
  set m : Mults := ⟨s.fins.map fun fw => fw.places.map g, s.inf.places.map fun _ => 0⟩
  have hentry : ∀ (k : ℕ) (hk : k < s.fins.length) (i : ℕ) (hi : i < s.fins[k].places.length),
      (m.fin.getD k []).getD i 0 = g s.fins[k].places[i] := by
    intro k hk i hi
    simp [m, List.getD_eq_getElem?_getD, hk, hi]
  have hm : checkMults s m = true := by
    simp only [checkMults, m, Bool.and_eq_true, beq_iff_eq, List.length_map, List.all_eq_true,
      true_and]
    refine ⟨fun x hx => ?_, trivial⟩
    obtain ⟨k, hk, hx'⟩ := List.mem_iff_getElem.1 hx
    simp only [List.length_zip, List.length_map, min_self] at hk
    rw [← hx']
    simp [List.getElem_zip]
  -- the entry at a listed position is `E` at the named place
  have hval : ∀ (k : ℕ) (hk : k < s.fins.length) (i : ℕ) (hi : i < s.fins[k].places.length)
      (v : HeightOneSpectrum (OC C)), PlaceIs C s.fins[k].places[i] v.asIdeal →
      g s.fins[k].places[i] = E (.inl v) := by
    intro k hk i hi v hv
    have hex : ∃ v : HeightOneSpectrum (OC C), PlaceIs C s.fins[k].places[i] v.asIdeal := ⟨v, hv⟩
    simp only [g, dif_pos hex]
    congr 2
    apply HeightOneSpectrum.ext
    exact placeIs_unique hmax s.fins[k] (hfib _ (List.getElem_mem _)) ⟨i, hi⟩ hex.choose_spec hv
  refine ⟨m, hm, ?_, ?_, ?_⟩
  · funext q
    rcases q with v | w
    · by_cases hv : ∃ (k : ℕ) (hk : k < s.fins.length) (i : ℕ)
          (hi : i < s.fins[k].places.length), PlaceIs C s.fins[k].places[i] v.asIdeal
      · obtain ⟨k, hk, i, hi, hki⟩ := hv
        rw [wdivFun_inl_of C hs hm k hk i hi v hki, hentry k hk i hi, hval k hk i hi v hki]
      · have h0 : E (.inl v) = 0 := by
          by_contra hne; exact hv (hlist v hne)
        rw [h0, wdivFun_inl_zero]
        intro fw hfw w hw hwv
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hfw
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
        exact hv ⟨k, hk, i, hi, hwv⟩
    · rw [hinf w]
      simp only [wdivFun, m]
      symm
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨wk, hwk, rfl⟩ := List.mem_map.1 hx
      have : wk.2 = 0 := by
        have := (List.of_mem_zip hwk).2
        simp only [List.mem_map] at this
        obtain ⟨_, _, h⟩ := this
        exact h.symm
      simp [this]
  · intro x hx
    simp only [m, List.mem_map] at hx
    obtain ⟨_, _, h⟩ := hx
    exact h.symm
  · intro k hk i hi
    obtain ⟨v, hv⟩ := exists_placeIs hmax s.fins[k] (hfib _ (List.getElem_mem _)) ⟨i, hi⟩
    exact ⟨v, hv, by rw [hentry k hk i hi, hval k hk i hi v hv]⟩

theorem exists_mults_of_div {Bi : OrderBasis} {mci : MaxCert} {s : WSupp}
    (hs : checkSupp C B mc Bi mci s = true) (E : Divisor C) (hinf : ∀ w, E (.inr w) = 0)
    (hlist : ∀ v, E (.inl v) ≠ 0 → ∃ (k : ℕ) (hk : k < s.fins.length) (i : ℕ)
      (hi : i < s.fins[k].places.length), PlaceIs C s.fins[k].places[i] v.asIdeal) :
    ∃ m : Mults, checkMults s m = true ∧ ⇑E = wdivFun C s m ∧ (∀ x ∈ m.inf, x = 0) ∧
      ∀ (k : ℕ) (hk : k < s.fins.length) (i : ℕ) (hi : i < s.fins[k].places.length),
        ∃ v : HeightOneSpectrum (OC C), PlaceIs C s.fins[k].places[i] v.asIdeal ∧
          (m.fin.getD k []).getD i 0 = E (.inl v) := by
  classical
  exact exists_mults_of_div_of (hs := checkSupp_facts _ hs) (Bi := Bi) (mci := mci) (s := s) (E := E) (hinf := hinf) (hlist := hlist)

end Risch.G5
