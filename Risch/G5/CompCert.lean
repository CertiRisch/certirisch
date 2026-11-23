import Risch.G5.CompAux
import Risch.G5.CompMults
import Risch.G5.SheetZero

/-!
# G5c milestone 4 (C5a-3, ADR 0038 amendment F): building `checkK5`'s conjuncts

Converse readings of `checkK5`'s list conjuncts, and what an `extRep` replacement keeps:
* `checkMults_extD`, `checkMults_extRep`, `degE_extRep`, `extD_compExt`;
* `discAll_of`, `notDA_of`;
* `pos_unique`: two listed positions of a checked support naming the same prime coincide.
-/

namespace Risch.G5

open Polynomial Risch.GC CompPoly IsDedekindDomain

lemma checkMults_extD {s : WSupp} {m : Mults} (ext : List FibreW) (hm : checkMults s m = true) :
    checkMults (extS s ext) (extD m ext) = true := by
  obtain ⟨h1, h2, h3⟩ := checkMults_spec hm
  simp only [checkMults, extS, extD, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.length_append, List.length_map]
  refine ⟨⟨by omega, fun fm hfm => ?_⟩, h3⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hfm
  simp only [List.length_zip, List.length_append, List.length_map] at hk
  simp only [List.getElem_zip]
  by_cases hks : k < s.fins.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
    have := h2 k hks
    rw [List.getD_eq_getElem _ _ (by omega)] at this
    exact this
  · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    simp only [List.getElem_map, List.length_map]
    have : k - m.fin.length = k - s.fins.length := by omega
    simp [this]

/-- `extD` reads only the number of places of each new fibre. -/
lemma extD_congr (m : Mults) {ext ext' : List FibreW} (hlen : ext.length = ext'.length)
    (hpl : ∀ j (h : j < ext.length), (ext[j]).places.length = (ext'[j]'(by omega)).places.length) :
    extD m ext = extD m ext' := by
  simp only [extD, Mults.mk.injEq, and_true]
  congr 1
  apply List.ext_getElem (by simpa using hlen)
  intro j h1 h2
  simp only [List.getElem_map]
  apply List.ext_getElem (by simp [hpl j (by simpa using h1)])
  intro i _ _
  simp

lemma checkMults_of_shape {s s' : WSupp} {m : Mults} (hm : checkMults s m = true)
    (hlen : s'.fins.length = s.fins.length)
    (hpl : ∀ k (h : k < s.fins.length), (s'.fins[k]'(by omega)).places.length = (s.fins[k]).places.length)
    (hinf : s'.inf.places.length = s.inf.places.length) : checkMults s' m = true := by
  obtain ⟨h1, h2, h3⟩ := checkMults_spec hm
  simp only [checkMults, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  refine ⟨⟨by omega, fun fm hfm => ?_⟩, by omega⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hfm
  simp only [List.length_zip] at hk
  simp only [List.getElem_zip]
  have hk' : k < s.fins.length := by omega
  rw [hpl k hk']
  have := h2 k hk'
  rwa [List.getD_eq_getElem _ _ (by omega)] at this

/-- `degE` reads only the degrees of the `μ`s. -/
lemma degE_congr {s s' : WSupp} (m : Mults)
    (h : s'.fins.map (fun fw => fw.places.map (·.μ.natDegree)) =
      s.fins.map (fun fw => fw.places.map (·.μ.natDegree))) : degE s' m = degE s m := by
  unfold degE
  have key : ∀ L : List FibreW, ((L.zip m.fin).flatMap fun fm => (fm.1.places.zip fm.2).map
      fun wk => wk.2 * (wk.1.μ.natDegree : ℤ)) =
      (((L.map fun fw => fw.places.map (·.μ.natDegree)).zip m.fin).flatMap fun fm =>
        (fm.1.zip fm.2).map fun wk => wk.2 * (wk.1 : ℤ)) := by
    intro L
    induction L generalizing m with
    | nil => simp
    | cons fw L ih =>
      cases m with
      | mk fin inf =>
        cases fin with
        | nil => simp
        | cons l fin =>
          simp only [List.zip_cons_cons, List.flatMap_cons, List.map_cons]
          congr 1
          · rw [List.zip_map_left, List.map_map]; rfl
          · exact ih ⟨fin, inf⟩
  rw [key, key, h]

lemma discAll_of (p : ℕ) (xA yA : ℚ) {s : WSupp} {E : Mults} (hE : checkMults s E = true)
    (h0 : ∀ l ∈ E.fin, ∀ x ∈ l, 0 ≤ x) (hinf : ∀ x ∈ E.inf, x = 0)
    (hd : ∀ (k : ℕ) (hk : k < s.fins.length) (i : ℕ) (hi : i < s.fins[k].places.length),
      (E.fin.getD k []).getD i 0 ≠ 0 → inDisc p xA yA s.fins[k].places[i] = true) :
    discAll p xA yA s E = true := by
  obtain ⟨hl1, hl2, -⟩ := checkMults_spec hE
  simp only [discAll, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.or_eq_true]
  refine ⟨⟨h0, hinf⟩, fun fm hfm wk hwk => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hfm
  simp only [List.length_zip] at hk
  have hks : k < s.fins.length := by omega
  have hkE : k < E.fin.length := by omega
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hwk
  simp only [List.getElem_zip, List.length_zip] at hi ⊢
  have hlen := hl2 k hks
  rw [List.getD_eq_getElem _ _ hkE] at hlen
  have his : i < s.fins[k].places.length := by omega
  by_cases hz : E.fin[k][i]'(by omega) = 0
  · left; exact hz
  · right
    apply hd k hks i his
    rw [List.getD_eq_getElem _ _ hkE, List.getD_eq_getElem _ _ (by omega)]
    exact hz

lemma notDA_of {E : Mults} (A : ℕ × ℕ) (k i : ℕ) (hne : (k, i) ≠ A)
    (hpos : 0 < (E.fin.getD k []).getD i 0) : notDA E A = true := by
  simp only [notDA, List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq,
    decide_eq_true_eq]
  have hk : k < E.fin.length := by
    by_contra h
    rw [List.getD_eq_default E.fin [] (by omega)] at hpos
    simp at hpos
  have hi : i < (E.fin.getD k []).length := by
    by_contra h
    rw [List.getD_eq_default _ _ (by omega)] at hpos
    exact lt_irrefl 0 hpos
  exact ⟨k, hk, i, hi, hne, hpos⟩

section Pos

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}
  {Bi : OrderBasis} {mci : MaxCert}

/-- **Listed positions name distinct primes.** -/
lemma pos_unique_of {s : WSupp} (hs : SuppFacts C B mc Bi mci s) {k k' i i' : ℕ}
    (hk : k < s.fins.length) (hk' : k' < s.fins.length) (hi : i < s.fins[k].places.length)
    (hi' : i' < s.fins[k'].places.length) {Q : Ideal (OC C)} [Q.IsPrime]
    (h : PlaceIs C s.fins[k].places[i] Q) (h' : PlaceIs C s.fins[k'].places[i'] Q) :
    k = k' ∧ i = i' := by
  have hB_basis := hs.fin
  have hB_span := hs.span
  have hfib := hs.fibs
  have hdist := hs.dist
  have hmax := hB_basis
  by_cases hkk : k = k'
  · subst hkk
    refine ⟨rfl, ?_⟩
    by_contra hii
    exact placeIs_inj hmax s.fins[k] (hfib _ (List.getElem_mem _)) (i := ⟨i, hi⟩) (i' := ⟨i', hi'⟩)
      (fun e => hii (congrArg Fin.val e)) h h'
  · exfalso
    have hne : s.fins[k].π ≠ s.fins[k'].π := by
      have := hdist k k' hk hk' hkk
      simpa [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk'] using this
    exact placeIs_disjoint (hfib _ (List.getElem_mem _)) (hfib _ (List.getElem_mem _)) hne
      (List.getElem_mem hi) (List.getElem_mem hi') h h'

lemma pos_unique {s : WSupp} (hs : checkSupp C B mc Bi mci s = true) {k k' i i' : ℕ}
    (hk : k < s.fins.length) (hk' : k' < s.fins.length) (hi : i < s.fins[k].places.length)
    (hi' : i' < s.fins[k'].places.length) {Q : Ideal (OC C)} [Q.IsPrime]
    (h : PlaceIs C s.fins[k].places[i] Q) (h' : PlaceIs C s.fins[k'].places[i'] Q) :
    k = k' ∧ i = i' := by
  classical
  exact pos_unique_of (hs := checkSupp_facts _ hs) (s := s) (k := k) (k' := k') (i := i) (i' := i') (hk := hk) (hk' := hk') (hi := hi) (hi' := hi') (Q := Q) (h := h) (h' := h')

end Pos

end Risch.G5
