import Risch.AlgC.M1.PrinOrd

/-!
# ADR 0054 stage M1e: all the conditions read the valuations (M1-S11 completeness)

`condAll C s mD u` vanishes iff at every listed finite place `w` (fibre `k`, index `i`),
`ord_w (vecL u) ≥ t_w = (e_w·A_k + d_w)⁺` (`condAll_zero_iff`).
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.G5 Risch.Linear Polynomial IsDedekindDomain

/-- The number of conditions at place `i` of fibre `k`. -/
def tW (s : WSupp) (mD : Mults) (k i : ℕ) : ℕ :=
  ((((clearExp (s.fins.getD k default) (mD.fin.getD k []) * ((s.fins.getD k default).places.getD i default).e
    : ℕ) : ℤ) + (mD.fin.getD k []).getD i 0).toNat)

lemma forall_mem_zip_iff {α β : Type*} {l1 : List α} {l2 : List β} (hl : l1.length = l2.length)
    (P : α × β → Prop) :
    (∀ x ∈ l1.zip l2, P x) ↔ ∀ j (h : j < l1.length), P (l1[j], l2[j]'(hl ▸ h)) := by
  constructor
  · intro hP j h
    exact hP _ (List.mem_iff_getElem.2 ⟨j, by simp [← hl, h], by simp⟩)
  · intro hP x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    simp only [List.length_zip] at hj
    simpa [List.getElem_zip] using hP j (by omega)

/-- **All the conditions read the valuations.** -/
theorem condAll_zero_iff {C : Curve} [Fact (Irreducible C.toPolyK)] (hS : superM1 C = true)
    (s : WSupp) (hs : checkSuppP C s = true) (mD : Mults) (hm : checkMults s mD = true)
    (hp : precPFin s mD = true) (u : List PQ) :
    (∀ r, (condAll C s mD u).getD r 0 = 0) ↔
      ∀ k (hk : k < s.fins.length) i (hi : i < s.fins[k].places.length) (v : HeightOneSpectrum (OC C)),
        PlaceIs C (s.fins[k].places[i]) v.asIdeal →
          Place.val C (.inl v) (vecL (powB C.n) C u) ≤ WithZero.exp (-(tW s mD k i : ℤ)) := by
  have hF := checkSuppP_facts hs
  obtain ⟨hl1, hl2, -⟩ := checkMults_spec hm
  unfold condAll
  rw [flatMap_zero_iff, forall_mem_zip_iff hl1.symm]
  unfold precPFin at hp
  rw [List.all_eq_true, forall_mem_zip_iff hl1.symm] at hp
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  have hdl : (mD.fin[k]'(hl1 ▸ hk)).length = s.fins[k].places.length := by
    have := hl2 k hk
    rwa [List.getD_eq_getElem _ _ (hl1 ▸ hk)] at this
  have hpk := hp k hk
  simp only at hpk ⊢
  rw [flatMap_zero_iff, forall_mem_zip_iff hdl.symm]
  rw [List.all_eq_true, forall_mem_zip_iff hdl.symm] at hpk
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  have hpi := hpk i hi
  simp only [decide_eq_true_eq] at hpi
  have htW : tW s mD k i = ((((clearExp s.fins[k] mD.fin[k] * (s.fins[k].places[i]).e : ℕ) : ℤ) +
      mD.fin[k][i]).toNat) := by
    simp only [tW, List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (hl1 ▸ hk),
      List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (hdl ▸ hi)]
  rw [htW]
  have ht : ((((clearExp s.fins[k] mD.fin[k] * (s.fins[k].places[i]).e : ℕ) : ℤ) +
      mD.fin[k][i]).toNat) ≤ (s.fins[k].places[i]).ys.length := by omega
  constructor
  · intro h v hv
    exact (condVec_zero_iff_val hS s hs k hk i hi _ ht u v hv).1 h
  · intro h
    have hfw := hF.fibs _ (List.getElem_mem hk)
    obtain ⟨v, -, -, -, huniq, -⟩ := val_bridge_of C (powB C.n) (mcPow C) hF.fin s.fins[k] hfw ⟨i, hi⟩
    have hv : PlaceIs C (s.fins[k].places[i]) v.asIdeal := (huniq v).2 rfl
    exact (condVec_zero_iff_val hS s hs k hk i hi _ ht u v hv).2 (h v hv)

end Risch.AlgC.M1
