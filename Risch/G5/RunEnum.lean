import Risch.G5.CompleteBasic

/-!
# G5c milestone 4 (C5a): the run on the enumeration producer answers once a certificate passes

`rischG5_ne_refused_of_cert`: in scope, if some non-torsion or torsion certificate passes its check
and the decoder lists it, then for some `K` and `maxP` the run on `enumProd dec K` never refuses.
(`stepG5` re-checks `enumProd`'s answer, which always passes: `enumProd_inl`, `enumProd_inr`.)
-/

namespace Risch.G5

open Risch.GC

/-- A passing non-torsion code below `K` at its own prime makes the producer answer there. -/
lemma enumProd_isSome_of_inl (dec : ℕ → Option (KCert5 ⊕ TCert5)) (K : ℕ) (inp : TorInput5)
    (k : ℕ) (hk : k < K) (c : KCert5) (hdec : dec k = some (.inl c)) (hc : checkK5 inp c = true) :
    (enumProd dec K inp c.p).isSome := by
  rcases hfs : enumProd dec K inp c.p with _ | x
  · simp only [enumProd, List.findSome?_eq_none_iff] at hfs
    have := hfs k (List.mem_range.2 hk)
    simp [hdec, hc] at this
  · rfl

/-- `stepG5` keeps every answer of `enumProd`. -/
lemma stepG5_enumProd_isSome (dec : ℕ → Option (KCert5 ⊕ TCert5)) (K : ℕ) (inp : TorInput5) (p : ℕ)
    (h : (enumProd dec K inp p).isSome) : (stepG5 (enumProd dec K) inp p).isSome := by
  rcases hx : enumProd dec K inp p with _ | x
  · rw [hx] at h; simp at h
  rcases x with c | t
  · obtain ⟨hcp, hc⟩ := enumProd_inl dec K inp p c hx
    simp [stepG5, hx, hcp, hc]
  · have ht := enumProd_inr dec K inp p t hx
    simp [stepG5, hx, ht]

/-- **The run answers** once some prime `p ≤ maxP` steps. -/
lemma rischG5_ne_refused_of_step (prod : Prod5) (inp : TorInput5) (b : Bounds5)
    (hs : inScope5 inp.C = true) (p : ℕ) (hp : p ≤ b.maxP) (h : (stepG5 prod inp p).isSome) :
    ∀ r, rischG5 prod inp b ≠ .refused r := by
  intro r
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
  have hne : (List.range (b.maxP + 1)).filterMap (stepG5 prod inp) ≠ [] := by
    intro h0
    have := List.filterMap_eq_nil_iff.1 h0 p (List.mem_range.2 (by omega))
    rw [hx] at this; simp at this
  obtain ⟨y, l, hyl⟩ := List.exists_cons_of_ne_nil hne
  have hy : y ∈ (List.range (b.maxP + 1)).filterMap (stepG5 prod inp) := by rw [hyl]; simp
  obtain ⟨q, -, hq⟩ := List.mem_filterMap.1 hy
  simp only [rischG5, hs, Bool.not_true, Bool.false_eq_true, ite_false, searchG5, hyl,
    List.head?_cons]
  intro hr
  rw [hr] at hq
  exact stepG5_ne_refused (prod := prod) (inp := inp) q r hq

/-- **From a passing certificate to an answering run.** -/
theorem rischG5_ne_refused_of_cert (dec : ℕ → Option (KCert5 ⊕ TCert5))
    (hdec : ∀ c, ∃ k, dec k = some c) (inp : TorInput5) (hs : inScope5 inp.C = true)
    (h : (∃ c, checkK5 inp c = true) ∨ (∃ t, checkTor5 inp t = true)) :
    ∃ (K : ℕ) (b : Bounds5), ∀ r, rischG5 (enumProd dec K) inp b ≠ .refused r := by
  rcases h with ⟨c, hc⟩ | ⟨t, ht⟩
  · obtain ⟨k, hk⟩ := hdec (.inl c)
    exact ⟨k + 1, ⟨c.p⟩, rischG5_ne_refused_of_step _ inp ⟨c.p⟩ hs c.p le_rfl
      (stepG5_enumProd_isSome dec _ inp _ (enumProd_isSome_of_inl dec _ inp k (by omega) c hk hc))⟩
  · obtain ⟨k, hk⟩ := hdec (.inr t)
    exact ⟨k + 1, ⟨0⟩, rischG5_ne_refused_of_step _ inp ⟨0⟩ hs 0 le_rfl
      (stepG5_enumProd_isSome dec _ inp _ (enumProd_isSome_of_tor dec _ inp 0 k (by omega) t hk ht))⟩

end Risch.G5
