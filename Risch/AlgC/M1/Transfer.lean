import Risch.AlgC.M1.PrinPrec
import Risch.G5.Rep

/-!
# ADR 0054 amendment D: the precision transfer (`wdivFun_fibreOfN`, review M-2)

Rebuilding a support of `fibreOf` fibres at precision `N′` keeps the support check, the shape of
the multiplicities and the divisor. `fibreOfN F C π N′` has the same `π` (`fibreOfN_π`) and the
same separators (`fibreOfN_sep`: they are the factors' coordinates) as `fibreOf F C π`, so it is
G5's `repFibre` of it, and G5's `rep_placeIs_of` (ADR 0038 amendment C) names the same places, index by
index.
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.G5 Polynomial

local notation "tp" => CPolynomial.toPoly

/-- The separators of `fibreOfN` do not depend on the precision. -/
lemma fibreOfN_sep (F : FactorDeliverable) (C : Curve) (π : PQ) (N M : ℕ) :
    (fibreOfN F C π N).sep = (fibreOfN F C π M).sep := by
  unfold fibreOfN fibreQ fibreNF
  split
  · split_ifs <;> rfl
  · rfl

/-- `fibreOfN … N` is `fibreOf`'s fibre with its place witnesses replaced. -/
lemma fibreOfN_eq_rep (F : FactorDeliverable) (C : Curve) (π : PQ) (N : ℕ) :
    fibreOfN F C π N = repFibre (fibreOf F C π) (some (fibreOfN F C π N).places) := by
  simp only [repFibre]
  rw [fibreOf_π, fibreOf_eq, fibreOfN_sep F C π 2 N]
  conv_lhs => rw [show fibreOfN F C π N = ⟨(fibreOfN F C π N).π, (fibreOfN F C π N).places,
    (fibreOfN F C π N).sep⟩ from rfl]
  rw [fibreOfN_π]

lemma zip_map_left' {α β γ : Type*} (f : α → γ) : ∀ (l : List α) (m : List β),
    (l.map f).zip m = (l.zip m).map fun p => (f p.1, p.2)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: l, b :: m => by simp [zip_map_left' f l m]

/-- **The precision transfer (review M-2).** Rebuilding a support of `fibreOf` fibres at precision
`N′` keeps the support check, the multiplicities' shape and the divisor. -/
theorem wdivFun_fibreOfN (F : FactorDeliverable) (C : Curve) [Fact (Irreducible C.toPolyK)]
    (h : superM1 C = true) (s : WSupp) (hs : checkSuppP C s = true)
    (hfib : ∀ fw ∈ s.fins, fw = fibreOf F C fw.π) (N' : ℕ) (hN : 2 ≤ N') (m : Mults) :
    checkSuppP C ⟨s.fins.map fun fw => fibreOfN F C fw.π N', s.inf⟩ = true ∧
    checkMults ⟨s.fins.map fun fw => fibreOfN F C fw.π N', s.inf⟩ m = checkMults s m ∧
    wdivFun C ⟨s.fins.map fun fw => fibreOfN F C fw.π N', s.inf⟩ m = wdivFun C s m := by
  classical
  have hF := checkSuppP_facts hs
  obtain ⟨T0, -, hn2, -⟩ := infData_facts h
  -- every fibre's `π` is monic irreducible, so the rebuilt fibre passes
  have hpi : ∀ fw ∈ s.fins, fw.π.leadingCoeff = 1 ∧ Irreducible (tp fw.π) := by
    intro fw hfw
    obtain ⟨hpl, hsum, -⟩ := checkFibre_spec (hF.fibs fw hfw)
    obtain ⟨w, hw⟩ : ∃ w, w ∈ fw.places := by
      by_contra hno
      push_neg at hno
      rw [List.eq_nil_iff_forall_not_mem.2 hno, List.map_nil, List.sum_nil] at hsum
      omega
    have pc' := placeCheck_of (hpl w hw)
    exact ⟨by rw [CPolynomial.leadingCoeff_toPoly]; exact (monic_of_checkIrrQZ pc'.πIrr).leadingCoeff,
      irreducible_of_checkIrrQZ _ _ _ pc'.πIrr⟩
  have hnew : ∀ fw ∈ s.fins, checkFibre C (powB C.n) (fibreOfN F C fw.π N') = true := fun fw hfw =>
    checkFibre_fibreOfN F C h fw.π (hpi fw hfw).1 (hpi fw hfw).2 N' hN
  -- each rebuilt fibre names the old one's places
  have hrep : ∀ fw ∈ s.fins, ∃ hlen : (fibreOfN F C fw.π N').places.length = fw.places.length,
      ∀ (k : Fin (fibreOfN F C fw.π N').places.length) (P : Ideal (OC C)),
        PlaceIs C ((fibreOfN F C fw.π N').places.get k) P ↔ PlaceIs C (fw.places.get (Fin.cast hlen k)) P := by
    intro fw hfw
    have h1 := hF.fibs fw hfw
    have h2 := hnew fw hfw
    conv at h1 => rw [hfib fw hfw]
    rw [fibreOfN_eq_rep] at h2
    have := rep_placeIs_of (powB C.n) (mcPow C) hF.fin (fibreOf F C fw.π) _ h1 h2
    rwa [← hfib fw hfw] at this
  have hps : (s.fins.map fun fw => fibreOfN F C fw.π N').map (·.π) = s.fins.map (·.π) := by
    rw [List.map_map]; exact List.map_congr_left fun fw _ => fibreOfN_π F C fw.π N'
  refine ⟨?_, ?_, ?_⟩
  · -- the support check
    have hall : (s.fins.map fun fw => fibreOfN F C fw.π N').all (checkFibre C (powB C.n)) = true := by
      rw [List.all_eq_true]; intro fw' hfw'
      obtain ⟨fw, hfw, rfl⟩ := List.mem_map.1 hfw'
      exact hnew fw hfw
    have hs' := hs
    unfold checkSuppP at hs' ⊢
    simp only [Bool.and_eq_true] at hs' ⊢
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, h5⟩, h6⟩, h7⟩ := hs'
    exact ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, hall⟩, h5⟩, h6⟩, by rw [hps]; exact h7⟩
  · -- the multiplicities' shape
    have hlenp : ∀ fw ∈ s.fins, (fibreOfN F C fw.π N').places.length = fw.places.length :=
      fun fw hfw => (hrep fw hfw).1
    unfold checkMults
    simp only [List.length_map]
    rw [zip_map_left', List.all_map]
    have hall : ((s.fins.zip m.fin).all ((fun fm : FibreW × List ℤ => fm.2.length == fm.1.places.length) ∘
        fun p => (fibreOfN F C p.1.π N', p.2))) = (s.fins.zip m.fin).all fun fm => fm.2.length == fm.1.places.length := by
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      constructor
      · intro hh p hp
        have := hh p hp
        simp only [Function.comp_apply, hlenp p.1 (List.of_mem_zip hp).1] at this
        exact this
      · intro hh p hp
        simp only [Function.comp_apply, hlenp p.1 (List.of_mem_zip hp).1]
        exact hh p hp
    rw [hall]
  · -- the divisor
    funext P
    cases P with
    | inr w => rfl
    | inl v =>
      simp only [wdivFun]
      rw [zip_map_left', List.flatMap_map, List.map_flatMap, List.map_flatMap]
      congr 1
      refine List.flatMap_congr fun p hp => ?_
      obtain ⟨hlen, hiff⟩ := hrep p.1 (List.of_mem_zip hp).1
      -- the zipped places, index by index
      apply List.ext_getElem
      · simp [hlen]
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_zip]
        have hi : i < (fibreOfN F C p.1.π N').places.length := by simp at h1; omega
        have := hiff ⟨i, hi⟩ v.asIdeal
        simp only [List.get_eq_getElem, Fin.coe_cast] at this
        rw [if_congr this rfl rfl]

end Risch.AlgC.M1
