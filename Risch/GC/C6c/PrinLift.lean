import Risch.GC.C6c.Defs

/-!
# ADR 0065 C6c-2: the Newton lift of place witnesses (S7 `liftSuppC_spec`)

One Newton step (`liftW1`) on a witness that passes `checkPlaceK`:
* **algebra** (`newton_core`): with `F = t^M·F̃` and `h = F̃ mod t`, `h(z₀) = 0`, the shifted `F̃(z₀ + tZ)` is
  `t·F̃₂(Z)` with `F̃₂ mod t = a + h′(z₀)·Z` (`binomExpansion`);
* **the series** (`fPS_liftW1`): `f(x(t), Y_{N+1} + t^{N+1}Z) = F(z₀ + tZ)`;
* **the checks** (`hensel_checks_of`): the computed `G` of the lifted witness passes the Hensel conjuncts, and the
  uniformizer, residue-generator and separator conjuncts read the same true series at a higher precision
  (`sord_eq_transfer`, `lt_sord_transfer`);
* **the places** (`placeIs_liftW1_iff`): an expansion of the lifted witness is one of the old witness, and
  conversely (the next coefficient of `y` is the Newton value, `newton_coeff`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GC.C6c

open CompPoly Risch Risch.GC Polynomial
open Risch.AlgC (IrrCertSystem)

local notation "tp" => CPolynomial.toPoly

/-! The Newton step's algebra, the lifted witness's checks and places (`checkPlaceK_liftW1`, `placeIs_liftW1_iff`,
`liftWN_fields`, `checkPlaceK_liftWN`, `placeIs_liftWN_iff`, `checkFibreK_liftFN`) are in `Risch.GC.C4.Lift` (moved
verbatim, ADR 0065 §28.21). -/

section LiftN

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W] {S : IrrCertSystem K W}
  {B : OrderBasis K} {π : Poly K}

lemma liftSuppC_fins (C : Curve K) (s : Risch.GC.K.WSuppK K W) (N : ℕ) :
    (liftSuppC C s N).fins = s.fins.map fun fw => liftFN C fw N := rfl

lemma liftSuppC_inf (C : Curve K) (s : Risch.GC.K.WSuppK K W) (N : ℕ) :
    (liftSuppC C s N).inf = liftFN C.atInf s.inf N := rfl

open Classical in
lemma map_zip_lift {Q : Risch.GC.K.PlaceWK K W → Prop} (f : Risch.GC.K.PlaceWK K W → Risch.GC.K.PlaceWK K W)
    (ps : List (Risch.GC.K.PlaceWK K W)) (l : List ℤ) (h : ∀ w ∈ ps, (Q (f w) ↔ Q w)) :
    ((ps.map f).zip l).map (fun wk => if Q wk.1 then wk.2 else 0) =
      (ps.zip l).map (fun wk => if Q wk.1 then wk.2 else 0) := by
  rw [List.zip_map_left, List.map_map]
  refine List.map_congr_left fun wk hwk => ?_
  obtain ⟨a, b⟩ := wk
  have ha := (List.of_mem_zip hwk).1
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq]
  by_cases hq : Q a
  · rw [if_pos hq, if_pos ((h a ha).2 hq)]
  · rw [if_neg hq, if_neg (fun h' => hq ((h a ha).1 h'))]

open Classical in
lemma map_flatMap_lift {Q : Risch.GC.K.PlaceWK K W → Prop} (f : Risch.GC.K.PlaceWK K W → Risch.GC.K.PlaceWK K W)
    (fins : List (Risch.GC.K.FibreWK K W)) (ms : List (List ℤ))
    (h : ∀ fw ∈ fins, ∀ w ∈ fw.places, (Q (f w) ↔ Q w)) :
    (((fins.map fun fw => ({ fw with places := fw.places.map f } : Risch.GC.K.FibreWK K W)).zip ms).flatMap
      fun fm => fm.1.places.zip fm.2).map (fun wk => if Q wk.1 then wk.2 else 0) =
    ((fins.zip ms).flatMap fun fm => fm.1.places.zip fm.2).map (fun wk => if Q wk.1 then wk.2 else 0) := by
  rw [List.zip_map_left, List.flatMap_map, List.map_flatMap, List.map_flatMap]
  refine List.flatMap_congr fun x hx => ?_
  exact map_zip_lift f _ _ (h _ (List.of_mem_zip (show (x.1, x.2) ∈ fins.zip ms from hx)).1)

end LiftN

/-! ## S7 -/

section Spec

variable {K : Type} [Field K] [DecidableEq K] {W : Type} [Inhabited W]

/-- **C6c-2-S7 `liftSuppC_spec`.** Lifting keeps `SuppFacts`, the shape, the named places (so `wdivFun`) and the
fibres' `π`, and gives every place at least `N` coefficients. -/
theorem liftSuppC_spec (S : IrrCertSystem K W) [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)]
    [Algebra.IsSeparable (RatFunc K) (FF C)] {B : OrderBasis K} {mc : MaxCert K} {Bs : OrderBasis K}
    {mcs : MaxCert K} (s : Risch.GC.K.WSuppK K W) (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (N : ℕ) :
    Risch.GC.K.SuppFacts S C B mc Bs mcs (liftSuppC C s N) ∧
      (∀ m, Risch.GC.K.checkMults (liftSuppC C s N) m = Risch.GC.K.checkMults s m) ∧
      (∀ m, Risch.GC.K.wdivFun C (liftSuppC C s N) m = Risch.GC.K.wdivFun C s m) ∧
      (liftSuppC C s N).fins.map (·.π) = s.fins.map (·.π) ∧
      (∀ fw ∈ (liftSuppC C s N).fins, ∀ w ∈ fw.places, N ≤ w.ys.length) ∧
      ∀ w ∈ (liftSuppC C s N).inf.places, N ≤ w.ys.length := by
  have hfinpl : ∀ fw ∈ s.fins, ∀ w ∈ fw.places, Risch.GC.K.checkPlaceK S C B fw.π w = true := fun fw hfw w hw => by
    have h := hs.fibs fw hfw
    simp only [Risch.GC.K.checkFibreK, Bool.and_eq_true, List.all_eq_true] at h
    exact (h.1.1.1 w hw).1
  have hinfpl : ∀ w ∈ s.inf.places, Risch.GC.K.checkPlaceK S C.atInf Bs s.inf.π w = true := fun w hw => by
    have h := hs.fibInf
    simp only [Risch.GC.K.checkFibreK, Bool.and_eq_true, List.all_eq_true] at h
    exact (h.1.1.1 w hw).1
  have hπ : (liftSuppC C s N).fins.map (·.π) = s.fins.map (·.π) := by
    rw [liftSuppC_fins, List.map_map]; rfl
  refine ⟨⟨hs.fin, hs.span, hs.inf, fun fw hfw => ?_, ?_, hs.piInf, fun i j hi hj hij => ?_⟩, fun m => ?_,
    fun m => ?_, hπ, fun fw hfw w hw => ?_, fun w hw => ?_⟩
  · rw [liftSuppC_fins] at hfw
    obtain ⟨fw0, hfw0, rfl⟩ := List.mem_map.1 hfw
    exact checkFibreK_liftFN C (hs.fibs fw0 hfw0) N
  · exact checkFibreK_liftFN C.atInf hs.fibInf N
  · have := hs.dist i j (by simpa [liftSuppC_fins] using hi) (by simpa [liftSuppC_fins] using hj) hij
    simpa [liftSuppC_fins, List.getElem?_map, Function.comp_def, liftFN] using this
  · simp [Risch.GC.K.checkMults, liftSuppC_fins, liftSuppC_inf, List.zip_map_left, Function.comp_def, liftFN]
  · funext P
    cases P with
    | inl v =>
      simp only [Risch.GC.K.wdivFun]
      rw [liftSuppC_fins]
      congr 1
      exact map_flatMap_lift (Q := fun w => Risch.GC.K.PlaceIs C w v.asIdeal) (fun w => liftWN C w N) s.fins m.fin fun fw hfw w hw =>
        placeIs_liftWN_iff C (hfinpl fw hfw w hw) N _
    | inr w =>
      simp only [Risch.GC.K.wdivFun]
      rw [liftSuppC_inf]
      congr 1
      exact map_zip_lift (Q := fun w' => Risch.GC.K.PlaceIs C.atInf w' w.1.asIdeal) (fun w => liftWN C.atInf w N) _ _ fun w' hw' =>
        placeIs_liftWN_iff C.atInf (hinfpl w' hw') N _
  · rw [liftSuppC_fins] at hfw
    obtain ⟨fw0, -, rfl⟩ := List.mem_map.1 hfw
    obtain ⟨w0, -, rfl⟩ := List.mem_map.1 hw
    rw [(liftWN_fields C w0 N).2.2.2.2]; omega
  · rw [liftSuppC_inf] at hw
    obtain ⟨w0, -, rfl⟩ := List.mem_map.1 hw
    rw [(liftWN_fields C.atInf w0 N).2.2.2.2]; omega

end Spec



end Risch.GC.C6c
