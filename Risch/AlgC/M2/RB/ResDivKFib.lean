import Risch.AlgC.M2.FibreW

/-!
# ADR 0058 part B, B3: a checked fibre from witnesses with *given* separators

`fibreW_of_seps` is part A's `exists_fibreW_of'` with the separators supplied instead of chosen:
if every listed separator lies in the `i`-th place and not in the `j`-th (semantically), the
fibre with those separators checks. Used by S19K: `resDivNF`'s separators are computed (`sepFK`).
-/

namespace Risch.G5.K

open Risch.GC Risch.GC.K
open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open Polynomial Risch.GC CompPoly IsDedekindDomain Valued

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}

theorem fibreW_of_seps (hB : Risch.GC.K.BasisFacts C B mc)
    (hspan : B.span C = (integralClosure (Polynomial K) (FF C)).toSubmodule) (π : (Poly K))
    (hπ : Irreducible (CPolynomial.toPoly π))
    (ws : List (PlaceWK K W))
    (hws : ∀ w ∈ ws, checkPlaceK S C B π w = true)
    (hpl : ∀ v : HeightOneSpectrum (Risch.GC.K.OC C), v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}) →
        ∃! i : Fin ws.length, Risch.GC.K.PlaceIs C (ws.get i) v.asIdeal)
    (sep : List (List (Poly K))) (hsepL : sep.length = (Risch.GC.K.fibrePairs ws.length).length)
    (hsep : ∀ k (hk : k < (Risch.GC.K.fibrePairs ws.length).length) (Qi Qj : Ideal (Risch.GC.K.OC C)),
      Risch.GC.K.PlaceIs C (ws.getD ((Risch.GC.K.fibrePairs ws.length)[k]).1 default) Qi →
      Risch.GC.K.PlaceIs C (ws.getD ((Risch.GC.K.fibrePairs ws.length)[k]).2 default) Qj →
      Risch.GC.K.zOC hB (sep.getD k []) ∈ Qi ∧ Risch.GC.K.zOC hB (sep.getD k []) ∉ Qj) :
    checkFibreK S C B ⟨π, ws, sep⟩ = true := by
  classical
  have hmax := hB
  have hwsi : ∀ i : Fin ws.length, checkPlaceK S C B π (ws.get i) = true := fun i =>
    hws _ (List.get_mem _ _)
  have hQ : ∀ i : Fin ws.length, ∃ v : HeightOneSpectrum (Risch.GC.K.OC C), Risch.GC.K.PlaceIs C (ws.get i) v.asIdeal := by
    intro i
    obtain ⟨Q, hQ⟩ := placeIs_of_check C B mc hmax (hwsi i)
    obtain ⟨hM, hL, -, -⟩ := placeIs_facts hmax (hwsi i) hQ
    exact ⟨⟨Q, hM.isPrime, ne_bot_of_liesOver hπ hL⟩, hQ⟩
  choose v hv using hQ
  have hfacts := fun i => placeIs_facts hmax (hwsi i) (hv i)
  have hvinj : Function.Injective v := by
    intro i j hij
    obtain ⟨k, -, hk⟩ := hpl (v i) (hfacts i).2.1
    have h1 := hk i (hv i)
    have h2 := hk j (by rw [hij]; exact hv j)
    rw [h1, h2]
  have hsurj : ∀ Q : Ideal (Risch.GC.K.OC C), Q.IsPrime → Q.LiesOver (Ideal.span {CPolynomial.toPoly π}) →
      ∃ i, Q = (v i).asIdeal := by
    intro Q hQp hQl
    obtain ⟨i, hi, -⟩ := hpl ⟨Q, hQp, ne_bot_of_liesOver hπ hQl⟩ hQl
    exact ⟨i, placeIs_eq_of_check_of hB hspan (hwsi i) hi (hv i)⟩
  have hπdeg : 0 < π.natDegree := by
    rw [CPolynomial.natDegree_toPoly]
    exact Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hπ)
  have hsum : (ws.map fun w => w.e * (w.μ.natDegree / π.natDegree)).sum = C.n := by
    have : (Ideal.span {CPolynomial.toPoly π}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hπ
    set p := Ideal.span {CPolynomial.toPoly π} with hp
    have hof := hmax.order
    have hsumP := Ideal.sum_ramification_inertia_eq_finrank p (Risch.GC.K.OC C)
    rw [Risch.GC.K.finrank_OC, Risch.GC.K.finrank_FF C hof.valid.1] at hsumP
    let φ : Fin ws.length → p.primesOver (Risch.GC.K.OC C) := fun i =>
      ⟨(v i).asIdeal, (v i).isPrime, (hfacts i).2.1⟩
    have hφ : Function.Bijective φ := by
      refine ⟨fun i j hij => hvinj (HeightOneSpectrum.ext (congrArg Subtype.val hij)), fun q => ?_⟩
      obtain ⟨i, hi⟩ := hsurj q.1 q.2.1 q.2.2
      exact ⟨i, Subtype.ext hi.symm⟩
    set g : p.primesOver (Risch.GC.K.OC C) → ℕ := fun q => q.1.ramificationIdx K[X] * q.1.inertiaDeg K[X]
    rw [← hsumP, ← Fintype.sum_bijective φ hφ (fun i => g (φ i)) g (fun _ => rfl)]
    rw [← Fin.sum_univ_fun_getElem ws (fun w : (PlaceWK K W) => w.e * (w.μ.natDegree / π.natDegree))]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨-, -, he, hd⟩ := hfacts i
    change _ = (v i).asIdeal.ramificationIdx K[X] * (v i).asIdeal.inertiaDeg K[X]
    rw [he]
    show (ws.get i).e * ((ws.get i).μ.natDegree / π.natDegree) = _
    rw [hd, Nat.mul_div_cancel_left _ hπdeg]
  simp only [checkFibreK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq,
    gt_iff_lt]
  refine ⟨⟨⟨fun w hw => ?_, hsum⟩, by rw [hsepL]; simp [Risch.GC.K.fibrePairs]⟩, fun x hx => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    refine ⟨hws _ hw, ?_⟩
    have hd := (hfacts ⟨i, hi⟩).2.2.2
    simp only [List.get_eq_getElem] at hd
    rw [hd, Nat.mul_mod_right]
  · change x ∈ (Risch.GC.K.fibrePairs ws.length).zip sep at hx
    obtain ⟨k, hk, hxk⟩ := List.getElem_of_mem hx
    rw [List.length_zip, hsepL, min_self] at hk
    have hxe : x = ((Risch.GC.K.fibrePairs ws.length)[k], sep.getD k []) := by
      rw [← hxk, List.getElem_zip, List.getD_eq_getElem _ _ (by omega)]
    obtain ⟨hij, hjr⟩ := Risch.GC.K.mem_fibrePairs (List.getElem_mem hk)
    have gi : ws.getD ((Risch.GC.K.fibrePairs ws.length)[k]).1 default =
        ws.get ⟨_, (by omega : ((Risch.GC.K.fibrePairs ws.length)[k]).1 < ws.length)⟩ := by
      rw [List.getD_eq_getElem _ _ (by omega)]; rfl
    have gj : ws.getD ((Risch.GC.K.fibrePairs ws.length)[k]).2 default = ws.get ⟨_, hjr⟩ := by
      rw [List.getD_eq_getElem _ _ hjr]; rfl
    obtain ⟨hmi, hmj⟩ := hsep k hk _ _ (gi ▸ hv _) (gj ▸ hv _)
    subst hxe
    simp only []
    rw [gi, gj]
    refine ⟨⟨⟨den_visible (hwsi _) _, (mem_iff_reading_of hB (hwsi _) (hv _) _).1 hmi⟩,
      by have := den_visible (hwsi ⟨_, hjr⟩) (sep.getD k []); omega⟩,
      notmem_reading_of hB (hwsi _) (hv _) _ hmj⟩

/-- **Re-separating a checked fibre:** a checked fibre stays checked with any separators that
separate its places semantically. -/
theorem checkFibreK_resep (hB : Risch.GC.K.BasisFacts C B mc)
    (hspan : B.span C = (integralClosure (Polynomial K) (FF C)).toSubmodule) {π : Poly K}
    (hπ : Irreducible (CPolynomial.toPoly π)) {ws : List (PlaceWK K W)} {sep' : List (List (Poly K))}
    (h : checkFibreK S C B ⟨π, ws, sep'⟩ = true)
    (sep : List (List (Poly K))) (hsepL : sep.length = (Risch.GC.K.fibrePairs ws.length).length)
    (hsep : ∀ k (hk : k < (Risch.GC.K.fibrePairs ws.length).length) (Qi Qj : Ideal (Risch.GC.K.OC C)),
      Risch.GC.K.PlaceIs C (ws.getD ((Risch.GC.K.fibrePairs ws.length)[k]).1 default) Qi →
      Risch.GC.K.PlaceIs C (ws.getD ((Risch.GC.K.fibrePairs ws.length)[k]).2 default) Qj →
      Risch.GC.K.zOC hB (sep.getD k []) ∈ Qi ∧ Risch.GC.K.zOC hB (sep.getD k []) ∉ Qj) :
    checkFibreK S C B ⟨π, ws, sep⟩ = true := by
  refine fibreW_of_seps hB hspan π hπ ws (Risch.GC.K.checkFibre_spec h).1 (fun v hlo => ?_) sep hsepL hsep
  obtain ⟨P, -, hP, -, hcomp⟩ := Risch.GC.K.fibre_complete_of_basis B mc hB _ h
  obtain ⟨i, hi⟩ := hcomp v.asIdeal v.isPrime hlo
  have hvi : Risch.GC.K.PlaceIs C (ws.get i) v.asIdeal := by
    obtain ⟨ε, hε, hv⟩ := hP i
    exact ⟨ε, hε, hi ▸ hv⟩
  refine ⟨i, hvi, fun j hj => ?_⟩
  by_contra hne
  exact Risch.GC.K.placeIs_inj hB ⟨π, ws, sep'⟩ h (i := j) (i' := i) hne hj hvi

end Risch.G5.K
