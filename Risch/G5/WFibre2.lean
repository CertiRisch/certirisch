import Risch.G5.WFibre
import Risch.G5.PrinComplete

/-!
# Milestone W (W3, ADR 0038 amendment G): one prime per witness; G-S3 `exists_fibreW`

* `placeIs_eq_of_check`: a checked witness names one prime (membership of `z_u` is read off the
  witness's series, `sep_mem` and its converse `sepI_of_mem`, with no reference to the expansion; every
  element has coordinates in `B`).
* **G-S3 (signed off, 2026-11-19; statement verbatim, v2).** Checked witnesses over `π` naming each
  place over `π` exactly once, at any precision, form a checked fibre with some separators: the count
  `Σ e·f = n` (`Ideal.sum_ramification_inertia_eq_finrank`), and for `i < j` an element of `Pᵢ \ Pⱼ`,
  read at the two witnesses by `sepI_of_mem`, `sepJ_of_not_mem` (review L-1).
-/

namespace Risch.G5

open Polynomial Risch.GC CompPoly IsDedekindDomain Valued

section One

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}

/-- Membership in the place of a checked witness, read off its series. -/
lemma mem_iff_reading_of (hB : BasisFacts C B mc) {π : PQ} {w : PlaceW}
    (h : checkPlace C B π w = true) {Q : Ideal (OC C)} (hQ : PlaceIs C w Q) (u : List PQ) :
    zOC (hB) u ∈ Q ↔
      sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).1 >
      sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).2 := by
  have hmax := hB
  have pc := placeCheck_of h
  haveI : Fact (Irreducible (CPolynomial.toPoly w.μ)) := ⟨irreducible_of_checkIrrQZ _ _ _ pc.μIrr⟩
  have hμm := monic_of_checkIrrQZ pc.μIrr
  obtain ⟨ε, hε, hv⟩ := hQ
  haveI := placeW_isMaximal hε pc
  obtain ⟨hu1, hu2⟩ := unif_facts hε hmax pc
  have hP : Q = placeW hε :=
    isPlaceValuation_unique hv (isPlaceValuation_of_uniformizer _ _ _ (zOC hmax w.unif) hu1 hu2)
  subst hP
  have hT : w.ys.length ≤ max (w.M + 1) (w.ys.length + 1) := by omega
  exact ⟨fun hm => sepI_of_mem hε hmax hμm hT u (den_visible h u) hm,
    fun h2 => sep_mem hε hmax hμm hT u (den_visible h u) h2⟩

lemma mem_iff_reading (hB : checkMax C B mc = true) {π : PQ} {w : PlaceW}
    (h : checkPlace C B π w = true) {Q : Ideal (OC C)} (hQ : PlaceIs C w Q) (u : List PQ) :
    zOC (checkMaxAt_basis (checkMaxAt_of_checkMax hB)) u ∈ Q ↔
      sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).1 >
      sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).2 := by
  classical
  exact mem_iff_reading_of (hB := checkMaxAt_basis (checkMaxAt_of_checkMax hB)) (π := π) (w := w) (h := h) (Q := Q) (hQ := hQ) (u := u)

/-- **A checked witness names one prime.** -/
lemma placeIs_eq_of_check_of (hB : BasisFacts C B mc)
    (hspan : B.span C = (integralClosure (Polynomial ℚ) (FF C)).toSubmodule) {π : PQ} {w : PlaceW}
    (h : checkPlace C B π w = true) {Q Q' : Ideal (OC C)} (hQ : PlaceIs C w Q)
    (hQ' : PlaceIs C w Q') : Q = Q' := by
  ext z
  obtain ⟨u, -, hu⟩ := exists_coords_of hB hspan z.1 z.2
  have hz : zOC (hB) u = z := Subtype.ext hu
  rw [← hz, mem_iff_reading_of hB h hQ u, mem_iff_reading_of hB h hQ' u]

lemma placeIs_eq_of_check (hB : checkMax C B mc = true) {π : PQ} {w : PlaceW}
    (h : checkPlace C B π w = true) {Q Q' : Ideal (OC C)} (hQ : PlaceIs C w Q)
    (hQ' : PlaceIs C w Q') : Q = Q' := by
  classical
  exact placeIs_eq_of_check_of (hB := checkMaxAt_basis (checkMaxAt_of_checkMax hB))
    (hspan := span_eq_integralClosure C B mc hB) (π := π) (w := w) (h := h) (Q := Q) (Q' := Q') (hQ := hQ) (hQ' := hQ')

/-- Non-membership in the place of a checked witness, read off its series. -/
lemma notmem_reading_of (hB : BasisFacts C B mc) {π : PQ} {w : PlaceW}
    (h : checkPlace C B π w = true) {Q : Ideal (OC C)} (hQ : PlaceIs C w Q) (u : List PQ)
    (hnm : zOC (hB) u ∉ Q) :
    sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).1 =
      sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).2 := by
  have hmax := hB
  have pc := placeCheck_of h
  haveI : Fact (Irreducible (CPolynomial.toPoly w.μ)) := ⟨irreducible_of_checkIrrQZ _ _ _ pc.μIrr⟩
  have hμm := monic_of_checkIrrQZ pc.μIrr
  obtain ⟨ε, hε, hv⟩ := hQ
  haveI := placeW_isMaximal hε pc
  obtain ⟨hu1, hu2⟩ := unif_facts hε hmax pc
  have hP : Q = placeW hε :=
    isPlaceValuation_unique hv (isPlaceValuation_of_uniformizer _ _ _ (zOC hmax w.unif) hu1 hu2)
  subst hP
  have hT : w.ys.length ≤ max (w.M + 1) (w.ys.length + 1) := by omega
  exact sepJ_of_not_mem hε hmax hμm hT u (by have := den_visible h u; omega) hnm

lemma notmem_reading (hB : checkMax C B mc = true) {π : PQ} {w : PlaceW}
    (h : checkPlace C B π w = true) {Q : Ideal (OC C)} (hQ : PlaceIs C w Q) (u : List PQ)
    (hnm : zOC (checkMaxAt_basis (checkMaxAt_of_checkMax hB)) u ∉ Q) :
    sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).1 =
      sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).2 := by
  classical
  exact notmem_reading_of (hB := checkMaxAt_basis (checkMaxAt_of_checkMax hB)) (π := π) (w := w) (h := h) (Q := Q) (hQ := hQ) (u := u) (hnm := hnm)

/-- A prime over `(π)`, `π` irreducible, is a height-one prime. -/
lemma ne_bot_of_liesOver {π : PQ} (hπ : Irreducible (CPolynomial.toPoly π)) {Q : Ideal (OC C)}
    (hQ : Q.LiesOver (Ideal.span {CPolynomial.toPoly π})) : Q ≠ ⊥ := by
  intro hb
  have hπ' := hQ.over
  rw [hb] at hπ'
  have : Ideal.span {CPolynomial.toPoly π} = ⊥ := by
    rw [hπ']; exact Ideal.comap_bot_of_injective _ (algebraMap_OC_injective C)
  rw [Ideal.span_singleton_eq_bot] at this
  exact hπ.ne_zero this

end One

section Witnesses

variable (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
  (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
  (B : OrderBasis) (mc : MaxCert) (hB : checkMax C B mc = true)

include hf gw hgw in
/-- **G-S3 (W3).** Checked witnesses naming each place over `π` exactly once, at any precision,
form a checked fibre with some separators (v2, review L-1, L-2: no precision bound and no `e = 1`
hypothesis are needed). -/
theorem exists_fibreW_of (hB : BasisFacts C B mc) (hspan : B.span C = (integralClosure (Polynomial ℚ) (FF C)).toSubmodule) (π : PQ) (hπm : (CPolynomial.toPoly π).Monic)
    (hπ : Irreducible (CPolynomial.toPoly π))
    (hπf : IsCoprime (CPolynomial.toPoly π) (CPolynomial.toPoly f)) (ws : List PlaceW)
    (hws : ∀ w ∈ ws, checkPlace C B π w = true)
    (hpl : ∀ v : HeightOneSpectrum (OC C), v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}) →
        ∃! i : Fin ws.length, PlaceIs C (ws.get i) v.asIdeal) :
    ∃ sep : List (List PQ), checkFibre C B ⟨π, ws, sep⟩ = true := by
  classical
  have hmax := hB
  have hwsi : ∀ i : Fin ws.length, checkPlace C B π (ws.get i) = true := fun i =>
    hws _ (List.get_mem _ _)
  -- each witness's prime
  have hQ : ∀ i : Fin ws.length, ∃ v : HeightOneSpectrum (OC C), PlaceIs C (ws.get i) v.asIdeal := by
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
  have hsurj : ∀ Q : Ideal (OC C), Q.IsPrime → Q.LiesOver (Ideal.span {CPolynomial.toPoly π}) →
      ∃ i, Q = (v i).asIdeal := by
    intro Q hQp hQl
    obtain ⟨i, hi, -⟩ := hpl ⟨Q, hQp, ne_bot_of_liesOver hπ hQl⟩ hQl
    exact ⟨i, placeIs_eq_of_check_of hB hspan (hwsi i) hi (hv i)⟩
  have hπdeg : 0 < π.natDegree := by
    rw [CPolynomial.natDegree_toPoly]
    exact Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hπ)
  -- the count `Σ e·f = n`
  have hsum : (ws.map fun w => w.e * (w.μ.natDegree / π.natDegree)).sum = C.n := by
    haveI : (Ideal.span {CPolynomial.toPoly π}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hπ
    set p := Ideal.span {CPolynomial.toPoly π} with hp
    have hof := hmax.order
    have hsumP := Ideal.sum_ramification_inertia_eq_finrank p (OC C)
    rw [finrank_OC, finrank_FF C hof.valid.1] at hsumP
    let φ : Fin ws.length → p.primesOver (OC C) := fun i =>
      ⟨(v i).asIdeal, (v i).isPrime, (hfacts i).2.1⟩
    have hφ : Function.Bijective φ := by
      refine ⟨fun i j hij => hvinj (HeightOneSpectrum.ext (congrArg Subtype.val hij)), fun q => ?_⟩
      obtain ⟨i, hi⟩ := hsurj q.1 q.2.1 q.2.2
      exact ⟨i, Subtype.ext hi.symm⟩
    set g : p.primesOver (OC C) → ℕ := fun q => q.1.ramificationIdx ℚ[X] * q.1.inertiaDeg ℚ[X]
    rw [← hsumP, ← Fintype.sum_bijective φ hφ (fun i => g (φ i)) g (fun _ => rfl)]
    rw [← Fin.sum_univ_fun_getElem ws (fun w : PlaceW => w.e * (w.μ.natDegree / π.natDegree))]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨-, -, he, hd⟩ := hfacts i
    change _ = (v i).asIdeal.ramificationIdx ℚ[X] * (v i).asIdeal.inertiaDeg ℚ[X]
    rw [he]
    show (ws.get i).e * ((ws.get i).μ.natDegree / π.natDegree) = _
    rw [hd, Nat.mul_div_cancel_left _ hπdeg]
  -- separators
  have hsepU : ∀ i j : Fin ws.length, i ≠ j → ∃ u : List PQ,
      zOC hmax u ∈ (v i).asIdeal ∧ zOC hmax u ∉ (v j).asIdeal := by
    intro i j hij
    have hne : (v i).asIdeal ≠ (v j).asIdeal := fun h => hij (hvinj (HeightOneSpectrum.ext h))
    have hnle : ¬ (v i).asIdeal ≤ (v j).asIdeal := fun hle =>
      hne ((hfacts i).1.eq_of_le (hfacts j).1.ne_top hle)
    obtain ⟨z, hzi, hzj⟩ := SetLike.not_le_iff_exists.1 hnle
    obtain ⟨u, -, hu⟩ := exists_coords_of hB hspan z.1 z.2
    have hz : zOC hmax u = z := Subtype.ext hu
    exact ⟨u, by rw [hz]; exact hzi, by rw [hz]; exact hzj⟩
  choose U hU using hsepU
  let sepOf : ℕ × ℕ → List PQ := fun x =>
    if h : x.1 < x.2 ∧ x.2 < ws.length then
      U ⟨x.1, by omega⟩ ⟨x.2, h.2⟩ (fun e => by have := congrArg Fin.val e; simp at this; omega)
    else []
  refine ⟨(fibrePairs ws.length).map sepOf, ?_⟩
  simp only [checkFibre, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq,
    gt_iff_lt]
  refine ⟨⟨⟨fun w hw => ?_, hsum⟩, by simp [fibrePairs]⟩, fun x hx => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    refine ⟨hws _ hw, ?_⟩
    have hd := (hfacts ⟨i, hi⟩).2.2.2
    simp only [List.get_eq_getElem] at hd
    rw [hd, Nat.mul_mod_right]
  · change x ∈ (fibrePairs ws.length).zip ((fibrePairs ws.length).map sepOf) at hx
    obtain ⟨k, hk, hxk⟩ := List.getElem_of_mem hx
    rw [List.length_zip, List.length_map, min_self] at hk
    have hxe : x = ((fibrePairs ws.length)[k], sepOf (fibrePairs ws.length)[k]) := by
      rw [← hxk, List.getElem_zip, List.getElem_map]
    obtain ⟨hij, hjr⟩ := mem_fibrePairs (List.getElem_mem hk)
    subst hxe
    simp only []
    set i := (fibrePairs ws.length)[k].1
    set j := (fibrePairs ws.length)[k].2
    have hsx : sepOf (i, j) = U ⟨i, by omega⟩ ⟨j, hjr⟩
        (fun e => by have := congrArg Fin.val e; simp at this; omega) := by
      simp [sepOf, hij, hjr]
    have hpair : (fibrePairs ws.length)[k] = (i, j) := rfl
    rw [hpair, hsx]
    obtain ⟨hmi, hmj⟩ := hU ⟨i, by omega⟩ ⟨j, hjr⟩ (fun e => by
      have := congrArg Fin.val e; simp at this; omega)
    have gi : ws.getD i default = ws.get ⟨i, by omega⟩ := by
      rw [List.getD_eq_getElem _ _ (by omega)]; rfl
    have gj : ws.getD j default = ws.get ⟨j, hjr⟩ := by
      rw [List.getD_eq_getElem _ _ hjr]; rfl
    rw [gi, gj]
    refine ⟨⟨⟨den_visible (hwsi _) _, (mem_iff_reading_of hB (hwsi _) (hv _) _).1 hmi⟩,
      by have := den_visible (hwsi ⟨j, hjr⟩) (U ⟨i, by omega⟩ ⟨j, hjr⟩ (fun e => by
        have := congrArg Fin.val e; simp at this; omega)); omega⟩,
      notmem_reading_of hB (hwsi _) (hv _) _ hmj⟩

include hf gw hgw hB in
/-- **G-S3 (W3).** Checked witnesses naming each place over `π` exactly once, at any precision,
form a checked fibre with some separators (v2, review L-1, L-2: no precision bound and no `e = 1`
hypothesis are needed). -/
theorem exists_fibreW (π : PQ) (hπm : (CPolynomial.toPoly π).Monic)
    (hπ : Irreducible (CPolynomial.toPoly π))
    (hπf : IsCoprime (CPolynomial.toPoly π) (CPolynomial.toPoly f)) (ws : List PlaceW)
    (hws : ∀ w ∈ ws, checkPlace C B π w = true)
    (hpl : ∀ v : HeightOneSpectrum (OC C), v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}) →
        ∃! i : Fin ws.length, PlaceIs C (ws.get i) v.asIdeal) :
    ∃ sep : List (List PQ), checkFibre C B ⟨π, ws, sep⟩ = true := by
  classical
  exact exists_fibreW_of (hB := checkMaxAt_basis (checkMaxAt_of_checkMax hB)) (hspan := span_eq_integralClosure C B mc hB) (hf := hf) (gw := gw) (hgw := hgw) (π := π) (hπm := hπm) (hπ := hπ) (hπf := hπf) (ws := ws) (hws := hws) (hpl := hpl)

end Witnesses

end Risch.G5
