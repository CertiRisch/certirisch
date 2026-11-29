import Risch.G5.K.WFibre
import Risch.GC.K.PrinCompleteG5

/-!
# Milestone W (W3, ADR 0038 amendment G): one prime per witness; G-S3 `exists_fibreW`

* `placeIs_eq_of_check`: a checked witness names one prime (membership of `z_u` is read off the
  witness's series, `Risch.GC.K.sep_mem` and its converse `sepI_of_mem`, with no reference to the expansion; every
  element has coordinates in `B`).
* **G-S3 (signed off, 2026-11-19; statement verbatim, v2).** Checked witnesses over `π` naming each
  place over `π` exactly once, at any precision, form a checked fibre with some separators: the count
  `Σ e·f = n` (`Ideal.sum_ramification_inertia_eq_finrank`), and for `i < j` an element of `Pᵢ \ Pⱼ`,
  read at the two witnesses by `sepI_of_mem`, `sepJ_of_not_mem` (review L-1).
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open Polynomial Risch.GC CompPoly IsDedekindDomain Valued

section One

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}

lemma mem_iff_reading_of (hB : Risch.GC.K.BasisFacts C B mc) {π : (Poly K)} {w : (PlaceWK K W)}
    (h : checkPlaceK S C B π w = true) {Q : Ideal (Risch.GC.K.OC C)} (hQ : Risch.GC.K.PlaceIs C w Q) (u : List (Poly K)) :
    Risch.GC.K.zOC (hB) u ∈ Q ↔
      sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).1 >
      sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).2 := by
  have hmax := hB
  have pc := Risch.GC.K.placeCheck_of h
  haveI : Fact (Irreducible (CPolynomial.toPoly w.μ)) := ⟨S.sound _ _ pc.μIrr⟩
  have hμm := monic_of_lc pc.μlc
  obtain ⟨ε, hε, hv⟩ := hQ
  haveI := Risch.GC.K.placeW_isMaximal hε pc
  obtain ⟨hu1, hu2⟩ := Risch.GC.K.unif_facts hε hmax pc
  have hP : Q = Risch.GC.K.placeW hε :=
    Risch.GC.K.isPlaceValuation_unique hv (Risch.GC.K.isPlaceValuation_of_uniformizer _ _ _ (Risch.GC.K.zOC hmax w.unif) hu1 hu2)
  subst hP
  have hT : w.ys.length ≤ max (w.M + 1) (w.ys.length + 1) := by omega
  exact ⟨fun hm => sepI_of_mem hε hmax hμm hT u (den_visible h u) hm,
    fun h2 => Risch.GC.K.sep_mem hε hmax hμm hT u (den_visible h u) h2⟩

/-- **A checked witness names one prime.** -/
lemma placeIs_eq_of_check_of (hB : Risch.GC.K.BasisFacts C B mc)
    (hspan : B.span C = (integralClosure (Polynomial K) (FF C)).toSubmodule) {π : (Poly K)} {w : (PlaceWK K W)}
    (h : checkPlaceK S C B π w = true) {Q Q' : Ideal (Risch.GC.K.OC C)} (hQ : Risch.GC.K.PlaceIs C w Q)
    (hQ' : Risch.GC.K.PlaceIs C w Q') : Q = Q' := by
  ext z
  obtain ⟨u, -, hu⟩ := Risch.GC.K.exists_coords_of hB hspan z.1 z.2
  have hz : Risch.GC.K.zOC (hB) u = z := Subtype.ext hu
  rw [← hz, mem_iff_reading_of hB h hQ u, mem_iff_reading_of hB h hQ' u]

/-- Non-membership in the place of a checked witness, read off its series. -/
lemma notmem_reading_of (hB : Risch.GC.K.BasisFacts C B mc) {π : (Poly K)} {w : (PlaceWK K W)}
    (h : checkPlaceK S C B π w = true) {Q : Ideal (Risch.GC.K.OC C)} (hQ : Risch.GC.K.PlaceIs C w Q) (u : List (Poly K))
    (hnm : Risch.GC.K.zOC (hB) u ∉ Q) :
    sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).1 =
      sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).2 := by
  have hmax := hB
  have pc := Risch.GC.K.placeCheck_of h
  haveI : Fact (Irreducible (CPolynomial.toPoly w.μ)) := ⟨S.sound _ _ pc.μIrr⟩
  have hμm := monic_of_lc pc.μlc
  obtain ⟨ε, hε, hv⟩ := hQ
  haveI := Risch.GC.K.placeW_isMaximal hε pc
  obtain ⟨hu1, hu2⟩ := Risch.GC.K.unif_facts hε hmax pc
  have hP : Q = Risch.GC.K.placeW hε :=
    Risch.GC.K.isPlaceValuation_unique hv (Risch.GC.K.isPlaceValuation_of_uniformizer _ _ _ (Risch.GC.K.zOC hmax w.unif) hu1 hu2)
  subst hP
  have hT : w.ys.length ≤ max (w.M + 1) (w.ys.length + 1) := by omega
  exact sepJ_of_not_mem hε hmax hμm hT u (by have := den_visible h u; omega) hnm

/-- A prime over `(π)`, `π` irreducible, is a height-one prime. -/
lemma ne_bot_of_liesOver {π : (Poly K)} (hπ : Irreducible (CPolynomial.toPoly π)) {Q : Ideal (Risch.GC.K.OC C)}
    (hQ : Q.LiesOver (Ideal.span {CPolynomial.toPoly π})) : Q ≠ ⊥ := by
  intro hb
  have hπ' := hQ.over
  rw [hb] at hπ'
  have : Ideal.span {CPolynomial.toPoly π} = ⊥ := by
    rw [hπ']; exact Ideal.comap_bot_of_injective _ (Risch.GC.K.algebraMap_OC_injective C)
  rw [Ideal.span_singleton_eq_bot] at this
  exact hπ.ne_zero this

end One

section Witnesses

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : (Poly K)) (hf : Risch.GC.K.superF C = some f)
  (gw : (GoodWK K)) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
  (B : OrderBasis K) (mc : MaxCert K) (hB : checkMax C B mc = true)

include hf gw hgw in
/-- **G-S3 (W3).** Checked witnesses naming each place over `π` exactly once, at any precision,
form a checked fibre with some separators (v2, review L-1, L-2: no precision bound and no `e = 1`
hypothesis are needed). -/
theorem exists_fibreW_of (hB : Risch.GC.K.BasisFacts C B mc) (hspan : B.span C = (integralClosure (Polynomial K) (FF C)).toSubmodule) (π : (Poly K)) (hπm : (CPolynomial.toPoly π).Monic)
    (hπ : Irreducible (CPolynomial.toPoly π))
    (hπf : IsCoprime (CPolynomial.toPoly π) (CPolynomial.toPoly f)) (ws : List (PlaceWK K W))
    (hws : ∀ w ∈ ws, checkPlaceK S C B π w = true)
    (hpl : ∀ v : HeightOneSpectrum (Risch.GC.K.OC C), v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}) →
        ∃! i : Fin ws.length, Risch.GC.K.PlaceIs C (ws.get i) v.asIdeal) :
    ∃ sep : List (List (Poly K)), checkFibreK S C B ⟨π, ws, sep⟩ = true := by
  classical
  have hmax := hB
  have hwsi : ∀ i : Fin ws.length, checkPlaceK S C B π (ws.get i) = true := fun i =>
    hws _ (List.get_mem _ _)
  -- each witness's prime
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
  -- the count `Σ e·f = n`
  have hsum : (ws.map fun w => w.e * (w.μ.natDegree / π.natDegree)).sum = C.n := by
    haveI : (Ideal.span {CPolynomial.toPoly π}).IsMaximal :=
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
  -- separators
  have hsepU : ∀ i j : Fin ws.length, i ≠ j → ∃ u : List (Poly K),
      Risch.GC.K.zOC hmax u ∈ (v i).asIdeal ∧ Risch.GC.K.zOC hmax u ∉ (v j).asIdeal := by
    intro i j hij
    have hne : (v i).asIdeal ≠ (v j).asIdeal := fun h => hij (hvinj (HeightOneSpectrum.ext h))
    have hnle : ¬ (v i).asIdeal ≤ (v j).asIdeal := fun hle =>
      hne ((hfacts i).1.eq_of_le (hfacts j).1.ne_top hle)
    obtain ⟨z, hzi, hzj⟩ := SetLike.not_le_iff_exists.1 hnle
    obtain ⟨u, -, hu⟩ := Risch.GC.K.exists_coords_of hB hspan z.1 z.2
    have hz : Risch.GC.K.zOC hmax u = z := Subtype.ext hu
    exact ⟨u, by rw [hz]; exact hzi, by rw [hz]; exact hzj⟩
  choose U hU using hsepU
  let sepOf : ℕ × ℕ → List (Poly K) := fun x =>
    if h : x.1 < x.2 ∧ x.2 < ws.length then
      U ⟨x.1, by omega⟩ ⟨x.2, h.2⟩ (fun e => by have := congrArg Fin.val e; simp at this; omega)
    else []
  refine ⟨(Risch.GC.K.fibrePairs ws.length).map sepOf, ?_⟩
  simp only [checkFibreK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq,
    gt_iff_lt]
  refine ⟨⟨⟨fun w hw => ?_, hsum⟩, by simp [Risch.GC.K.fibrePairs]⟩, fun x hx => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    refine ⟨hws _ hw, ?_⟩
    have hd := (hfacts ⟨i, hi⟩).2.2.2
    simp only [List.get_eq_getElem] at hd
    rw [hd, Nat.mul_mod_right]
  · change x ∈ (Risch.GC.K.fibrePairs ws.length).zip ((Risch.GC.K.fibrePairs ws.length).map sepOf) at hx
    obtain ⟨k, hk, hxk⟩ := List.getElem_of_mem hx
    rw [List.length_zip, List.length_map, min_self] at hk
    have hxe : x = ((Risch.GC.K.fibrePairs ws.length)[k], sepOf (Risch.GC.K.fibrePairs ws.length)[k]) := by
      rw [← hxk, List.getElem_zip, List.getElem_map]
    obtain ⟨hij, hjr⟩ := Risch.GC.K.mem_fibrePairs (List.getElem_mem hk)
    subst hxe
    simp only []
    set i := (Risch.GC.K.fibrePairs ws.length)[k].1
    set j := (Risch.GC.K.fibrePairs ws.length)[k].2
    have hsx : sepOf (i, j) = U ⟨i, by omega⟩ ⟨j, hjr⟩
        (fun e => by have := congrArg Fin.val e; simp at this; omega) := by
      simp [sepOf, hij, hjr]
    have hpair : (Risch.GC.K.fibrePairs ws.length)[k] = (i, j) := rfl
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


end Witnesses

end Risch.G5.K
