import Risch.GC.K.Ideal
import Risch.GC.K.Sep
import Risch.GC.K.Infinity

/-!
# S8 and S9: complete fibres (ADR 0025, stage G2b)

A passing fibre witness lists every place over `(π)` exactly once:
* each place witness passes `checkPlace`, so S7's construction gives its ideal `Pᵢ` (`placeOf`);
* the separators put `zᵤ` in `Pᵢ` and outside `Pⱼ`, so the `Pᵢ` are distinct;
* `Σᵢ eᵢ fᵢ = n` (the check) and Mathlib's fundamental identity
  `Σ_{Q ∣ (π)} e_Q f_Q = rank_{K[x]} O = n` (`Ideal.sum_ramification_inertia_eq_finrank`), with
  `e_Q, f_Q ≥ 1`, leave no other prime.
S9 is the same for the curve at infinity over `t`, with S5's isomorphism.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [PerfectField K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open CompPoly Polynomial

section PlaceOf

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] {B : OrderBasis K} {π : (Poly K)}

/-- The place ideal of a passing witness (S7's construction, with the expansion of S6). -/
noncomputable def placeOf (w : (PlaceWK K W)) (h : checkPlaceK S C B π w = true) : Ideal (OC C) :=
  haveI : Fact (Irreducible (CPolynomial.toPoly w.μ)) :=
    ⟨S.sound _ _ (placeCheck_of h).μIrr⟩
  placeW (Classical.choose_spec (exists_expansion S C B π w h))

lemma placeOf_spec {mc : MaxCert K} (hmax : BasisFacts C B mc) (w : (PlaceWK K W))
    (h : checkPlaceK S C B π w = true) :
    ∃ ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ)),
      IsExpansion C w (RingEquiv.refl _) ε ∧ IsPlaceValuation C ε (placeOf w h) ∧
      (placeOf w h).IsMaximal ∧ (placeOf w h).LiesOver (Ideal.span {CPolynomial.toPoly π}) ∧
      (placeOf w h).ramificationIdx (Polynomial K) = w.e ∧
      (placeOf w h).inertiaDeg (Polynomial K) = w.μ.natDegree / π.natDegree := by
  have pc := placeCheck_of h
  haveI : Fact (Irreducible (CPolynomial.toPoly w.μ)) := ⟨S.sound _ _ pc.μIrr⟩
  have hε := Classical.choose_spec (exists_expansion S C B π w h)
  haveI := placeW_isMaximal hε pc
  haveI := placeW_liesOver hε pc
  obtain ⟨hu1, hu2⟩ := unif_facts hε hmax pc
  exact ⟨_, hε, isPlaceValuation_of_uniformizer _ _ _ (zOC hmax w.unif) hu1 hu2,
    placeW_isMaximal hε pc, placeW_liesOver hε pc, placeW_ramificationIdx hε hmax pc,
    placeW_inertiaDeg hε hmax pc⟩

lemma placeOf_sep_mem {mc : MaxCert K} (hmax : BasisFacts C B mc) (w : (PlaceWK K W))
    (h : checkPlaceK S C B π w = true) (u : List (Poly K))
    (h1 : sord w.μ (max (w.M + 1) (w.ys.length + 1))
      (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).2 + 1 < w.ys.length)
    (h2 : sord w.μ (max (w.M + 1) (w.ys.length + 1))
      (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).2 <
      sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).1) :
    zOC hmax u ∈ placeOf w h := by
  have pc := placeCheck_of h
  haveI : Fact (Irreducible (CPolynomial.toPoly w.μ)) := ⟨S.sound _ _ pc.μIrr⟩
  exact sep_mem (Classical.choose_spec (exists_expansion S C B π w h)) hmax (monic_of_lc pc.μlc)
    (by omega) u h1 h2

lemma placeOf_sep_not_mem {mc : MaxCert K} (hmax : BasisFacts C B mc) (w : (PlaceWK K W))
    (h : checkPlaceK S C B π w = true) (u : List (Poly K))
    (h1 : sord w.μ (max (w.M + 1) (w.ys.length + 1))
      (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).2 < w.ys.length)
    (h2 : sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).1 =
      sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).2) :
    zOC hmax u ∉ placeOf w h := by
  have pc := placeCheck_of h
  haveI : Fact (Irreducible (CPolynomial.toPoly w.μ)) := ⟨S.sound _ _ pc.μIrr⟩
  exact sep_not_mem (Classical.choose_spec (exists_expansion S C B π w h)) hmax (monic_of_lc pc.μlc)
    (by omega) u h1 h2

end PlaceOf

/-! ## The pairs of the fibre check -/

/-- The pairs `i < j` the fibre check enumerates. -/
def fibrePairs (r : ℕ) : List (ℕ × ℕ) :=
  (List.range r).flatMap fun i => ((List.range r).filter (i < ·)).map fun j => (i, j)

lemma exists_sep {r : ℕ} {sep : List (List (Poly K))} (hlen : (fibrePairs r).length = sep.length)
    {i j : ℕ} (hij : i < j) (hj : j < r) : ∃ u, ((i, j), u) ∈ (fibrePairs r).zip sep := by
  have hmem : (i, j) ∈ fibrePairs r := by
    simp only [fibrePairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
      decide_eq_true_eq, Prod.mk.injEq]
    exact ⟨i, by omega, j, ⟨hj, hij⟩, rfl, rfl⟩
  obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hmem
  refine ⟨sep[k]'(hlen ▸ hk), ?_⟩
  rw [List.mem_iff_getElem]
  refine ⟨k, by simp [List.length_zip, ← hlen, hk], ?_⟩
  simp [List.getElem_zip, hkeq]

/-! ## S8 -/

section Fibre

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]

/-- The fibre check, unpacked. -/
lemma checkFibre_spec {B : OrderBasis K} {fw : (FibreWK K W)} (h : checkFibreK S C B fw = true) :
    (∀ w ∈ fw.places, checkPlaceK S C B fw.π w = true) ∧
    (fw.places.map fun w => w.e * (w.μ.natDegree / fw.π.natDegree)).sum = C.n ∧
    (fibrePairs fw.places.length).length = fw.sep.length ∧
    ∀ x ∈ (fibrePairs fw.places.length).zip fw.sep,
      ((sord (fw.places.getD x.1.1 default).μ
          (max ((fw.places.getD x.1.1 default).M + 1) ((fw.places.getD x.1.1 default).ys.length + 1))
          (PlaceWK.elemSeries C B (fw.places.getD x.1.1 default)
            (max ((fw.places.getD x.1.1 default).M + 1) ((fw.places.getD x.1.1 default).ys.length + 1)) x.2).2 +
          1 < (fw.places.getD x.1.1 default).ys.length ∧
        sord (fw.places.getD x.1.1 default).μ
          (max ((fw.places.getD x.1.1 default).M + 1) ((fw.places.getD x.1.1 default).ys.length + 1))
          (PlaceWK.elemSeries C B (fw.places.getD x.1.1 default)
            (max ((fw.places.getD x.1.1 default).M + 1) ((fw.places.getD x.1.1 default).ys.length + 1)) x.2).2 <
        sord (fw.places.getD x.1.1 default).μ
          (max ((fw.places.getD x.1.1 default).M + 1) ((fw.places.getD x.1.1 default).ys.length + 1))
          (PlaceWK.elemSeries C B (fw.places.getD x.1.1 default)
            (max ((fw.places.getD x.1.1 default).M + 1) ((fw.places.getD x.1.1 default).ys.length + 1)) x.2).1) ∧
        sord (fw.places.getD x.1.2 default).μ
          (max ((fw.places.getD x.1.2 default).M + 1) ((fw.places.getD x.1.2 default).ys.length + 1))
          (PlaceWK.elemSeries C B (fw.places.getD x.1.2 default)
            (max ((fw.places.getD x.1.2 default).M + 1) ((fw.places.getD x.1.2 default).ys.length + 1)) x.2).2 <
        (fw.places.getD x.1.2 default).ys.length) ∧
      sord (fw.places.getD x.1.2 default).μ
          (max ((fw.places.getD x.1.2 default).M + 1) ((fw.places.getD x.1.2 default).ys.length + 1))
          (PlaceWK.elemSeries C B (fw.places.getD x.1.2 default)
            (max ((fw.places.getD x.1.2 default).M + 1) ((fw.places.getD x.1.2 default).ys.length + 1)) x.2).1 =
        sord (fw.places.getD x.1.2 default).μ
          (max ((fw.places.getD x.1.2 default).M + 1) ((fw.places.getD x.1.2 default).ys.length + 1))
          (PlaceWK.elemSeries C B (fw.places.getD x.1.2 default)
            (max ((fw.places.getD x.1.2 default).M + 1) ((fw.places.getD x.1.2 default).ys.length + 1)) x.2).2 := by
  simp only [checkFibreK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq,
    gt_iff_lt] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨fun w hw => (h1 w hw).1, h2, h3, h4⟩

/-- S8's conclusions for a basis with (c0)–(c1)'s facts only (S9 uses it at `t`; ADR 0054 on the
closed-form bases). -/
theorem fibre_complete_of_basis (B : OrderBasis K) (mc : MaxCert K) (hmax : BasisFacts C B mc)
    (fw : (FibreWK K W)) (h : checkFibreK S C B fw = true) :
    ∃ P : Fin fw.places.length → Ideal (OC C),
      Function.Injective P ∧
      (∀ i, ∃ ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly (fw.places.get i).μ)),
        IsExpansion C (fw.places.get i) (RingEquiv.refl _) ε ∧ IsPlaceValuation C ε (P i)) ∧
      (∀ i, (P i).IsMaximal ∧ (P i).LiesOver (Ideal.span {CPolynomial.toPoly fw.π}) ∧
        (P i).ramificationIdx (Polynomial K) = (fw.places.get i).e ∧
        (P i).inertiaDeg (Polynomial K) = (fw.places.get i).μ.natDegree / fw.π.natDegree) ∧
      ∀ Q : Ideal (OC C), Q.IsPrime → Q.LiesOver (Ideal.span {CPolynomial.toPoly fw.π}) →
        ∃ i, Q = P i := by
  obtain ⟨h1, h2, h3, h4⟩ := checkFibre_spec h
  have hpl : ∀ i : Fin fw.places.length, checkPlaceK S C B fw.π (fw.places.get i) = true :=
    fun i => h1 _ (List.get_mem _ _)
  set P : Fin fw.places.length → Ideal (OC C) := fun i => placeOf (fw.places.get i) (hpl i) with hPdef
  have hspec := fun i => placeOf_spec hmax (fw.places.get i) (hpl i)
  have hgetD : ∀ i : Fin fw.places.length, fw.places.getD i default = fw.places.get i := fun i => by
    simp [List.getD_eq_getElem?_getD]
  -- distinct: the separators
  have hsep : ∀ i j : Fin fw.places.length, i.1 < j.1 → P i ≠ P j := by
    intro i j hij hPij
    obtain ⟨u, hu⟩ := exists_sep h3 hij j.2
    have := h4 _ hu
    simp only [hgetD] at this
    obtain ⟨⟨⟨hi1, hi2⟩, hj1⟩, hj2⟩ := this
    have hmem : zOC hmax u ∈ P i := placeOf_sep_mem hmax _ (hpl i) u hi1 hi2
    rw [hPij] at hmem
    exact placeOf_sep_not_mem hmax _ (hpl j) u hj1 hj2 hmem
  have hinj : Function.Injective P := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact hsep i j hlt hij
    · exact hsep j i hlt hij.symm
  refine ⟨P, hinj, fun i => ?_, fun i => ?_, ?_⟩
  · obtain ⟨ε, hε, hv, -⟩ := hspec i; exact ⟨ε, hε, hv⟩
  · obtain ⟨-, -, -, hm, hl, he, hf⟩ := hspec i; exact ⟨hm, hl, he, hf⟩
  · intro Q hQ hQl
    by_contra hnot
    push_neg at hnot
    have hof := hmax.order
    have hn := finrank_FF C hof.valid.1
    have hr : 0 < fw.places.length := by
      rcases Nat.eq_zero_or_pos fw.places.length with h0 | h0
      · rw [List.length_eq_zero_iff.1 h0] at h2; simp at h2; have := hof.valid.2; omega
      · exact h0
    have hπirr := S.sound _ _ (placeCheck_of (hpl ⟨0, hr⟩)).πIrr
    haveI : (Ideal.span {CPolynomial.toPoly fw.π}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hπirr
    haveI := hQ
    set p := Ideal.span {CPolynomial.toPoly fw.π} with hp
    have hsum := Ideal.sum_ramification_inertia_eq_finrank p (OC C)
    rw [finrank_OC, hn] at hsum
    let φ : Fin fw.places.length → p.primesOver (OC C) := fun i =>
      ⟨P i, (hspec i).choose_spec.2.2.1.isPrime, (hspec i).choose_spec.2.2.2.1⟩
    have hφ : Function.Injective φ := fun i j hij => hinj (congrArg Subtype.val hij)
    let q0 : p.primesOver (OC C) := ⟨Q, hQ, hQl⟩
    have hq0 : q0 ∉ Finset.univ.image φ := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro i hi
      exact hnot i (congrArg Subtype.val hi).symm
    set g : p.primesOver (OC C) → ℕ := fun q => q.1.ramificationIdx K[X] * q.1.inertiaDeg K[X]
    have himg : ∑ q ∈ Finset.univ.image φ, g q = C.n := by
      rw [Finset.sum_image (fun i _ j _ hij => hφ hij), ← h2]
      rw [show (∑ i : Fin fw.places.length, g (φ i)) = ∑ i : Fin fw.places.length,
          (fun w : (PlaceWK K W) => w.e * (w.μ.natDegree / fw.π.natDegree)) (fw.places.get i) from
        Finset.sum_congr rfl fun i _ => by
          obtain ⟨-, -, -, -, -, he, hf⟩ := hspec i
          change (placeOf _ (hpl i)).ramificationIdx K[X] * (placeOf _ (hpl i)).inertiaDeg K[X] = _
          rw [he, hf]]
      exact Fin.sum_univ_fun_getElem fw.places (fun w : (PlaceWK K W) => w.e * (w.μ.natDegree / fw.π.natDegree))
    have hpos : 0 < g q0 := Nat.mul_pos (Ideal.ramificationIdx_pos K[X] Q) (Ideal.inertiaDeg_pos Q K[X])
    have hle : ∑ q ∈ insert q0 (Finset.univ.image φ), g q ≤ ∑ q, g q :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_insert hq0, himg, hsum] at hle
    omega

theorem fibre_complete_of_checkMaxAt (B : OrderBasis K) (mc : MaxCert K) (hmax : checkMaxAt C B mc = true)
    (fw : (FibreWK K W)) (h : checkFibreK S C B fw = true) :
    ∃ P : Fin fw.places.length → Ideal (OC C),
      Function.Injective P ∧
      (∀ i, ∃ ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly (fw.places.get i).μ)),
        IsExpansion C (fw.places.get i) (RingEquiv.refl _) ε ∧ IsPlaceValuation C ε (P i)) ∧
      (∀ i, (P i).IsMaximal ∧ (P i).LiesOver (Ideal.span {CPolynomial.toPoly fw.π}) ∧
        (P i).ramificationIdx (Polynomial K) = (fw.places.get i).e ∧
        (P i).inertiaDeg (Polynomial K) = (fw.places.get i).μ.natDegree / fw.π.natDegree) ∧
      ∀ Q : Ideal (OC C), Q.IsPrime → Q.LiesOver (Ideal.span {CPolynomial.toPoly fw.π}) →
        ∃ i, Q = P i :=
  fibre_complete_of_basis B mc (checkMaxAt_basis hmax) fw h

end Fibre

/-! ## S8, S9 -/

section Statements

lemma xSeries_ne_zero {w : (PlaceWK K W)} [Fact (Irreducible (CPolynomial.toPoly w.μ))]
    (he : 1 ≤ w.e) (hc : ev w.μ w.c ≠ 0) : w.xSeries ≠ 0 := by
  rw [xSeries_eq]
  intro h0
  have h1 : xPS w = 0 := HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm)
  have := congrArg (PowerSeries.coeff w.e) h1
  rw [xPS, map_add, PowerSeries.coeff_C, PowerSeries.coeff_C_mul_X_pow, map_zero] at this
  simp only [show w.e ≠ 0 by omega, ite_false, ite_true, zero_add] at this
  exact hc this


variable (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]

variable (S) in
/-- **S8 (G2).** A passing fibre witness lists every place over `(π)` exactly once: the place
ideals (with S7's expansion, valuation, `e` and `f`) are pairwise distinct, and every prime of `O`
over `(π)` is one of them. (Proof: `Ideal.sum_ramification_inertia_eq_finrank` with
`finrank_{K[x]} O = n`, S7, and `Σ eᵢ fᵢ = n`.) -/
theorem fibre_complete (B : OrderBasis K) (mc : MaxCert K) (hB : checkMax C B mc = true)
    (fw : (FibreWK K W)) (h : checkFibreK S C B fw = true) :
    ∃ P : Fin fw.places.length → Ideal (OC C),
      Function.Injective P ∧
      (∀ i, ∃ ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly (fw.places.get i).μ)),
        IsExpansion C (fw.places.get i) (RingEquiv.refl _) ε ∧ IsPlaceValuation C ε (P i)) ∧
      (∀ i, (P i).IsMaximal ∧ (P i).LiesOver (Ideal.span {CPolynomial.toPoly fw.π}) ∧
        (P i).ramificationIdx (Polynomial K) = (fw.places.get i).e ∧
        (P i).inertiaDeg (Polynomial K) = (fw.places.get i).μ.natDegree / fw.π.natDegree) ∧
      ∀ Q : Ideal (OC C), Q.IsPrime → Q.LiesOver (Ideal.span {CPolynomial.toPoly fw.π}) →
        ∃ i, Q = P i := by
  exact fibre_complete_of_basis B mc (checkMaxAt_basis (checkMaxAt_of_checkMax hB)) fw h

variable (S) in
/-- **S9 (G2).** Places at infinity: a fibre witness over `t` for the curve at infinity, with a
basis maximal at `t`, lists every place of `C.atInf` over `t = 0` exactly once, with S8's
expansions, valuations, `e` and `f`. The link to `FF C` is the isomorphism `φ` (S5) in the same
statement: `ε ∘ φ` is the expansion of `FF C` at the place. The conjunct `ε(φ x) · (α + c tᵉ) = 1`
records `x ↦ 1/t` and follows from `IsExpansion` and `φ x = t⁻¹` (sign-off review N-5). (v2, review
M-4: the same conjuncts as S8.) (v3, lead 2026-11-14: the unused hypothesis `hp : mc.p = pXK`
dropped, a strengthening.) Over `K`, `φ` is `K`-linear (ADR 0057 amendment C, kept here per the
amendments review L-1): without it `φ` is not unique, and `ε ∘ φ` need not be the expansion at the
place. -/
theorem fibre_complete_atInf_sep [Fact (Irreducible C.atInf.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF (C.atInf))] (B : OrderBasis K) (mc : MaxCert K)
    (hB : checkMaxAt C.atInf B mc = true) (fw : (FibreWK K W)) (hπ : fw.π = pXK)
    (h : checkFibreK S C.atInf B fw = true) :
    ∃ (φ : FF C ≃+* FF C.atInf) (P : Fin fw.places.length → Ideal (OC C.atInf)),
      φ (xF C) = (xF C.atInf)⁻¹ ∧ φ (yF C) = yF C.atInf * ((xF C.atInf) ^ C.infExp)⁻¹ ∧
      (∀ a : K, φ (algebraMap K (FF C) a) = algebraMap K (FF C.atInf) a) ∧
      Function.Injective P ∧
      (∀ i, ∃ ε : FF C.atInf →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly (fw.places.get i).μ)),
        IsExpansion C.atInf (fw.places.get i) (RingEquiv.refl _) ε ∧ IsPlaceValuation C.atInf ε (P i) ∧
        ε (φ (xF C)) * (fw.places.get i).xSeries = 1) ∧
      (∀ i, (P i).IsMaximal ∧ (P i).LiesOver (Ideal.span {(Polynomial.X : Polynomial K)}) ∧
        (P i).ramificationIdx (Polynomial K) = (fw.places.get i).e ∧
        (P i).inertiaDeg (Polynomial K) = (fw.places.get i).μ.natDegree) ∧
      ∀ Q : Ideal (OC C.atInf), Q.IsPrime → Q.LiesOver (Ideal.span {(Polynomial.X : Polynomial K)}) →
        ∃ i, Q = P i := by
  obtain ⟨φ, hφx, hφy, hφK⟩ := atInf_equiv_any C
  obtain ⟨P, hinj, hexp, hfacts, hcomp⟩ := fibre_complete_of_basis B mc (checkMaxAt_basis hB) fw h
  have hX : CPolynomial.toPoly fw.π = Polynomial.X := by rw [hπ, pXK, CPolynomial.X_toPoly]
  have hdeg : fw.π.natDegree = 1 := by
    rw [CPolynomial.natDegree_toPoly, hX, Polynomial.natDegree_X]
  refine ⟨φ, P, hφx, hφy, hφK, hinj, fun i => ?_, fun i => ?_, fun Q hQ hQl => hcomp Q hQ (hX ▸ hQl)⟩
  · obtain ⟨ε, hε, hv⟩ := hexp i
    refine ⟨ε, hε, hv, ?_⟩
    have pc := placeCheck_of ((checkFibre_spec h).1 (fw.places.get i) (List.get_mem fw.places i))
    haveI : Fact (Irreducible (CPolynomial.toPoly (fw.places.get i).μ)) :=
      ⟨S.sound _ _ pc.μIrr⟩
    have hxs : ε (xF C.atInf) = (fw.places.get i).xSeries := by
      rw [hε.1]; ext g; rw [HahnSeries.map_coeff]; rfl
    rw [hφx, map_inv₀, hxs]
    exact inv_mul_cancel₀ (xSeries_ne_zero pc.e_pos (ev_c_ne (monic_of_lc pc.μlc) pc.c_unit))
  · obtain ⟨hm, hl, he, hf⟩ := hfacts i
    rw [hdeg, Nat.div_one] at hf
    exact ⟨hm, hX ▸ hl, he, hf⟩

end Statements

/-- The signed-off text (ADR 0057 amendment C; pinned by `Test/Adr57Statements.lean`), over a field of characteristic 0: ADR 0065 C5c-1 (D-C5c-1) generalized the proof to `fibre_complete_atInf_sep`. -/
theorem fibre_complete_atInf {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type}
    [Inhabited W] (S : IrrCertSystem K W) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    [Fact (Irreducible C.atInf.toPolyK)] (B : OrderBasis K) (mc : MaxCert K)
    (hB : checkMaxAt C.atInf B mc = true) (fw : FibreWK K W) (hπ : fw.π = pXK)
    (h : checkFibreK S C.atInf B fw = true) :
    ∃ (φ : FF C ≃+* FF C.atInf) (P : Fin fw.places.length → Ideal (Risch.GC.K.OC C.atInf)),
      φ (xF C) = (xF C.atInf)⁻¹ ∧ φ (yF C) = yF C.atInf * ((xF C.atInf) ^ C.infExp)⁻¹ ∧
      (∀ a : K, φ (algebraMap K (FF C) a) = algebraMap K (FF C.atInf) a) ∧
      Function.Injective P ∧
      (∀ i, ∃ ε : FF C.atInf →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly (fw.places.get i).μ)),
        Risch.GC.K.IsExpansion C.atInf (fw.places.get i) (RingEquiv.refl _) ε ∧
          Risch.GC.K.IsPlaceValuation C.atInf ε (P i) ∧
        ε (φ (xF C)) * (fw.places.get i).xSeries = 1) ∧
      (∀ i, (P i).IsMaximal ∧ (P i).LiesOver (Ideal.span {(Polynomial.X : Polynomial K)}) ∧
        (P i).ramificationIdx (Polynomial K) = (fw.places.get i).e ∧
        (P i).inertiaDeg (Polynomial K) = (fw.places.get i).μ.natDegree) ∧
      ∀ Q : Ideal (Risch.GC.K.OC C.atInf), Q.IsPrime →
        Q.LiesOver (Ideal.span {(Polynomial.X : Polynomial K)}) → ∃ i, Q = P i :=
  fibre_complete_atInf_sep S C B mc hB fw hπ h

end Risch.GC.K
