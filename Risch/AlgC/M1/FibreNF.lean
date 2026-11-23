import Risch.AlgC.M1.AlphaIn

/-!
# ADR 0054 stage M1c: the unramified fibre over a place of degree `≥ 2` (`fibreNF`)

`π` monic irreducible of degree `d ≥ 2`, `π ∤ T`: the places are the monic irreducible factors `g`
of `Yⁿ − T(α)` over `ℚ(α) = NF P` (any `FactorDeliverable`; squarefree, so each once). A linear
`g` keeps `μ = π` with `y(0) = −g₀`; any other `g` has `μ = Norm(g(z − sα))` (F2's shift `s`, so `μ`
is squarefree and irreducible), `x(0) = A(θ)` (`alphaIn_spec`) and `y(0) = θ − sA(θ)`. The
separators are the factors' coordinates (`checkFibre_fibreNF`).
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.NumField Risch.AlgC Risch.AlgC.F2 Risch.G5 Polynomial

local notation "tp" => CPolynomial.toPoly

variable {P : CompPoly.Extension.ExtensionParams ℚ}

/-! ## Generic facts -/

/-- At a root of an irreducible `p ∈ ℚ[X]` in a field, `p′` does not vanish. -/
lemma aeval_derivative_ne_zero {K : Type*} [Field K] [Algebra ℚ K] {p : ℚ[X]} (hp : Irreducible p) {a : K}
    (ha : Polynomial.aeval a p = 0) : Polynomial.aeval a (Polynomial.derivative p) ≠ 0 := by
  obtain ⟨u, v, huv⟩ := hp.separable
  intro h0
  have := congrArg (Polynomial.aeval a) huv
  rw [map_add, map_mul, map_mul, ha, h0, mul_zero, mul_zero, add_zero, map_one] at this
  exact zero_ne_one this

/-- `nfLift` pushed along a `ℚ`-ring hom. -/
lemma comp_nfLift {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (τ : R →+* S) {a : R}
    (ha : Polynomial.aeval a P.poly = 0) (hτa : Polynomial.aeval (τ a) P.poly = 0) :
    τ.comp (nfLift a ha) = nfLift (τ a) hτa := by
  have hτ : τ.comp (algebraMap ℚ R) = algebraMap ℚ S := Subsingleton.elim _ _
  ext x
  rw [RingHom.comp_apply, nfLift_apply, nfLift_apply, Polynomial.aeval_def, Polynomial.hom_eval₂, hτ,
    ← Polynomial.aeval_def]

lemma aeval_map_ringHom {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (τ : R →+* S)
    (a : R) (p : ℚ[X]) : Polynomial.aeval (τ a) p = τ (Polynomial.aeval a p) := by
  have hτ : τ.comp (algebraMap ℚ R) = algebraMap ℚ S := Subsingleton.elim _ _
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, hτ]

/-- `ℚ(θ) = NF Pμ → Kμ μ`, `θ ↦ ev μ pX`, agrees with `ev μ ∘ toCPoly`. -/
lemma ev_toCPoly {μ : PQ} {Pμ : CompPoly.Extension.ExtensionParams ℚ} (hPμ : Pμ.poly = tp μ)
    (h : Polynomial.aeval (ev μ pX) Pμ.poly = 0) (x : NF Pμ) : ev μ x.toCPoly = nfLift (ev μ pX) h x := by
  rw [nfLift_apply, aeval_ev_pX]

lemma aeval_ev_pX_poly {μ : PQ} {Pμ : CompPoly.Extension.ExtensionParams ℚ} (hPμ : Pμ.poly = tp μ) :
    Polynomial.aeval (ev μ pX) Pμ.poly = 0 := by
  rw [hPμ, aeval_ev_pX, ev_self]

lemma toPoly_kummerNF [Fact (Irreducible P.poly)] (n : ℕ) (T : PQ) :
    tp (kummerNF (P := P) n T) = X ^ n - Polynomial.C (NF.ofCPoly T) := by
  rw [kummerNF, CPolynomial.toPoly_sub, CPolynomial.toPoly_pow, CPolynomial.X_toPoly, CPolynomial.C_toPoly]

/-- **A root of a factor of `Yⁿ − T(α)`** (at `α ↦ a`) is an `n`-th root of `T(a) ≠ 0`. -/
lemma kummer_root [Fact (Irreducible P.poly)] {K : Type*} [Field K] [Algebra ℚ K] {a : K}
    (ha : Polynomial.aeval a P.poly = 0) {b : K} {g : Poly (NF P)} {n : ℕ} {T : PQ} (hn : n ≠ 0)
    (hgb : (tp g).eval₂ (nfLift a ha) b = 0) (hgK : tp g ∣ X ^ n - Polynomial.C (NF.ofCPoly T))
    (hc : (NF.ofCPoly T : NF P) ≠ 0) : b ^ n = Polynomial.aeval a (tp T) ∧ b ≠ 0 := by
  obtain ⟨q, hq⟩ := hgK
  have h := congrArg (Polynomial.eval₂ (nfLift a ha) b) hq
  rw [Polynomial.eval₂_mul, hgb, zero_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
    nfLift_ofCPoly, sub_eq_zero] at h
  refine ⟨h, fun hb0 => hc ?_⟩
  rw [hb0, zero_pow hn, eq_comm, ← nfLift_ofCPoly ha] at h
  exact (nfLift a ha).injective (h.trans (map_zero _).symm)

lemma ofCPoly_ne_zero [Fact (Irreducible P.poly)] {π T : PQ} (hP : P.poly = tp π) (hπ : (tp π).Monic)
    (hT : ¬ T % π = 0) : (NF.ofCPoly T : NF P) ≠ 0 := by
  intro h0
  have h := congrArg (NF.equivAdjoinRoot P) h0
  rw [equivAdjoinRoot_ofCPoly, map_zero, AdjoinRoot.mk_eq_zero, hP] at h
  apply hT
  rw [← CPolynomial.toPoly_injective.eq_iff, CPolynomial.toPoly_zero, toPoly_mod_monic hπ]
  exact EuclideanDomain.mod_eq_zero.2 h

/-- The degree of the norm: `deg Norm(b) = d·deg b` for monic `b`. -/
lemma natDegree_normQ [Fact (Irreducible P.poly)] (b : Poly (NF P)) (hb : (tp b).Monic) :
    (tp (normQ b)).natDegree = P.d * b.natDegree := by
  have h := congrArg Polynomial.natDegree (normQ_map_eq_prod b)
  rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ (LF P)).injective,
    Polynomial.natDegree_multiset_prod_of_monic _ (fun f hf => by
      obtain ⟨θ, -, rfl⟩ := Multiset.mem_map.1 hf; exact hb.map _), Multiset.map_map] at h
  rw [h]
  have : ∀ θ ∈ (rts P).attach, (Polynomial.natDegree ∘ fun θ : {x // x ∈ rts P} => (tp b).map (φ θ.2)) θ =
      b.natDegree := fun θ _ => by
    simp only [Function.comp_apply, Polynomial.natDegree_map, CPolynomial.natDegree_toPoly]
  rw [Multiset.map_congr rfl this, Multiset.map_const', Multiset.sum_replicate, Multiset.card_attach, card_rts,
    smul_eq_mul]

lemma nfLift_congr {R : Type*} [CommRing R] [Algebra ℚ R] {a a' : R} (h : a = a')
    (ha : Polynomial.aeval a P.poly = 0) (ha' : Polynomial.aeval a' P.poly = 0) : nfLift a ha = nfLift a' ha' := by
  subst h; rfl

lemma aeval_pC_mul_pX {K : Type*} [CommRing K] [Algebra ℚ K] (q : ℚ) (x : K) :
    Polynomial.aeval x (tp (pC q * pX)) = algebraMap ℚ K q * x := by
  rw [CPolynomial.toPoly_mul, Risch.NumField.toPoly_pC, show tp pX = X from CPolynomial.X_toPoly, map_mul,
    Polynomial.aeval_C, Polynomial.aeval_X]

/-! ## The place of one factor -/

/-- **The place of a factor `g` over `NF P` passes**, with `deg μ = deg π · deg g`, and its residue
data is a root of `g` (at `α ↦ x(0)`). -/
theorem placeNF_spec {C : Curve} {T : PQ} (hT : superF C = some T) (π : PQ) (hπ : π.leadingCoeff = 1)
    (hπirr : Irreducible (tp π)) [Fact (Irreducible P.poly)] (hP : P.poly = tp π) (hd : P.d = π.natDegree)
    (hTπ : ¬ T % π = 0) (g : Poly (NF P)) (hg : g.leadingCoeff = 1) (hgirr : Irreducible (tp g))
    (hgK : tp g ∣ X ^ C.n - Polynomial.C (NF.ofCPoly T)) :
    ∃ μ A B : PQ, ∃ rg : List PQ, resNF C.n π g = (μ, A, B, rg) ∧
      checkPlace C (powB C.n) π (unramW C T π μ A B rg) = true ∧ μ.natDegree = π.natDegree * g.natDegree ∧
      (tp μ).Monic ∧ Irreducible (tp μ) ∧
      ∃ hA : Polynomial.aeval (ev μ A) P.poly = 0, (tp g).eval₂ (nfLift _ hA) (ev μ B) = 0 := by
  classical
  have hn2 : 2 ≤ C.n := by
    obtain ⟨hV, -, -⟩ := superF_valid hT
    simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hV; exact hV.1
  have hc := ofCPoly_ne_zero hP (monic_of_lc hπ) hTπ
  have hgm : (tp g).Monic := by rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly]; exact hg
  by_cases hg1 : g.natDegree ≤ 1
  · -- linear: `μ = π`, `x(0) = α`, `y(0) = −g₀`
    have hdg : g.natDegree = 1 := by
      have := hgirr.natDegree_pos; rw [CPolynomial.natDegree_toPoly] at hg1; rw [CPolynomial.natDegree_toPoly]; omega
    have : Fact (Irreducible (tp π)) := ⟨hπirr⟩
    have hAπ : Polynomial.aeval (ev π pX) (tp π) = 0 := (aeval_ev_pX π).trans (ev_self π)
    have hA : Polynomial.aeval (ev π pX) P.poly = 0 := by rw [hP]; exact hAπ
    set σ := nfLift (ev π pX) hA with hσ
    have hBev : ev π (-(g.coeff 0)).toCPoly = σ (-(g.coeff 0)) := by rw [hσ, nfLift_apply]; erw [aeval_ev_pX]
    have hroot : (tp g).eval₂ σ (σ (-(g.coeff 0))) = 0 := by
      rw [hgm.eq_X_add_C (by rw [← CPolynomial.natDegree_toPoly]; exact hdg), Polynomial.eval₂_add,
        Polynomial.eval₂_X, Polynomial.eval₂_C, ← CPolynomial.coeff_toPoly, map_neg, neg_add_cancel]
    obtain ⟨hBn, hB0⟩ := kummer_root hA (by omega) hroot hgK hc
    refine ⟨π, pX, (-(g.coeff 0)).toCPoly, (List.range C.n).map fun i => if i = 0 then pX else 0,
      by rw [resNF, if_pos hg1], ?_, by rw [hdg, mul_one], monic_of_lc hπ, hπirr, hA, by rw [hBev]; exact hroot⟩
    refine checkPlace_unramW hT π π pX _ _ hπ hπirr hπ hπirr hAπ (aeval_derivative_ne_zero hπirr hAπ)
      (by rw [hBev]; exact hBn) (by rw [hBev]; exact hB0) ?_
    rw [Finset.sum_eq_single 0]
    · rw [lget_map_range _ (by omega), if_pos rfl, pow_zero, mul_one]
      erw [aeval_ev_pX (μ := π) pX]
    · intro k hk hk0
      rw [lget_map_range _ (Finset.mem_range.1 hk), if_neg hk0, CPolynomial.toPoly_zero, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · -- `μ = Norm(g(z − sα))`, `x(0) = A(θ)`, `y(0) = θ − sA(θ)`
    set s := findShift g (shiftBound g) with hs
    have hsq : Squarefree (tp (normQ (shiftNF (s : ℚ) g))) :=
      (sqfreeQ_iff _).1 (findShift_spec g hg hgirr.squarefree)
    have hshift : tp (shiftNF (s : ℚ) g) = shiftEquiv (NF.ofRat (-(s : ℚ)) * NF.gen) (tp g) := by
      rw [← toPoly_shiftNF_neg, neg_neg]
    have hgsm : (tp (shiftNF (s : ℚ) g)).Monic := by rw [hshift, shiftEquiv_apply]; exact hgm.comp_X_add_C _
    have hgsirr : Irreducible (tp (shiftNF (s : ℚ) g)) := by
      rw [hshift]; exact (MulEquiv.irreducible_iff _).2 hgirr
    set μ := normQ (shiftNF (s : ℚ) g) with hμ
    have hμirr : Irreducible (tp μ) := irreducible_normQ _ hgsm hgsirr hsq
    have hμm : (tp μ).Monic := monic_normQ _ hgsm
    have hμlc : μ.leadingCoeff = 1 := by rw [CPolynomial.leadingCoeff_toPoly]; exact hμm.leadingCoeff
    have hμdeg : μ.natDegree = π.natDegree * g.natDegree := by
      rw [CPolynomial.natDegree_toPoly, natDegree_normQ _ hgsm, hd, CPolynomial.natDegree_toPoly (shiftNF _ g),
        hshift, shiftEquiv_apply, Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one,
        CPolynomial.natDegree_toPoly, ← CPolynomial.natDegree_toPoly g]
    have h2 : 2 ≤ μ.natDegree := by
      rw [hμdeg]
      have := hπirr.natDegree_pos; rw [← CPolynomial.natDegree_toPoly] at this
      nlinarith
    have hchk : checkIrrZ μ (zcertOf μ) = true := zcertOf_complete μ hμlc hμirr
    haveI hPμI : Fact (Irreducible (nfParams μ h2).poly) := fact_irreducible_of_checkIrrZ μ h2 (zcertOf μ) hchk
    have hPμ : (nfParams μ h2).poly = tp μ := nfParams_poly μ h2 hμlc
    obtain ⟨hA, hgA⟩ := alphaIn_spec π hP g s hsq hPμ
    set A := alphaIn (nfParams μ h2) π s (csOf g) with hAdef
    set τ := nfLift (ev μ pX) (aeval_ev_pX_poly hPμ) with hτ
    have hsR : (NF.ofRat (s : ℚ) : NF (nfParams μ h2)) = (s : NF (nfParams μ h2)) := by
      rw [ofRat_eq_algebraMap, map_natCast]
    have hAev : ev μ A.toCPoly = τ A := ev_toCPoly hPμ _ A
    have hBev : ev μ ((NF.gen : NF (nfParams μ h2)) - NF.ofRat (s : ℚ) * A).toCPoly = ev μ pX - (s : Kμ μ) * τ A := by
      rw [ev_toCPoly hPμ (aeval_ev_pX_poly hPμ), map_sub, map_mul, nfLift_gen, hsR, map_natCast]
    have hA' : Polynomial.aeval (τ A) P.poly = 0 := by rw [aeval_map_ringHom, hA, map_zero]
    have hroot : (tp g).eval₂ (nfLift (τ A) hA') (τ (NF.gen - (s : NF (nfParams μ h2)) * A)) = 0 := by
      rw [← comp_nfLift τ hA hA', ← Polynomial.hom_eval₂, hgA, map_zero]
    have hτB : τ (NF.gen - (s : NF (nfParams μ h2)) * A) = ev μ pX - (s : Kμ μ) * τ A := by
      rw [map_sub, map_mul, nfLift_gen, map_natCast]
    rw [hτB] at hroot
    obtain ⟨hBn, hB0⟩ : (ev μ pX - (s : Kμ μ) * τ A) ^ C.n = Polynomial.aeval (τ A) (tp T) ∧
        ev μ pX - (s : Kμ μ) * τ A ≠ 0 := by
      haveI : Fact (Irreducible (tp μ)) := ⟨hμirr⟩
      exact kummer_root hA' (by omega) hroot hgK hc
    have hAπ : Polynomial.aeval (τ A) (tp π) = 0 := by rw [← hP]; exact hA'
    refine ⟨μ, A.toCPoly, ((NF.gen : NF (nfParams μ h2)) - NF.ofRat (s : ℚ) * A).toCPoly,
      (List.range C.n).map fun i => if i = 0 then pC (s : ℚ) * pX else if i = 1 then 1 else 0,
      ?_, ?_, hμdeg, hμm, hμirr, by rw [hAev]; exact hA', ?_⟩
    · rw [resNF, if_neg hg1]
      simp only []
      rw [dif_pos ⟨h2, hchk⟩]
      rfl
    · refine checkPlace_unramW hT π μ _ _ _ hπ hπirr hμlc hμirr (by rw [hAev]; exact hAπ)
        (by rw [hAev]; haveI : Fact (Irreducible (tp μ)) := ⟨hμirr⟩; exact aeval_derivative_ne_zero hπirr hAπ) (by rw [hAev, hBev]; exact hBn)
        (by rw [hBev]; exact hB0) ?_
      rw [← Finset.sum_subset (s₁ := {0, 1}) (fun k hk => by
          rw [Finset.mem_insert, Finset.mem_singleton] at hk; rw [Finset.mem_range]; omega) (fun k hk hk01 => by
          rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk01
          rw [lget_map_range _ (Finset.mem_range.1 hk), if_neg hk01.1, if_neg hk01.2, CPolynomial.toPoly_zero,
            map_zero, zero_mul]),
        Finset.sum_pair (by norm_num), lget_map_range _ (by omega), lget_map_range _ (by omega), if_pos rfl,
        if_neg (by norm_num), if_pos rfl, aeval_pC_mul_pX, CPolynomial.toPoly_one, map_one, pow_zero, mul_one,
        pow_one, one_mul, hAev, hBev, map_natCast]
      ring
    · rw [nfLift_congr hAev _ hA', hBev]; exact hroot

end Risch.AlgC.M1
