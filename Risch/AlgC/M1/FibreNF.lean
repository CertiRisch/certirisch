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
    (hgK : tp g ∣ X ^ C.n - Polynomial.C (NF.ofCPoly T)) (N : ℕ) (hN : 2 ≤ N) :
    ∃ μ A B : PQ, ∃ rg : List PQ, resNF C.n π g = (μ, A, B, rg) ∧
      checkPlace C (powB C.n) π (unramW C T π μ A B rg N) = true ∧ μ.natDegree = π.natDegree * g.natDegree ∧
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
    refine checkPlace_unramWN hT π π pX _ _ N hN hπ hπirr hπ hπirr hAπ (aeval_derivative_ne_zero hπirr hAπ)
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
    · refine checkPlace_unramWN hT π μ _ _ _ N hN hπ hπirr hμlc hμirr (by rw [hAev]; exact hAπ)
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

/-! ## The fibre -/

/-- The place of a factor `g` (as `fibreNF` builds it). -/
abbrev wNF [Fact (Irreducible P.poly)] (C : Curve) (T π : PQ) (N : ℕ) (g : Poly (NF P)) : PlaceW :=
  unramW C T π (resNF C.n π g).1 (resNF C.n π g).2.1 (resNF C.n π g).2.2.1 (resNF C.n π g).2.2.2 N

lemma fibreNF_eq (F : FactorDeliverable) (C : Curve) (T π : PQ) (N : ℕ)
    (h : 2 ≤ π.natDegree ∧ checkIrrZ π (zcertOf π) = true) :
    fibreNF F C T π N =
      haveI := fact_irreducible_of_checkIrrZ π h.1 (zcertOf π) h.2
      ⟨π, (((F (nfParams π h.1)).factor (kummerNF C.n T)).map (·.1)).map (wNF C T π N),
        sepsOf ((((F (nfParams π h.1)).factor (kummerNF C.n T)).map (·.1)).map (coordsNF C.n))⟩ := by
  rw [fibreNF, dif_pos h]

lemma toPoly_list_prod_NF [Fact (Irreducible P.poly)] (l : List (Poly (NF P))) :
    tp l.prod = (l.map CPolynomial.toPoly).prod :=
  map_list_prod (CPolynomial.ringEquiv (R := NF P)) l

lemma unramVal_coordsNF [Fact (Irreducible P.poly)] {μ : PQ} (n : ℕ) {a : Kμ μ} (ha : Polynomial.aeval a P.poly = 0)
    (b : Kμ μ) (g : Poly (NF P)) (hg : g.natDegree < n) :
    unramVal n a b (coordsNF n g) = (tp g).eval₂ (nfLift a ha) b := by
  rw [unramVal, Polynomial.eval₂_eq_sum_range' _ (n := n) (by rw [← CPolynomial.natDegree_toPoly]; exact hg)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [coordsNF, lget_map_range _ (Finset.mem_range.1 hk), nfLift_apply, CPolynomial.coeff_toPoly]

/-- **M1c, `deg π ≥ 2`: the fibre from any factorization system passes `checkFibre`.** -/
theorem checkFibre_NF_core [Fact (Irreducible P.poly)] (F : FactorSystem (NF P)) {C : Curve} {T : PQ}
    (hT : superF C = some T) (π : PQ) (hπ : π.leadingCoeff = 1) (hπirr : Irreducible (tp π))
    (hP : P.poly = tp π) (hd : P.d = π.natDegree) (hTπ : ¬ T % π = 0) (N : ℕ) (hN : 2 ≤ N) :
    checkFibre C (powB C.n) ⟨π, ((F.factor (kummerNF C.n T)).map (·.1)).map (wNF C T π N),
      sepsOf (((F.factor (kummerNF C.n T)).map (·.1)).map (coordsNF C.n))⟩ = true := by
  classical
  have hn2 : 2 ≤ C.n := by
    obtain ⟨hV, -, -⟩ := superF_valid hT
    simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hV; exact hV.1
  have hπpos : 0 < π.natDegree := by rw [CPolynomial.natDegree_toPoly]; exact hπirr.natDegree_pos
  have hc := ofCPoly_ne_zero hP (monic_of_lc hπ) hTπ
  set c : NF P := NF.ofCPoly T with hcdef
  have hKt := toPoly_kummerNF (P := P) C.n T
  set K := kummerNF (P := P) C.n T with hK
  have hKm : (tp K).Monic := by rw [hKt]; exact Polynomial.monic_X_pow_sub_C c (by omega)
  have hK0 : K ≠ 0 := fun h => by
    rw [h, CPolynomial.toPoly_zero] at hKm; exact hKm.ne_zero rfl
  obtain ⟨hexp, hnd, hmem⟩ := F.spec K hK0
  rw [CPolynomial.leadingCoeff_toPoly, hKm.leadingCoeff] at hexp
  set L := F.factor K with hL
  have hprod : tp K = (L.map fun qe => tp qe.1 ^ qe.2).prod := by
    conv_lhs => rw [← hexp]
    rw [CPolynomial.toPoly_mul, CPolynomial.C_toPoly, Polynomial.C_1, one_mul, toPoly_list_prod_NF, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun qe _ => CPolynomial.toPoly_pow _ _)
  have hsq : Squarefree (tp K) := by
    rw [hKt]; exact (Polynomial.separable_X_pow_sub_C c (by norm_cast; omega) hc).squarefree
  have hdvdK : ∀ qe ∈ L, tp qe.1 ^ qe.2 ∣ tp K := fun qe hqe => by
    rw [hprod]; exact List.dvd_prod (List.mem_map_of_mem hqe)
  have he1 : ∀ qe ∈ L, qe.2 = 1 := by
    intro qe hqe
    obtain ⟨-, hirr, he⟩ := hmem qe hqe
    by_contra hne
    have h2 : tp qe.1 * tp qe.1 ∣ tp K :=
      (by rw [← sq]; exact pow_dvd_pow _ (by omega) : tp qe.1 * tp qe.1 ∣ tp qe.1 ^ qe.2).trans (hdvdK qe hqe)
    exact hirr.not_isUnit (hsq _ h2)
  have hmonic : ∀ qe ∈ L, (tp qe.1).Monic := fun qe hqe => by
    rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly]; exact (hmem qe hqe).1
  have hgK : ∀ qe ∈ L, tp qe.1 ∣ X ^ C.n - Polynomial.C c := fun qe hqe => by
    rw [← hKt]; exact (dvd_pow_self _ (by have := (hmem qe hqe).2.2; omega)).trans (hdvdK qe hqe)
  have hdeg : (L.map fun qe => qe.1.natDegree).sum = C.n := by
    have h := congrArg Polynomial.natDegree hprod
    rw [hKt, Polynomial.natDegree_X_pow_sub_C, ← Multiset.prod_coe,
      Polynomial.natDegree_multiset_prod_of_monic _ (fun f hf => ?_), Multiset.map_coe, Multiset.sum_coe, List.map_map] at h
    · rw [h]
      exact congrArg List.sum (List.map_congr_left fun qe hqe => by
        simp only [Function.comp, (hmonic qe hqe).natDegree_pow, he1 qe hqe, one_mul,
          CPolynomial.natDegree_toPoly])
    · obtain ⟨qe, hqe, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hf)
      exact (hmonic qe hqe).pow _
  set gs := L.map (·.1) with hgs
  have hgs_mem : ∀ g ∈ gs, g.leadingCoeff = 1 ∧ Irreducible (tp g) ∧ tp g ∣ X ^ C.n - Polynomial.C c := by
    intro g hg
    obtain ⟨qe, hqe, rfl⟩ := List.mem_map.1 hg
    exact ⟨(hmem qe hqe).1, (hmem qe hqe).2.1, hgK qe hqe⟩
  have hspec : ∀ g ∈ gs, ∃ μ A B : PQ, ∃ rg : List PQ, resNF C.n π g = (μ, A, B, rg) ∧
      checkPlace C (powB C.n) π (unramW C T π μ A B rg N) = true ∧ μ.natDegree = π.natDegree * g.natDegree ∧
      (tp μ).Monic ∧ Irreducible (tp μ) ∧
      ∃ hA : Polynomial.aeval (ev μ A) P.poly = 0, (tp g).eval₂ (nfLift _ hA) (ev μ B) = 0 := fun g hg =>
    placeNF_spec hT π hπ hπirr hP hd hTπ g (hgs_mem g hg).1 (hgs_mem g hg).2.1 (hgs_mem g hg).2.2 N hN
  have hw : ∀ g ∈ gs, ∀ μ A B rg, resNF C.n π g = (μ, A, B, rg) → wNF C T π N g = unramW C T π μ A B rg N := by
    intro g _ μ A B rg h; simp only [wNF, h]
  refine checkFibre_of_parts C (powB C.n) π (gs.map (wNF C T π N)) (gs.map (coordsNF C.n)) (by simp) ?_ ?_ ?_
  · intro w hw'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hw'
    obtain ⟨μ, A, B, rg, hres, hchk, hμd, -⟩ := hspec g hg
    rw [hw g hg μ A B rg hres, hμd, Nat.mul_mod_right]; exact ⟨hchk, rfl⟩
  · rw [List.map_map, ← hdeg, hgs, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun qe hqe => by
      obtain ⟨μ, A, B, rg, hres, -, hμd, -⟩ := hspec qe.1 (List.mem_map_of_mem hqe)
      simp only [Function.comp, hres, hμd,
        Nat.mul_div_cancel_left _ hπpos, one_mul])
  · intro i j hij hj
    simp only [List.length_map] at hj
    have hi : i < gs.length := by omega
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hj),
      List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map (wNF C T π N), List.getElem_map (wNF C T π N),
      List.getElem_map (coordsNF C.n)]
    obtain ⟨hgi1, hgii, hgiK⟩ := hgs_mem _ (List.getElem_mem hi)
    obtain ⟨hgj1, hgji, hgjK⟩ := hgs_mem _ (List.getElem_mem hj)
    obtain ⟨μi, Ai, Bi, rgi, hresi, -, -, hμim, hμii, hAi, hBi⟩ := hspec _ (List.getElem_mem hi)
    obtain ⟨μj, Aj, Bj, rgj, hresj, -, -, hμjm, hμji, hAj, hBj⟩ := hspec _ (List.getElem_mem hj)
    have hmi : (tp gs[i]).Monic := by rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly]; exact hgi1
    have hmj : (tp gs[j]).Monic := by rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly]; exact hgj1
    have hcop : IsCoprime (tp gs[i]) (tp gs[j]) := by
      refine (hgii.coprime_iff_not_dvd).2 fun hd' => ?_
      have := Polynomial.eq_of_monic_of_associated hmi hmj (hgii.associated_of_dvd hgji hd')
      have := (hnd.getElem_inj_iff).1 (CPolynomial.toPoly_injective this)
      omega
    have hdi : gs[i].natDegree < C.n := by
      have hle := Polynomial.natDegree_le_of_dvd (hcop.mul_dvd hgiK hgjK) (Polynomial.X_pow_sub_C_ne_zero (by omega) c)
      rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_mul hmi.ne_zero hmj.ne_zero,
        ← CPolynomial.natDegree_toPoly] at hle
      have := hgji.natDegree_pos
      omega
    rw [hw _ (List.getElem_mem hi) _ _ _ _ hresi, hw _ (List.getElem_mem hj) _ _ _ _ hresj]
    refine sepOK_unramN T π rgi rgj N hN hμim hμii hμjm hμji _ ?_ ?_
    · rw [unramVal_coordsNF _ hAi _ _ hdi]; exact hBi
    · rw [unramVal_coordsNF _ hAj _ _ hdi]
      have : Fact (Irreducible (tp μj)) := ⟨hμji⟩
      obtain ⟨u, v, huv⟩ := hcop
      intro h0
      have := congrArg (Polynomial.eval₂ (nfLift _ hAj) (ev μj Bj)) huv
      rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_one] at this
      erw [h0, hBj] at this
      rw [mul_zero, mul_zero, add_zero] at this
      exact zero_ne_one this

/-- **M1c, `deg π ≥ 2`: `fibreNF` passes `checkFibre`**, for any `FactorDeliverable`. -/
theorem checkFibre_fibreNF (F : FactorDeliverable) {C : Curve} {T : PQ} (hT : superF C = some T) (π : PQ)
    (hπ : π.leadingCoeff = 1) (hπirr : Irreducible (tp π)) (h2 : 2 ≤ π.natDegree) (hTπ : ¬ T % π = 0)
    (N : ℕ) (hN : 2 ≤ N) :
    checkFibre C (powB C.n) (fibreNF F C T π N) = true := by
  have hchk : checkIrrZ π (zcertOf π) = true := zcertOf_complete π hπ hπirr
  rw [fibreNF_eq F C T π N ⟨h2, hchk⟩]
  haveI := fact_irreducible_of_checkIrrZ π h2 (zcertOf π) hchk
  exact checkFibre_NF_core (F (nfParams π h2)) hT π hπ hπirr (nfParams_poly π h2 hπ) rfl hTπ N hN

end Risch.AlgC.M1
