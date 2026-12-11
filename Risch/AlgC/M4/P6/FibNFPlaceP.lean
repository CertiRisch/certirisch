import Risch.AlgC.M4.P6.ResNFP

/-!
# ADR 0062 P6-S1 for `supportP`: the places over `π` of degree `≥ 2` pass `checkPlaceK`

Over `ℚ(α) = NF P` (`P.poly = π`), with the residue map `σ = nfLift A : ℚ(α) → ℚ[z]/(μ)` (`α ↦ A`):
- `mult_of_factorsσ`: the exact multiplicity of a root of one factor of a factorization over a field `F₀`, mapped by
  `σ` (distinct monic irreducibles are coprime, so they share no root);
- `fibAtNF_map`: `F(A, Y) = σ(F(α, Y))`;
- **`checkPlace_placeNFP`**: `placeNFP`'s witness passes `checkPlaceK` (`resNF_facts`, `checkPlaceK_placeP`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial CompPoly Risch.GC Risch.GC.K Risch.NumField
open Risch.AlgC (IrrCertSystem FactorDeliverable)

local notation "tp" => CPolynomial.toPoly

section Gen

variable {F₀ E : Type} [Field F₀] [Field E] (σ : F₀ →+* E)

/-- Distinct monic irreducibles share no root. -/
lemma not_root_of_ne {p q : F₀[X]} (hp : Irreducible p) (hq : Irreducible q) (hpm : p.Monic) (hqm : q.Monic)
    (hne : q ≠ p) {η : E} (hη : (p.map σ).eval η = 0) : (q.map σ).eval η ≠ 0 := by
  have hcop : IsCoprime p q := (hp.coprime_iff_not_dvd).2 fun hdvd =>
    hne (eq_of_monic_of_associated hqm hpm (hp.associated_of_dvd hq hdvd).symm)
  obtain ⟨u, v, huv⟩ := hcop
  intro h0
  have := congrArg (fun r => (r.map σ).eval η) huv
  simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, hη, h0, mul_zero, add_zero,
    Polynomial.map_one, eval_one] at this
  exact zero_ne_one this

/-- **The exact multiplicity**, over a field `F₀` mapped by `σ`. -/
lemma mult_of_factorsσ [CharZero F₀] (f : F₀[X]) (c : F₀) (hc : c ≠ 0) (gs : List (F₀[X] × ℕ))
    (hf : f = Polynomial.C c * (gs.map fun ge => ge.1 ^ ge.2).prod) (hnd : (gs.map (·.1)).Nodup)
    (hgs : ∀ ge ∈ gs, ge.1.Monic ∧ Irreducible ge.1) (gi : F₀[X] × ℕ) (hgi : gi ∈ gs) (η : E)
    (hη : (gi.1.map σ).eval η = 0) :
    (∀ j < gi.2, (taylor η (f.map σ)).coeff j = 0) ∧ (taylor η (f.map σ)).coeff gi.2 ≠ 0 := by
  classical
  have hroot : ∀ ge ∈ gs, (ge.1.map σ).eval η = 0 ↔ ge.1 = gi.1 := by
    intro ge hge
    refine ⟨fun h => ?_, fun h => by rw [h]; exact hη⟩
    by_contra hne
    exact not_root_of_ne σ (hgs gi hgi).2 (hgs ge hge).2 (hgs gi hgi).1 (hgs ge hge).1 hne hη h
  set L := gs.map fun ge => (ge.1.map σ, ge.2) with hL
  obtain ⟨h, hh, hh0⟩ := list_split η L (fun ge hge h0 => by
    obtain ⟨ge', hge', rfl⟩ := List.mem_map.1 hge
    simp only at h0 ⊢
    have hsep : (ge'.1.map σ).Separable := ((hgs ge' hge').2.separable).map
    rw [← Polynomial.coe_aeval_eq_eval] at h0 ⊢
    exact hsep.aeval_derivative_ne_zero h0)
  have hfilt : ((L.filter fun ge => decide (ge.1.eval η = 0)).map (·.2)).sum = gi.2 := by
    rw [hL, List.filter_map, List.map_map]
    have : (gs.filter ((fun ge => decide (ge.1.eval η = 0)) ∘ fun ge : F₀[X] × ℕ => (ge.1.map σ, ge.2))) =
        gs.filter fun y => decide (y.1 = gi.1) :=
      List.filter_congr fun ge hge => by rw [Function.comp_apply, decide_eq_decide]; exact hroot ge hge
    rw [this]
    exact sum_filter_key gs hnd gi hgi
  rw [hfilt] at hh
  refine taylor_split _ (Polynomial.C (σ c) * h) η gi.2 ?_ (by
    rw [eval_mul, eval_C]; exact mul_ne_zero ((map_ne_zero_iff _ σ.injective).2 hc) hh0)
  rw [hf, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_list_prod, List.map_map]
  have : ((gs.map fun ge => ge.1 ^ ge.2).map (Polynomial.map σ)) = L.map fun ge => ge.1 ^ ge.2 := by
    rw [hL, List.map_map, List.map_map]
    exact List.map_congr_left fun ge _ => by simp [Polynomial.map_pow]
  rw [List.map_map] at this
  rw [this, hh]; ring

end Gen

section NF

variable {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)] {W : Type} [Inhabited W]

lemma tp_fibAtNF (D : Curve ℚ) :
    tp (fibAtNF (P := P) D) = ∑ i ∈ Finset.range (D.n + 1), Polynomial.C (NF.ofCPoly (Risch.GC.K.coefA D i)) * X ^ i := by
  rw [fibAtNF]
  have htp : ∀ (l : List (Poly (NF P))), tp l.sum = (l.map tp).sum := fun l => by
    induction l with
    | nil => simp
    | cons x l ih => rw [List.sum_cons, CPolynomial.toPoly_add, ih, List.map_cons, List.sum_cons]
  rw [htp, List.map_map, Risch.GC.list_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, CPolynomial.C_toPoly,
    CPolynomial.X_toPoly]

lemma coeff_tp_fibAtNF_n (D : Curve ℚ) : (tp (fibAtNF (P := P) D)).coeff D.n = 1 := by
  rw [tp_fibAtNF, finsetSum_coeff, Finset.sum_eq_single D.n (fun b _ hb => by rw [coeff_C_mul_X_pow, if_neg (Ne.symm hb)])
    (fun h => absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) h), coeff_C_mul_X_pow, if_pos rfl,
    Risch.GC.K.coefA, if_pos rfl]
  apply (NF.equivAdjoinRoot P).injective
  rw [equivAdjoinRoot_ofCPoly, CPolynomial.toPoly_one, map_one, map_one]

lemma natDegree_tp_fibAtNF (D : Curve ℚ) : (tp (fibAtNF (P := P) D)).natDegree = D.n := by
  apply le_antisymm
  · rw [tp_fibAtNF]
    refine natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_C_mul_X_pow_le _ _).trans ?_
    have := Finset.mem_range.1 hi; omega
  · exact le_natDegree_of_ne_zero (by rw [coeff_tp_fibAtNF_n]; exact one_ne_zero)

lemma fibAtNF_ne_zero (D : Curve ℚ) : fibAtNF (P := P) D ≠ 0 := fun h => by
  have := coeff_tp_fibAtNF_n (P := P) D; rw [h, CPolynomial.toPoly_zero, coeff_zero] at this
  exact zero_ne_one this

/-- **`F(A, Y) = σ(F(α, Y))`** for `σ = nfLift A`. -/
lemma fibAtNF_map (D : Curve ℚ) (μ : PQ) [Fact (Irreducible (tp μ))] (a₀ : Risch.GC.K.Kμ μ)
    (hA : Polynomial.aeval a₀ P.poly = 0) :
    (Fμ D μ).map (evalRingHom a₀) = (tp (fibAtNF (P := P) D)).map (M1.nfLift a₀ hA) := by
  rw [tp_fibAtNF, Fμ, ← Risch.G5.K.sum_coefA D]
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
    coe_mapRingHom, coe_evalRingHom]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  rw [M1.nfLift_ofCPoly, Polynomial.eval_map, ← Polynomial.aeval_def]
  rfl

/-- The value of a factor's coordinates over `ℚ(α)`. -/
lemma val_coordsNF {R : Type} [CommRing R] [Algebra ℚ R] (n : ℕ) (g : Poly (NF P)) (hg : g.natDegree < n)
    (a₀ : R) (hA : Polynomial.aeval a₀ P.poly = 0) (y : R) :
    ∑ k ∈ Finset.range n, aeval a₀ (tp (lget (M1.coordsNF n g) k)) * y ^ k = ((tp g).map (M1.nfLift a₀ hA)).eval y := by
  rw [eval_map, eval₂_eq_sum_range' _ (by rw [← CPolynomial.natDegree_toPoly]; exact hg)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [M1.coordsNF, Risch.GC.K.lget_map_range _ (Finset.mem_range.1 hk), ← M1.nfLift_apply hA,
    CPolynomial.coeff_toPoly]

/-- The uniformizer `g(x, y)` over `ℚ(α)`: `G(A, ·) = σ(g)` when `deg g < n`. -/
lemma bivCoordP_coordsNF {E : Type} [Field E] [Algebra ℚ E] (n : ℕ) (g : Poly (NF P)) (hg : g.natDegree < n)
    (a₀ : E) (hA : Polynomial.aeval a₀ P.poly = 0) :
    ((bivCoordP n (M1.coordsNF n g)).map (mapRingHom (algebraMap ℚ E))).map (evalRingHom a₀) =
      (tp g).map (M1.nfLift a₀ hA) := by
  ext k
  rw [coeff_map, coeff_map, bivCoordP, finsetSum_coeff, coeff_map]
  by_cases hk : k < n
  · rw [Finset.sum_eq_single k (fun b _ hb => by rw [coeff_monomial, if_neg hb])
      (fun h => absurd (Finset.mem_range.2 hk) h), coeff_monomial, if_pos rfl, M1.coordsNF,
      Risch.GC.K.lget_map_range _ hk, M1.nfLift_apply hA, CPolynomial.coeff_toPoly]
    simp only [coe_mapRingHom, coe_evalRingHom, Polynomial.eval_map, Polynomial.aeval_def]
  · rw [Finset.sum_eq_zero fun b hb => by rw [coeff_monomial, if_neg]; rintro rfl; exact hk (Finset.mem_range.1 hb)]
    rw [coeff_eq_zero_of_natDegree_lt (by rw [← CPolynomial.natDegree_toPoly]; omega)]
    simp

end NF

section PlaceNF

variable {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)] {W : Type} [Inhabited W]

/-- A factorization system's factorization of `f`, in `(NF P)[X]`. -/
lemma tp_factor (F : Risch.AlgC.FactorSystem (NF P)) (f : Poly (NF P)) (hf : f ≠ 0) :
    tp f = Polynomial.C f.leadingCoeff * ((F.factor f).map fun ge => tp ge.1 ^ ge.2).prod := by
  have h := (F.spec f hf).1
  conv_lhs => rw [← h]
  rw [CPolynomial.toPoly_mul, CPolynomial.C_toPoly, M1.toPoly_list_prod_NF, List.map_map]
  congr 2
  exact List.map_congr_left fun ge _ => by simp [CPolynomial.toPoly_pow]

/-- **The places over `π` of degree `≥ 2` pass `checkPlaceK`.** -/
theorem checkPlace_placeNFP (S : IrrCertSystem ℚ W) (D : Curve ℚ) [Fact (Irreducible D.toPolyK)]
    (hn : 2 ≤ D.n) (hsm : SmoothProjP D.n (D.toPoly.map (mapRingHom (algebraMap ℚ (AlgebraicClosure ℚ)))))
    (π : PQ) (hπm : π.leadingCoeff = 1) (hπirr : Irreducible (tp π)) (hP : P.poly = tp π) (hd : P.d = π.natDegree)
    (F : Risch.AlgC.FactorSystem (NF P)) (N : ℕ) (ge : Poly (NF P) × ℕ) (hge : ge ∈ F.factor (fibAtNF D)) :
    checkPlaceK S D (powBK D.n) π (placeNFP S D π N ge) = true ∧ N ≤ (placeNFP S D π N ge).ys.length := by
  classical
  have hf0 := fibAtNF_ne_zero (P := P) D
  obtain ⟨-, hnd, hgs⟩ := F.spec _ hf0
  obtain ⟨hgm, hgirr, he1⟩ := hgs ge hge
  have hgmon : (tp ge.1).Monic := by rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly]; exact hgm
  obtain ⟨μ, A, B, rg, hres, -, hμm, hμirr, hA, hroot, hrg⟩ :=
    M1.resNF_facts D.n hn π hπm hπirr hP hd ge.1 hgm hgirr
  haveI : Fact (Irreducible (tp μ)) := ⟨hμirr⟩
  have hw : placeNFP S D π N ge = placeP S D π μ A B ge.2 N (unifP D.n ge.2 π (M1.coordsNF D.n ge.1)) rg := by
    simp only [placeNFP, hres]
  rw [hw]
  have hA' : Polynomial.aeval (Risch.GC.K.ev μ A) P.poly = 0 := hA
  set σ := M1.nfLift (Risch.GC.K.ev μ A) hA' with hσ
  have hroot' : ((tp ge.1).map σ).eval (Risch.GC.K.ev μ B) = 0 := by rw [Polynomial.eval_map]; exact hroot
  -- the factorization over `ℚ(α)`, in `(NF P)[X]`
  set gs := (F.factor (fibAtNF D)).map fun g => (tp g.1, g.2) with hgsdef
  have hfac : tp (fibAtNF (P := P) D) = Polynomial.C (fibAtNF (P := P) D).leadingCoeff *
      (gs.map fun g => g.1 ^ g.2).prod := by
    rw [tp_factor F _ hf0, hgsdef, List.map_map]; rfl
  have hnd' : (gs.map (·.1)).Nodup := by
    have : gs.map (·.1) = ((F.factor (fibAtNF (P := P) D)).map (·.1)).map tp := by
      simp [hgsdef, List.map_map, Function.comp_def]
    rw [this]
    exact hnd.map CPolynomial.toPoly_injective
  have hgs' : ∀ g ∈ gs, g.1.Monic ∧ Irreducible g.1 := by
    intro g hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    exact ⟨by rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly]; exact (hgs g' hg').1, (hgs g' hg').2.1⟩
  have hlc : (fibAtNF (P := P) D).leadingCoeff ≠ 0 := by
    rw [CPolynomial.leadingCoeff_toPoly]
    exact leadingCoeff_ne_zero.2 (fun h => hf0 (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero])))
  have hmul := mult_of_factorsσ σ _ _ hlc gs hfac hnd' hgs' (tp ge.1, ge.2) (List.mem_map.2 ⟨ge, hge, rfl⟩) _ hroot'
  rw [← fibAtNF_map D μ _ hA'] at hmul
  have hdegg : 2 ≤ ge.2 → ge.1.natDegree < D.n := by
    intro he2
    have hdvd : tp ge.1 ^ ge.2 ∣ tp (fibAtNF (P := P) D) := by
      rw [hfac]
      exact dvd_mul_of_dvd_right (List.dvd_prod (List.mem_map.2 ⟨(tp ge.1, ge.2), List.mem_map.2 ⟨ge, hge, rfl⟩, rfl⟩)) _
    have h1 := natDegree_le_of_dvd hdvd (fun h => hf0 (CPolynomial.toPoly_injective (by
      rw [h, CPolynomial.toPoly_zero])))
    rw [natDegree_pow, natDegree_tp_fibAtNF] at h1
    have h2 := hgirr.natDegree_pos
    rw [CPolynomial.natDegree_toPoly]
    nlinarith
  refine checkPlaceK_placeP S D π μ A B ge.2 N _ _ hπm hπirr
    (by rw [CPolynomial.leadingCoeff_toPoly]; exact hμm.leadingCoeff) he1 (by omega)
    (by rw [← hP]; exact hA') hmul.1 hmul.2
    (fun he2 => by
      refine fx_ne_zero_of_smooth D hsm μ _ _ ?_ ?_
      · have := hmul.1 0 (by omega); rwa [taylor_coeff_zero] at this
      · have := hmul.1 1 (by omega); rwa [taylor_coeff_one] at this)
    (fun h => by simp [unifP, h]) (fun he2 => ?_) ?_
  · rw [unifP, if_neg (by omega)]
    erw [bivCoordP_coordsNF _ _ (hdegg he2) _ hA']
    refine ⟨hroot', ?_⟩
    have hsep : ((tp ge.1).map σ).Separable := hgirr.separable.map
    rw [← Polynomial.coe_aeval_eq_eval] at hroot' ⊢
    exact hsep.aeval_derivative_ne_zero hroot'
  · rw [← ev_pX_root]; exact hrg

end PlaceNF

end Risch.AlgC.M4.P6
