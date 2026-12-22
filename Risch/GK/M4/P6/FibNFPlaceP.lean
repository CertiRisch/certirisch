import Risch.GK.M4.P6.ResNFP
import Risch.AlgC.M4.P6.FibNFFibreP

/-!
# ADR 0065 GK group 3 (over a constant field `K`): the places over `π` of degree `≥ 2` pass `checkPlaceK`

Ported from `Risch/AlgC/M4/P6/FibNFPlaceP.lean` (ADR 0065 §28.49–§28.52, route R), over `K` with `ClassCBase K`:
`ℚ(α) = NF P` becomes the checked presentation `K[x]/(π) = NF (presField w)`, and `nfLift A` the residue map `σ` of
`resNF_facts`. Same proof otherwise. Reused generic twins: `mult_of_factorsσ`, `not_root_of_ne`, `checkPlaceK_placeP`,
`bivCoordP`. The ℚ file is unchanged.

- `fibAtNF_map`: `F(A, Y) = σ(F(θ, Y))`;
- **`checkPlace_placeNFP`**: `placeNFP`'s witness passes `checkPlaceK` (`resNF_facts`, `checkPlaceK_placeP`).
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.M4.P6

open Polynomial CompPoly Risch Risch.GC Risch.GC.K Risch.NumField Risch.AlgCK
open Risch.AlgC.M4.P6 (Fμ gH checkPlaceK_placeP bivCoordP mult_of_factorsσ)
open Risch.AlgC (IrrCertSystem FactorSystem)

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K]
variable {W : Type} [Inhabited W]

/-- `evθ w p = p^ι(θ)`. -/
lemma evθ_eq (w : PresW) (ι : K →+* NF (presField w)) (hι : ∀ x, ι x = ιOf w x) (p : Poly K) :
    evθ w p = ((tp p).map ι).eval (NF.ofCPoly w.θ) := by
  rw [evθ, list_sum_range, eval_map, eval₂_eq_sum_range (p := tp p) ι, CPolynomial.natDegree_toPoly]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hι, CPolynomial.coeff_toPoly]

section NF

variable (w : PresW) [Fact (Irreducible (presField w).poly)]

lemma tp_fibAtNF (D : Curve K) :
    tp (fibAtNF w D) = ∑ i ∈ Finset.range (D.n + 1), Polynomial.C (evθ w (Risch.GC.K.coefA D i)) * X ^ i := by
  rw [fibAtNF, tp_lsum, List.map_map, list_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, CPolynomial.C_toPoly,
    CPolynomial.X_toPoly]

variable {w}

lemma coeff_tp_fibAtNF_n {π : Poly K} (hw : checkPres π w = true) (D : Curve K) :
    (tp (fibAtNF w D)).coeff D.n = 1 := by
  obtain ⟨-, ι, hι, -⟩ := checkPres_sound π w hw
  rw [tp_fibAtNF, finsetSum_coeff, Finset.sum_eq_single D.n (fun b _ hb => by rw [coeff_C_mul_X_pow, if_neg (Ne.symm hb)])
    (fun h => absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) h), coeff_C_mul_X_pow, if_pos rfl,
    Risch.GC.K.coefA, if_pos rfl, evθ_eq w ι hι, CPolynomial.toPoly_one, Polynomial.map_one, eval_one]

lemma natDegree_tp_fibAtNF {π : Poly K} (hw : checkPres π w = true) (D : Curve K) :
    (tp (fibAtNF w D)).natDegree = D.n := by
  apply le_antisymm
  · rw [tp_fibAtNF]
    refine natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_C_mul_X_pow_le _ _).trans ?_
    have := Finset.mem_range.1 hi; omega
  · exact le_natDegree_of_ne_zero (by rw [coeff_tp_fibAtNF_n hw]; exact one_ne_zero)

lemma fibAtNF_ne_zero {π : Poly K} (hw : checkPres π w = true) (D : Curve K) : fibAtNF w D ≠ 0 := fun h => by
  have := coeff_tp_fibAtNF_n hw D; rw [h, CPolynomial.toPoly_zero, coeff_zero] at this
  exact zero_ne_one this

/-- **`F(A, Y) = σ(F(θ, Y))`** for a residue map `σ` over `K`. -/
lemma fibAtNF_map {π : Poly K} (hw : checkPres π w = true) (D : Curve K) (μ : Poly K) [Fact (Irreducible (tp μ))]
    (σ : NF (presField w) →+* Kμ μ) (hσ : ∀ k, σ (ιOf w k) = algebraMap K (Kμ μ) k) :
    (Fμ D μ).map (evalRingHom (σ (NF.ofCPoly w.θ))) = (tp (fibAtNF w D)).map σ := by
  rw [tp_fibAtNF, Fμ, ← Risch.G5.K.sum_coefA D]
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
    coe_mapRingHom, coe_evalRingHom]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  rw [map_evθ π w hw σ hσ, Polynomial.eval_map, ← Polynomial.aeval_def]

/-- The value of a factor's coordinates over `K[x]/(π)`. -/
lemma val_coordsNF {π : Poly K} (hw : checkPres π w = true) {R : Type} [CommRing R] [Algebra K R] (n : ℕ)
    (g : Poly (NF (presField w))) (hg : g.natDegree < n) (σ : NF (presField w) →+* R)
    (hσ : ∀ k, σ (ιOf w k) = algebraMap K R k) (y : R) :
    ∑ k ∈ Finset.range n, aeval (σ (NF.ofCPoly w.θ)) (tp (lget (coordsNF (K := K) n π.natDegree w g) k)) * y ^ k =
      ((tp g).map σ).eval y := by
  rw [eval_map, eval₂_eq_sum_range' _ (by rw [← CPolynomial.natDegree_toPoly]; exact hg)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [coordsNF, Risch.GC.K.lget_map_range _ (Finset.mem_range.1 hk), aeval_backPoly π w hw σ hσ,
    CPolynomial.coeff_toPoly]

/-- The uniformizer `g(x, y)` over `K[x]/(π)`: `G(A, ·) = σ(g)` when `deg g < n`. -/
lemma bivCoordP_coordsNF {π : Poly K} (hw : checkPres π w = true) {E : Type} [Field E] [Algebra K E] (n : ℕ)
    (g : Poly (NF (presField w))) (hg : g.natDegree < n) (σ : NF (presField w) →+* E)
    (hσ : ∀ k, σ (ιOf w k) = algebraMap K E k) :
    ((bivCoordP n (coordsNF n π.natDegree w g)).map (mapRingHom (algebraMap K E))).map
        (evalRingHom (σ (NF.ofCPoly w.θ))) = (tp g).map σ := by
  ext k
  rw [coeff_map, coeff_map, bivCoordP, finsetSum_coeff, coeff_map]
  by_cases hk : k < n
  · rw [Finset.sum_eq_single k (fun b _ hb => by rw [coeff_monomial, if_neg hb])
      (fun h => absurd (Finset.mem_range.2 hk) h), coeff_monomial, if_pos rfl, coordsNF,
      Risch.GC.K.lget_map_range _ hk, CPolynomial.coeff_toPoly]
    simp only [coe_mapRingHom, coe_evalRingHom, Polynomial.eval_map]
    rw [← Polynomial.aeval_def, aeval_backPoly π w hw σ hσ]
  · rw [Finset.sum_eq_zero fun b hb => by rw [coeff_monomial, if_neg]; rintro rfl; exact hk (Finset.mem_range.1 hb)]
    rw [coeff_eq_zero_of_natDegree_lt (by rw [← CPolynomial.natDegree_toPoly]; omega)]
    simp

/-- A factorization system's factorization of `f`, in `(NF M)[X]`. -/
lemma tp_factorNF (F : FactorSystem (NF (presField w))) (f : Poly (NF (presField w))) (hf : f ≠ 0) :
    tp f = Polynomial.C f.leadingCoeff * ((F.factor f).map fun ge => tp ge.1 ^ ge.2).prod := by
  have h := (F.spec f hf).1
  conv_lhs => rw [← h]
  rw [CPolynomial.toPoly_mul, CPolynomial.C_toPoly, Risch.AlgC.M1.toPoly_list_prod_NF, List.map_map]
  congr 2
  exact List.map_congr_left fun ge _ => by simp [CPolynomial.toPoly_pow]

/-- A factor of `F(θ, Y)` has degree at most `n`, and `< n` when `e ≥ 2`. -/
lemma natDegree_factor_fibAtNF {π : Poly K} (hw : checkPres π w = true) (D : Curve K)
    (FN : FactorSystem (NF (presField w))) (ge : Poly (NF (presField w)) × ℕ) (hge : ge ∈ FN.factor (fibAtNF w D)) :
    ge.1.natDegree ≤ D.n ∧ (2 ≤ ge.2 → ge.1.natDegree < D.n) := by
  have hf0 := fibAtNF_ne_zero hw D
  obtain ⟨-, -, hgs⟩ := FN.spec _ hf0
  obtain ⟨-, hgirr, he1⟩ := hgs ge hge
  have hdvd : tp ge.1 ^ ge.2 ∣ tp (fibAtNF w D) := by
    rw [tp_factorNF FN _ hf0]
    exact dvd_mul_of_dvd_right (List.dvd_prod (List.mem_map.2 ⟨ge, hge, rfl⟩)) _
  have h1 := natDegree_le_of_dvd hdvd (fun h => hf0 (CPolynomial.toPoly_injective (by
    rw [h, CPolynomial.toPoly_zero])))
  rw [natDegree_pow, natDegree_tp_fibAtNF hw] at h1
  have h2 := hgirr.natDegree_pos
  rw [CPolynomial.natDegree_toPoly]
  constructor
  · nlinarith
  · intro he2; nlinarith

end NF

section PlaceNF

/-- **The places over `π` of degree `≥ 2` pass `checkPlaceK`.** -/
theorem checkPlace_placeNFP (F : FactorSystem K) (S : IrrCertSystem K W) (D : Curve K) [Fact (Irreducible D.toPolyK)]
    (hn : 2 ≤ D.n) (π : Poly K) (hloc : LocSmooth D π) (hπm : π.leadingCoeff = 1) (hπirr : Irreducible (tp π))
    (w : PresW) (hw : checkPres π w = true) [Fact (Irreducible (presField w).poly)]
    (FN : FactorSystem (NF (presField w))) (N : ℕ) (ge : Poly (NF (presField w)) × ℕ)
    (hge : ge ∈ FN.factor (fibAtNF w D)) :
    checkPlaceK S D (powBK D.n) π (placeNFP F S D π w N ge) = true ∧
      N ≤ (placeNFP F S D π w N ge).ys.length := by
  classical
  have hf0 := fibAtNF_ne_zero hw D
  obtain ⟨-, hnd, hgs⟩ := FN.spec _ hf0
  obtain ⟨hgm, hgirr, he1⟩ := hgs ge hge
  obtain ⟨hgn, hdegg⟩ := natDegree_factor_fibAtNF hw D FN ge hge
  obtain ⟨μ, A, B, rg, hres, -, hμm, hμirr, σ, hσι, hσθ, hroot, hrg⟩ :=
    resNF_facts F D.n π hπm hπirr w hw ge.1 hgm hgirr hgn
  haveI : Fact (Irreducible (tp μ)) := ⟨hμirr⟩
  have hwp : placeNFP F S D π w N ge =
      Risch.AlgC.M4.P6.placeP S D π μ A B ge.2 N (unifP D.n ge.2 π (coordsNF D.n π.natDegree w ge.1)) rg := by
    simp only [placeNFP, hres]
  rw [hwp]
  have hA : Polynomial.aeval (ev μ A) (tp π) = 0 := by
    rw [← hσθ, ← map_evθ π w hw σ hσι, evθ_self π w hw, map_zero]
  -- the factorization over `K[x]/(π)`, in `(NF M)[X]`
  set gs := (FN.factor (fibAtNF w D)).map fun g => (tp g.1, g.2) with hgsdef
  have hfac : tp (fibAtNF w D) = Polynomial.C (fibAtNF w D).leadingCoeff * (gs.map fun g => g.1 ^ g.2).prod := by
    rw [tp_factorNF FN _ hf0, hgsdef, List.map_map]; rfl
  have hnd' : (gs.map (·.1)).Nodup := by
    have : gs.map (·.1) = ((FN.factor (fibAtNF w D)).map (·.1)).map tp := by
      simp [hgsdef, List.map_map, Function.comp_def]
    rw [this]
    exact hnd.map CPolynomial.toPoly_injective
  have hgs' : ∀ g ∈ gs, g.1.Monic ∧ Irreducible g.1 := by
    intro g hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    exact ⟨by rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly]; exact (hgs g' hg').1, (hgs g' hg').2.1⟩
  have hlc : (fibAtNF w D).leadingCoeff ≠ 0 := by
    rw [CPolynomial.leadingCoeff_toPoly]
    exact leadingCoeff_ne_zero.2 (fun h => hf0 (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero])))
  have hmul := mult_of_factorsσ σ _ _ hlc gs hfac hnd' hgs' (tp ge.1, ge.2) (List.mem_map.2 ⟨ge, hge, rfl⟩) _ hroot
  rw [← fibAtNF_map hw D μ σ hσι, hσθ] at hmul
  refine checkPlaceK_placeP S D π μ A B ge.2 N _ _ hπm hπirr
    (by rw [CPolynomial.leadingCoeff_toPoly]; exact hμm.leadingCoeff) he1 (by omega) hA hmul.1 hmul.2
    (fun he2 => by
      refine hloc μ inferInstance _ _ hA ?_ ?_
      · have := hmul.1 0 (by omega); rwa [taylor_coeff_zero] at this
      · have := hmul.1 1 (by omega); rwa [taylor_coeff_one] at this)
    (fun h => by simp [unifP, h]) (fun he2 => ?_) ?_
  · rw [unifP, if_neg (by omega), ← hσθ, bivCoordP_coordsNF hw _ _ (hdegg he2) σ hσι]
    refine ⟨hroot, ?_⟩
    have hsep : ((tp ge.1).map σ).Separable := hgirr.separable.map
    rw [← Polynomial.coe_aeval_eq_eval] at hroot ⊢
    exact hsep.aeval_derivative_ne_zero hroot
  · rw [← ev_pX_root]; exact hrg

end PlaceNF

end Risch.GK.M4.P6
