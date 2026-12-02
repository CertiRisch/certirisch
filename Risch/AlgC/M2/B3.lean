import Risch.AlgC.M2.LocalBC
import Risch.AlgC.M2.PointsW
import Risch.AlgC.M2.Points
import Risch.AlgC.M2.DivBCLin
import Risch.AlgC.M2.DivBC
import Risch.AlgC.M2.PlaceOver
import Risch.AlgC.M2.Bases
import Risch.AlgC.M2.BCMap
import Risch.AlgC.M1.FibreOf
import Risch.AlgC.M1.Descent
import Risch.AlgC.F2.Deliver
import Risch.K0.G5Compat
import Risch.K0.DivToK
import Risch.K0.CompatPl

/-!
# ADR 0058 part A, S3: bridge B3 (A.6, amendment A3)

**B3 `redEq_baseChange`**: ℚ's reduction equation for `N·D` gives the one for `N·divBC D` over `K = NF P`.
`b3_redPolyσ_mapP` (`σ` fixes ℚ) and the key identity `b3_redDivσ_divBC`: `redDivσ σ C_K f_K (divBC D) =
redDiv C f D`. At a finite place `P` (`b3_fin`): a checked witness from M1's complete fibre over `P`'s `π`;
the places over `P` are the base-changed witnesses' (`LocalBC`), of index 1, and their points partition
`P`'s (`overPl_iff_root_ofσ'` on both curves; roots of `μ` = ⊔ roots of its `K`-factors). At infinity
(`b3_inf`): one place on each curve, index 1 (`v(x) = exp n` on both). `fd_` lemmas: the factors of `mapP μ`
through a `FactorSystem` (exponent 1, product, coprime, a `K`-factor of `π` vanishing at `α` mod each).
-/

/-!
# ADR 0058 part A, S3: bridge B3 `redEq_baseChange` (the reduction equation over `K = NF P`)

* **Factor data (`fd_`, shared with B2).** For `μ` monic and ℚ-irreducible, the factors of `mapP μ`
  from any `FactorSystem K` are simple (`fd_exp_one`), their product is `mapP μ` (`fd_prod`), they are
  monic irreducible (`fd_monic_irr`) and pairwise coprime (`fd_coprime`); for a checked ℚ place witness
  over `π`, each factor `μk` of `mapP w.μ` has a factor `πj` of `mapP π` with `πj(α) ≡ 0 mod μk`
  (`fd_root`, through `fd_ev_sevalQ`: `sevalQ μ 1 g [a]` reads `g(a)` mod `μ`).
* **Finite places (`b3_fin`).** M1's complete fibre names `P` (`b3_exists_witness`); the base-changed
  witnesses give the places over `P`, all of index 1 (`lb_*_powB`), and the `𝕂`-points over `P` are
  the disjoint union of those over the places above it (roots of `μ` = ⊔ roots of the `μk`).
* **The infinite place (`b3_inf`).** One infinite place on each curve, `v(x) = exp n` at both, so
  index 1.
* **The key identity (`b3_redDivσ_divBC`):** `redDivσ σ C_K (mapP f) (divBC D) = redDiv C f D`; with
  `b3_redPolyσ_mapP` it gives B3.
-/

namespace Risch.AlgC.M2

open CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1
open IsDedekindDomain

set_option linter.unusedSectionVars false

section FactorData

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

lemma fd_toPoly_list_prod (l : List (Poly K)) :
    CPolynomial.toPoly l.prod = (l.map CPolynomial.toPoly).prod := by
  have := map_list_prod (CPolynomial.ringEquiv (R := K)) l
  exact this.trans (congrArg _ (List.map_congr_left fun _ _ => rfl))

lemma fd_monic_mapP {μ : Poly ℚ} (hμ : μ.leadingCoeff = 1) :
    (CPolynomial.toPoly (mapP (K := K) μ)).Monic := by
  rw [ebc_toPoly_mapP]
  refine Polynomial.Monic.map _ ?_
  rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly, hμ]

lemma fd_lc_mapP {μ : Poly ℚ} (hμ : μ.leadingCoeff = 1) : (mapP (K := K) μ).leadingCoeff = 1 := by
  rw [CPolynomial.leadingCoeff_toPoly]; exact fd_monic_mapP hμ

lemma fd_mapP_ne_zero {μ : Poly ℚ} (hμ : μ.leadingCoeff = 1) : mapP (K := K) μ ≠ 0 := by
  intro h
  have := fd_monic_mapP (K := K) hμ
  rw [h, CPolynomial.toPoly_zero] at this
  exact Polynomial.not_monic_zero this

variable (Fs : FactorSystem K)

/-- The factorization of a monic `g`: the product of the factors' powers (as polynomials). -/
lemma fd_prod_pow {g : Poly K} (hg : g.leadingCoeff = 1) (hg0 : g ≠ 0) :
    CPolynomial.toPoly g = ((Fs.factor g).map fun qe => CPolynomial.toPoly qe.1 ^ qe.2).prod := by
  have h := congrArg CPolynomial.toPoly (Fs.spec g hg0).1
  rw [CPolynomial.toPoly_mul, CPolynomial.C_toPoly, hg, Polynomial.C_1, one_mul,
    fd_toPoly_list_prod, List.map_map] at h
  rw [← h]
  congr 1
  refine List.map_congr_left fun qe _ => ?_
  simp [CPolynomial.toPoly_pow]


/-- **Factor data: every exponent is 1.** The factors of `mapP μ` (`μ` monic, ℚ-irreducible) are
simple: `μ` is separable (characteristic 0), so `mapP μ` is squarefree. -/
lemma fd_exp_one {μ : Poly ℚ} (hμ : μ.leadingCoeff = 1) (hirr : Irreducible (CPolynomial.toPoly μ)) :
    ∀ qe ∈ Fs.factor (mapP μ), qe.2 = 1 := by
  intro qe hqe
  have hsq : Squarefree (CPolynomial.toPoly (mapP (K := K) μ)) := by
    rw [ebc_toPoly_mapP]
    exact (hirr.separable.map).squarefree
  obtain ⟨-, hqirr, he⟩ := (Fs.spec _ (fd_mapP_ne_zero hμ)).2.2 qe hqe
  by_contra hne
  have h2 : 2 ≤ qe.2 := by omega
  have hdvd : CPolynomial.toPoly qe.1 ^ qe.2 ∣ CPolynomial.toPoly (mapP (K := K) μ) := by
    rw [fd_prod_pow Fs (fd_lc_mapP hμ) (fd_mapP_ne_zero hμ)]
    exact List.dvd_prod (List.mem_map.2 ⟨qe, hqe, rfl⟩)
  have hdvd2 : CPolynomial.toPoly qe.1 * CPolynomial.toPoly qe.1 ∣
      CPolynomial.toPoly (mapP (K := K) μ) :=
    (by rw [← pow_two]; exact pow_dvd_pow _ h2 : _ ∣ _).trans hdvd
  exact hqirr.not_isUnit (hsq _ hdvd2)

/-- **Factor data: the product.** `toPoly (mapP μ)` is the product of its factors. -/
lemma fd_prod {μ : Poly ℚ} (hμ : μ.leadingCoeff = 1) (hirr : Irreducible (CPolynomial.toPoly μ)) :
    CPolynomial.toPoly (mapP (K := K) μ) =
      (((Fs.factor (mapP μ)).map (·.1)).map CPolynomial.toPoly).prod := by
  rw [fd_prod_pow Fs (fd_lc_mapP hμ) (fd_mapP_ne_zero hμ), List.map_map]
  congr 1
  refine List.map_congr_left fun qe hqe => ?_
  simp [fd_exp_one Fs hμ hirr qe hqe]

/-- **Factor data: monic and irreducible.** -/
lemma fd_monic_irr {g : Poly K} (hg0 : g ≠ 0) :
    ∀ q ∈ (Fs.factor g).map (·.1), q.leadingCoeff = 1 ∧ Irreducible (CPolynomial.toPoly q) := by
  intro q hq
  obtain ⟨qe, hqe, rfl⟩ := List.mem_map.1 hq
  obtain ⟨h1, h2, -⟩ := (Fs.spec g hg0).2.2 qe hqe
  exact ⟨h1, h2⟩

/-- **Factor data: distinct factors are coprime.** -/
lemma fd_coprime {g : Poly K} (hg0 : g ≠ 0) :
    ∀ a ∈ (Fs.factor g).map (·.1), ∀ b ∈ (Fs.factor g).map (·.1), a ≠ b →
      IsCoprime (CPolynomial.toPoly a) (CPolynomial.toPoly b) := by
  intro a ha b hb hab
  obtain ⟨hal, hai⟩ := fd_monic_irr Fs hg0 a ha
  obtain ⟨hbl, hbi⟩ := fd_monic_irr Fs hg0 b hb
  rw [hai.coprime_iff_not_dvd]
  intro hdvd
  have hass : Associated (CPolynomial.toPoly a) (CPolynomial.toPoly b) :=
    hai.associated_of_dvd hbi hdvd
  have hma : (CPolynomial.toPoly a).Monic := by
    rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly, hal]
  have hmb : (CPolynomial.toPoly b).Monic := by
    rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly, hbl]
  exact hab (CPolynomial.toPoly_injective (Polynomial.eq_of_monic_of_associated hma hmb hass))


/-- `sevalQ μ 1 g [a]` reads `g(a)` mod `μ`. -/
lemma fd_ev_sevalQ {μ : Poly K} (hμ : (CPolynomial.toPoly μ).Monic) (g a : Poly K) :
    Risch.GC.K.ev μ (sevalQ μ 1 g [a]).head! =
      (CPolynomial.toPoly g).eval₂ (algebraMap K (Risch.GC.K.Kμ μ)) (Risch.GC.K.ev μ a) := by
  have hx : Risch.GC.K.Approx μ 1 [a] (PowerSeries.C (Risch.GC.K.ev μ a)) := by
    intro k hk
    obtain rfl : k = 0 := by omega
    simp [lget]
  have h := Risch.GC.K.approx_sevalQ hμ le_rfl g hx 0 one_pos
  rw [← Risch.GC.K.head!_eq_lget] at h
  rw [h, PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.aeval_def, Polynomial.hom_eval₂,
    PowerSeries.constantCoeff_C]
  congr 1

lemma fd_nred_zero_iff {μ : Poly K} (hμ : (CPolynomial.toPoly μ).Monic) (a : Poly K) :
    nred μ a = 0 ↔ Risch.GC.K.ev μ a = 0 := by
  rw [cbc_nred_eq_zero_iff hμ, cbc_q_eq_zero, Risch.GC.K.ev_apply, AdjoinRoot.mk_eq_zero]

/-- **Factor data: the factor of `π` under a factor of `μ`.** For a checked ℚ place witness `w`
over `π` and a factor `μk` of `mapP w.μ`, some factor `πj` of `mapP π` has `πj(α) ≡ 0 mod μk`. -/
lemma fd_root {W₀ : Type} [Inhabited W₀] (S₀ : IrrCertSystem ℚ W₀) (C : Curve) (B : OrderBasis)
    (π : PQ) (w : Risch.GC.K.PlaceWK ℚ W₀) (hw : Risch.GC.K.checkPlaceK S₀ C B π w = true) :
    ∀ μk ∈ (Fs.factor (mapP w.μ)).map (·.1), ∃ πj ∈ (Fs.factor (mapP π)).map (·.1),
      nred μk (sevalQ μk 1 πj [mapP w.α]).head! = 0 := by
  intro μk hμk
  have pc := Risch.GC.K.placeCheck_of hw
  have hμirr : Irreducible (CPolynomial.toPoly w.μ) := S₀.sound _ _ pc.μIrr
  have hm : (CPolynomial.toPoly w.μ).Monic := by
    rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly, pc.μlc]
  obtain ⟨hkl, hkirr⟩ := fd_monic_irr Fs (fd_mapP_ne_zero pc.μlc) μk hμk
  have hkm : (CPolynomial.toPoly μk).Monic := by
    rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly, hkl]
  have hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly (mapP w.μ) := by
    rw [fd_prod Fs pc.μlc hμirr]
    exact List.dvd_prod (List.mem_map_of_mem hμk)
  have : Fact (Irreducible (CPolynomial.toPoly μk)) := ⟨hkirr⟩
  -- `π(α) ≡ 0 mod μk`
  have hS := cbc_SR_sevalQ hm hkm hdvd 1 π (cbc_SR_map μk [w.α]) 0
  rw [← Risch.GC.K.head!_eq_lget, ← Risch.GC.K.head!_eq_lget, ← cbc_q_mapP_nred hm hdvd, pc.α_root,
    map_zero, map_zero] at hS
  have h0 : Risch.GC.K.ev μk (sevalQ μk 1 (mapP π) ([w.α].map mapP)).head! = 0 := by
    rw [← fd_nred_zero_iff hkm, cbc_nred_eq_zero_iff hkm]; exact hS
  rw [List.map_cons, List.map_nil, fd_ev_sevalQ hkm,
    fd_prod_pow Fs (fd_lc_mapP pc.πlc) (fd_mapP_ne_zero pc.πlc), ← Polynomial.coe_eval₂RingHom,
    map_list_prod, List.prod_eq_zero_iff, List.map_map, List.mem_map] at h0
  obtain ⟨qe, hqe, h0⟩ := h0
  simp only [Function.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_pow] at h0
  refine ⟨qe.1, List.mem_map_of_mem hqe, ?_⟩
  rw [fd_nred_zero_iff hkm, fd_ev_sevalQ hkm]
  exact pow_eq_zero_iff'.1 h0 |>.1

end FactorData

/-! ## Finite places -/


/-- A finite place of `C` lies over a monic irreducible `π`. -/
lemma b3_exists_pi (C : Curve) [Fact (Irreducible C.toPolyK)] (P : HeightOneSpectrum (OC C)) :
    ∃ π : PQ, π.leadingCoeff = 1 ∧ Irreducible (CPolynomial.toPoly π) ∧
      P.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}) := by
  obtain ⟨π0, hπ0, hmem⟩ := exists_pi_mem P
  have hne : P.asIdeal.under (Polynomial ℚ) ≠ ⊥ := by
    intro h0
    have : π0 ∈ P.asIdeal.under (Polynomial ℚ) := hmem
    rw [h0, Ideal.mem_bot] at this
    exact hπ0 this
  obtain ⟨g, hg, hgp⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot (Ideal.IsPrime.under _ _) hne
  have hg0 : g ≠ 0 := hgp.ne_zero
  set q : Polynomial ℚ := g * Polynomial.C (g.leadingCoeff)⁻¹ with hq
  have hqm : q.Monic := Polynomial.monic_mul_leadingCoeff_inv hg0
  have hqirr : Irreducible q := by
    refine (irreducible_mul_isUnit ?_).2 hgp.irreducible
    exact Polynomial.isUnit_C.2 (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hg0)).isUnit
  have hqmem : q ∈ P.asIdeal.under (Polynomial ℚ) := Ideal.mul_mem_right _ _ hg
  refine ⟨CPolynomial.ringEquiv.symm q, ?_, ?_, ⟨?_⟩⟩
  · rw [CPolynomial.leadingCoeff_toPoly]
    have : CPolynomial.toPoly (CPolynomial.ringEquiv.symm q) = q := by
      rw [← CPolynomial.ringEquiv_apply, RingEquiv.apply_symm_apply]
    rw [this]; exact hqm
  · have : CPolynomial.toPoly (CPolynomial.ringEquiv.symm q) = q := by
      rw [← CPolynomial.ringEquiv_apply, RingEquiv.apply_symm_apply]
    rw [this]; exact hqirr
  · have : CPolynomial.toPoly (CPolynomial.ringEquiv.symm q) = q := by
      rw [← CPolynomial.ringEquiv_apply, RingEquiv.apply_symm_apply]
    rw [this]
    have hmax := PrincipalIdealRing.isMaximal_of_irreducible hqirr
    refine hmax.eq_of_le (Ideal.IsPrime.under _ _).ne_top ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hqmem

/-- A checked ℚ place witness (generic form, on the power basis) naming each finite place. -/
lemma b3_exists_witness (C : Curve) [Fact (Irreducible C.toPolyK)] (h : superM1 C = true)
    (P : HeightOneSpectrum (OC C)) :
    ∃ (π : PQ) (w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert)),
      Risch.GC.K.checkPlaceK Risch.GC.K.irrQZ C (powB C.n) π w = true ∧
      Risch.GC.K.PlaceIs C w P.asIdeal := by
  obtain ⟨π, hπ, hirr, hlo⟩ := b3_exists_pi C P
  obtain ⟨Pf, -, hexp, -, hcomp⟩ := fibreOf_places Risch.AlgC.F2.factorSystemNF C h π hπ hirr
  obtain ⟨i, hi⟩ := hcomp P.asIdeal P.isPrime hlo
  have hcf := checkFibre_fibreOf Risch.AlgC.F2.factorSystemNF C h π hπ hirr
  unfold checkFibre at hcf
  simp only [Bool.and_eq_true, List.all_eq_true] at hcf
  have hwc := (hcf.1.1.1 _ (List.get_mem _ i)).1
  rw [fibreOf_π] at hwc
  refine ⟨π, Risch.GC.K.PlaceW.toK ((fibreOf Risch.AlgC.F2.factorSystemNF C π).places.get i), ?_, ?_⟩
  · rw [← Risch.GC.K.checkPlace_toK]; exact hwc
  · rw [Risch.K0.Wrap.placeIs_iff, hi]
    obtain ⟨ε, h1, h2⟩ := hexp i
    exact ⟨ε, h1, h2⟩




open Classical in
/-- A finite sum over a finite set partitioned by finitely many pieces. -/
lemma b3_sum_partition {X ι M : Type*} [AddCommMonoid M] (A : Set X) (F : Finset ι) (B : ι → Set X)
    (g : X → M) (hfin : A.Finite) (hcov : ∀ x, x ∈ A ↔ ∃ i ∈ F, x ∈ B i)
    (hdisj : ∀ i ∈ F, ∀ j ∈ F, ∀ x, x ∈ B i → x ∈ B j → i = j) :
    (if h : A.Finite then ∑ x ∈ h.toFinset, g x else 0) =
      ∑ i ∈ F, (if h : (B i).Finite then ∑ x ∈ h.toFinset, g x else 0) := by
  have hsub : ∀ i ∈ F, B i ⊆ A := fun i hi x hx => (hcov x).2 ⟨i, hi, hx⟩
  rw [dite_eq_left_of_eq_true (eq_true hfin)]
  have hBi : ∀ i ∈ F, (if h : (B i).Finite then ∑ x ∈ h.toFinset, g x else 0) =
      ∑ x ∈ hfin.toFinset, if x ∈ B i then g x else 0 := by
    intro i hi
    have hf : (B i).Finite := hfin.subset (hsub i hi)
    rw [dite_eq_left_of_eq_true (eq_true hf), ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [Set.Finite.mem_toFinset, Finset.mem_filter]
    exact ⟨fun hx => ⟨hsub i hi hx, hx⟩, fun hx => hx.2⟩
  rw [Finset.sum_congr rfl hBi, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Set.Finite.mem_toFinset, hcov] at hx
  obtain ⟨i, hi, hxi⟩ := hx
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hxi)]
  · intro j hj hji
    exact ite_eq_right_of_eq_false _ _ (eq_false fun hxj => hji (hdisj j hj i hi x hxj hxi))
  · intro hi'; exact absurd hi hi'


section Places

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

lemma b3_eval₂_mapP {L : Type*} [CommRing L] (τ : K →+* L) (a : Poly ℚ) (θ : L) :
    (CPolynomial.toPoly (mapP (K := K) a)).eval₂ τ θ =
      (CPolynomial.toPoly a).eval₂ (τ.comp (Rat.castHom K)) θ := by
  rw [ebc_toPoly_mapP, Polynomial.eval₂_map]

lemma b3_root_factor {L : Type*} [CommRing L] [IsDomain L] (τ : K →+* L) (μs : List (Poly K)) (θ : L)
    (h : ((μs.map CPolynomial.toPoly).prod).eval₂ τ θ = 0) :
    ∃ μk ∈ μs, (CPolynomial.toPoly μk).eval₂ τ θ = 0 := by
  rw [← Polynomial.coe_eval₂RingHom, map_list_prod, List.prod_eq_zero_iff, List.map_map,
    List.mem_map] at h
  obtain ⟨μk, hm, h0⟩ := h
  exact ⟨μk, hm, h0⟩

variable (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]

/-- An infinite place of the base change lies over no finite place (`x` is a pole at it). -/
lemma b3_inr_not_over_inl (w : Risch.GC.K.InfPlace (C.baseChange K)) (v : HeightOneSpectrum (OC C))
    (e : ℕ) : ¬ LiesOver C K (.inr w) (.inl v) e := by
  intro hlo
  have h1 := hlo.2 (xF C)
  rw [bcMap_x, ← Risch.G5.K.vInf_applyK] at h1
  have hl := Risch.G5.K.one_lt_vInf_xFK (C.baseChange K) w
  have hr : Place.val C (.inl v) (xF C) ^ e ≤ 1 := pow_le_one' (val_xF_le_one C v) e
  rw [h1] at hl
  exact absurd hl (not_lt.2 hr)

/-- A finite place of the base change lies over no infinite place. -/
lemma b3_inl_not_over_inr (v : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))) (w : InfPlace C)
    (e : ℕ) : ¬ LiesOver C K (.inl v) (.inr w) e := by
  intro hlo
  have h1 := hlo.2 (xF C)
  rw [bcMap_x] at h1
  have hl : Risch.GC.K.Place.val (C.baseChange K) (.inl v) (xF (C.baseChange K)) ≤ 1 := by
    show v.valuation _ _ ≤ 1
    rw [xF_eq_algebraMapK]
    exact v.valuation_le_one _
  have hr : 1 < Place.val C (.inr w) (xF C) ^ e :=
    one_lt_pow₀ (one_lt_val_xF C w) (by have := hlo.1; omega)
  rw [h1] at hl
  exact absurd hl (not_le.2 hr)

end Places

section Fin

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W]

local notation "WQ" => (IrrCert × Option Risch.NumField.ZCert)

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
/-- **A finite place, the sets** (`b3_fin`'s content; ADR 0058 part B, B5, reads it for M2-S7Kb).
Every place of the base change over a finite place `P` of `C` has index 1, and the points over `P`
(finitely many) are the disjoint union of the points over the places above it. -/
theorem b3_fin_sets (hK : Algebra.IsAlgebraic ℚ K) (S : IrrCertSystem K W) (Fs : FactorSystem K)
    (C : Curve) [Fact (Irreducible C.toPolyK)] (h : superM1 C = true)
    [Fact (Irreducible (C.baseChange K).toPolyK)] (f : PQ) (hf : superF C = some f)
    {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p]) (P : HeightOneSpectrum (OC C)) :
    (∀ Q e, LiesOver C K Q (.inl P) e → e = 1) ∧
      {pt | OverPl (p := p) C f (.inl P) pt}.Finite ∧
      (∀ pt, pt ∈ {pt | OverPl (p := p) C f (.inl P) pt} ↔
        ∃ Q ∈ (finite_liesOver C K (.inl P)).toFinset,
          pt ∈ {pt | Risch.G5.K.OverPlσ (Risch.G5.K.embσ σ) (C.baseChange K) (mapP f) Q pt}) ∧
      (∀ Q₁ ∈ (finite_liesOver C K (.inl P)).toFinset, ∀ Q₂ ∈ (finite_liesOver C K (.inl P)).toFinset,
        ∀ pt, pt ∈ {pt | Risch.G5.K.OverPlσ (Risch.G5.K.embσ σ) (C.baseChange K) (mapP f) Q₁ pt} →
          pt ∈ {pt | Risch.G5.K.OverPlσ (Risch.G5.K.embσ σ) (C.baseChange K) (mapP f) Q₂ pt} →
          Q₁ = Q₂) := by
  obtain ⟨π, w, hw, hP⟩ := b3_exists_witness C h P
  have pc0 := Risch.GC.K.placeCheck_of hw
  have hμirr : Irreducible (CPolynomial.toPoly w.μ) := Risch.GC.K.irrQZ.sound _ _ pc0.μIrr
  set μs := (Fs.factor (mapP (K := K) w.μ)).map (·.1) with hμs
  have hprod : CPolynomial.toPoly (mapP (K := K) w.μ) = (μs.map CPolynomial.toPoly).prod :=
    fd_prod (K := K) Fs pc0.μlc hμirr
  have hmi := fd_monic_irr Fs (fd_mapP_ne_zero (K := K) pc0.μlc)
  have hπmi := fd_monic_irr Fs (fd_mapP_ne_zero (K := K) pc0.πlc)
  have hroot0 := fd_root (K := K) Fs Risch.GC.K.irrQZ C (powB C.n) π w hw
  choose! πj hπjmem hπjroot using hroot0
  have hdvd : ∀ μk ∈ μs, CPolynomial.toPoly μk ∣ CPolynomial.toPoly (mapP (K := K) w.μ) :=
    fun μk hm => hprod ▸ List.dvd_prod (List.mem_map_of_mem hm)
  have hexQ : ∀ μk ∈ μs, ∃ Q : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K)),
      Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (πj μk)) Q.asIdeal ∧
      LiesOver C K (.inl Q) (.inl P) 1 := fun μk hm =>
    lb_exists_place_bc_powB Risch.GC.K.irrQZ S C h π w hw P hP μk (πj μk) (hmi μk hm).1 (hmi μk hm).2
      (hdvd μk hm) (hπmi _ (hπjmem μk hm)).1 (hπmi _ (hπjmem μk hm)).2 (hπjroot μk hm)
  have hne : μs ≠ [] := by
    intro h0
    rw [h0, List.map_nil, List.prod_nil] at hprod
    have h1 := congrArg Polynomial.natDegree hprod
    rw [ebc_toPoly_mapP, Polynomial.natDegree_map, Polynomial.natDegree_one] at h1
    exact (Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hμirr)).ne' h1
  obtain ⟨μ0, hμ0⟩ := List.exists_mem_of_ne_nil μs hne
  have : Nonempty (HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))) := ⟨(hexQ μ0 hμ0).choose⟩
  choose! Q hQpl hQlo using hexQ
  have hcomplete : ∀ (Q' : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))) (e : ℕ),
      LiesOver C K (.inl Q') (.inl P) e → ∃ μk ∈ μs, Q' = Q μk := fun Q' e hlo =>
    lb_place_complete_powB hK Risch.GC.K.irrQZ S C h hf π w hw P hP μs hprod πj
      (fun μk hm => (hmi μk hm).1) (fun μk hm => (hmi μk hm).2)
      (fun μk hm => (hπmi _ (hπjmem μk hm)).1) (fun μk hm => (hπmi _ (hπjmem μk hm)).2)
      hπjroot Q hQpl Q' hlo
  -- (a)
  have hinl : ∀ Q' e, LiesOver C K Q' (.inl P) e → ∃ μk ∈ μs, Q' = .inl (Q μk) := by
    intro Q' e hlo
    rcases Q' with v | v
    · obtain ⟨μk, hm, rfl⟩ := hcomplete v e hlo
      exact ⟨μk, hm, rfl⟩
    · exact absurd hlo (b3_inr_not_over_inl C v P e)
  refine ⟨fun Q' e hlo => ?_, ?_⟩
  · obtain ⟨μk, hm, rfl⟩ := hinl Q' e hlo
    exact (liesOver_unique hlo (hQlo μk hm)).2
  -- (b): the points
  obtain ⟨f0, hf0, hsq⟩ := M1.squarefree_of_superM1 h
  have hff : f0 = f := Option.some.inj (hf0.symm.trans hf)
  subst hff
  obtain ⟨gw, hgw⟩ := lb_goodW_of_squarefree hsq
  obtain ⟨gwK, hgwK⟩ := lb_goodW K gw hgw
  have hfQ : Risch.GC.K.superF C = some f0 := hf
  have hfK := cb_superF_bc K C hf
  have hmax := Risch.K0.Wrap.basisFacts_toK (M1.checkC01_basis (M1.checkC01_mcPow C h))
  have hmaxK := cb_basisFacts_powB K C h
  set τ : K →+* PadicAlgCl p := Risch.G5.K.embσ σ with hτ
  set σ' : ℚ →+* PadicAlgCl p := τ.comp (Rat.castHom K) with hσ'
  have hσa : σ' = Risch.G5.K.embσ (algebraMap ℚ ℚ_[p]) := RingHom.ext_rat _ _
  let mk : PadicAlgCl p → PtK (PadicAlgCl p) := fun θ =>
    some ((CPolynomial.toPoly w.α).eval₂ σ' θ, (CPolynomial.toPoly (lget w.ys 0)).eval₂ σ' θ)
  have hA : ∀ pt, OverPl (p := p) C f0 (.inl P) pt ↔
      ∃ θ, (CPolynomial.toPoly w.μ).eval₂ σ' θ = 0 ∧ pt = mk θ := by
    intro pt
    rw [← Risch.K0.G5C.overPlσ_iff, ← hσa]
    exact Risch.G5.K.overPl_iff_root_ofσ' (S := Risch.GC.K.irrQZ) σ' C f0 hfQ gw hgw (powB C.n)
      (M1.mcPow C) hmax π w pc0 P hP pt
  have hB : ∀ μk ∈ μs, ∀ pt, Risch.G5.K.OverPlσ τ (C.baseChange K) (mapP f0) (.inl (Q μk)) pt ↔
      ∃ θ, (CPolynomial.toPoly μk).eval₂ τ θ = 0 ∧ pt = mk θ := by
    intro μk hm pt
    have hwk := checkPlaceK_bcAt Risch.GC.K.irrQZ S C (powB C.n) π w hw μk (πj μk) (hmi μk hm).1
      (hmi μk hm).2 (hdvd μk hm) (hπmi _ (hπjmem μk hm)).1 (hπmi _ (hπjmem μk hm)).2 (hπjroot μk hm)
    rw [Risch.G5.K.overPl_iff_root_ofσ' (S := S) τ (C.baseChange K) (mapP f0) hfK gwK hgwK
      (OrderBasis.bc (powB C.n)) (MaxCert.bc (M1.mcPow C)) hmaxK (πj μk) (PlaceWK.bcAt S w μk (πj μk))
      (Risch.GC.K.placeCheck_of hwk) (Q μk) (hQpl μk hm) pt]
    show (∃ θ, _ ∧ pt = some ((CPolynomial.toPoly (mapP w.α)).eval₂ τ θ,
      (CPolynomial.toPoly (lget (w.ys.map mapP) 0)).eval₂ τ θ)) ↔ _
    simp only [cbc_lget_map, b3_eval₂_mapP]
    rfl
  have hμroot : ∀ μk ∈ μs, ∀ θ, (CPolynomial.toPoly μk).eval₂ τ θ = 0 →
      (CPolynomial.toPoly w.μ).eval₂ σ' θ = 0 := fun μk hm θ hθ => by
    obtain ⟨g, hg⟩ := hdvd μk hm
    rw [← b3_eval₂_mapP, hg, Polynomial.eval₂_mul, hθ, zero_mul]
  have hFmem : ∀ Q', Q' ∈ (finite_liesOver C K (.inl P)).toFinset ↔ ∃ e, LiesOver C K Q' (.inl P) e :=
    fun Q' => by rw [Set.Finite.mem_toFinset]; rfl
  have hfin : {pt | OverPl (p := p) C f0 (.inl P) pt}.Finite := by
    have hr : {θ : PadicAlgCl p | (CPolynomial.toPoly w.μ).eval₂ σ' θ = 0}.Finite := by
      classical
      refine ((CPolynomial.toPoly w.μ).map σ').roots.toFinset.finite_toSet.subset fun θ hθ => ?_
      simp only [Finset.mem_coe, Multiset.mem_toFinset]
      exact (Polynomial.mem_roots_map hμirr.ne_zero).2 hθ
    refine (hr.image mk).subset fun pt hpt => ?_
    obtain ⟨θ, hθ, rfl⟩ := (hA pt).1 hpt
    exact ⟨θ, hθ, rfl⟩
  refine ⟨hfin, fun pt => ?_, ?_⟩
  · simp only [Set.mem_ofPred_eq]
    constructor
    · intro hpt
      obtain ⟨θ, hθ, rfl⟩ := (hA pt).1 hpt
      have hθK : ((μs.map CPolynomial.toPoly).prod).eval₂ τ θ = 0 := by
        rw [← hprod, b3_eval₂_mapP]; exact hθ
      obtain ⟨μk, hm, hθμ⟩ := b3_root_factor τ μs θ hθK
      exact ⟨.inl (Q μk), (hFmem _).2 ⟨1, hQlo μk hm⟩, (hB μk hm _).2 ⟨θ, hθμ, rfl⟩⟩
    · rintro ⟨Q', hQ', hpt⟩
      obtain ⟨e, hlo⟩ := (hFmem Q').1 hQ'
      obtain ⟨μk, hm, rfl⟩ := hinl Q' e hlo
      obtain ⟨θ, hθ, rfl⟩ := (hB μk hm _).1 hpt
      exact (hA _).2 ⟨θ, hμroot μk hm θ hθ, rfl⟩
  · intro Q₁ hQ₁ Q₂ hQ₂ pt h₁ h₂
    obtain ⟨e₁, hlo₁⟩ := (hFmem Q₁).1 hQ₁
    obtain ⟨e₂, hlo₂⟩ := (hFmem Q₂).1 hQ₂
    obtain ⟨μ₁, hm₁, rfl⟩ := hinl Q₁ e₁ hlo₁
    obtain ⟨μ₂, hm₂, rfl⟩ := hinl Q₂ e₂ hlo₂
    obtain ⟨θ, -, rfl⟩ := (hB μ₁ hm₁ _).1 h₁
    rw [pt_place_unique (C.baseChange K) (mapP f0) hfK gwK hgwK τ (Q μ₁) (Q μ₂) _ _ h₁ h₂]

set_option synthInstance.maxHeartbeats 200000 in
/-- **A finite place.** Every place of the base change over a finite place `P` of `C` has index 1,
and the points over `P` are the disjoint union of the points over the places above it. -/
theorem b3_fin (hK : Algebra.IsAlgebraic ℚ K) (S : IrrCertSystem K W) (Fs : FactorSystem K)
    (C : Curve) [Fact (Irreducible C.toPolyK)] (h : superM1 C = true)
    [Fact (Irreducible (C.baseChange K).toPolyK)] (f : PQ) (hf : superF C = some f)
    {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p]) (P : HeightOneSpectrum (OC C)) :
    (∀ Q e, LiesOver C K Q (.inl P) e → e = 1) ∧
      ptsRed (p := p) C f (.inl P) =
        ∑ Q ∈ (finite_liesOver C K (.inl P)).toFinset,
          Risch.G5.K.ptsRedσ σ (C.baseChange K) (mapP f) Q := by
  obtain ⟨h1, hfin, hcov, hdisj⟩ := b3_fin_sets hK S Fs C h f hf σ P
  refine ⟨h1, ?_⟩
  unfold ptsRed
  simp only [Risch.G5.K.ptsRedσ]
  exact b3_sum_partition _ _ _ _ hfin hcov hdisj

end Fin

section Inf

open Classical in
lemma b3_fsum_congr {X M : Type*} [AddCommMonoid M] {A B : Set X} (hAB : A = B) (g : X → M) :
    (if h : A.Finite then ∑ x ∈ h.toFinset, g x else 0) =
      (if h : B.Finite then ∑ x ∈ h.toFinset, g x else 0) := by
  subst hAB; rfl

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

lemma b3_gcd {C : Curve} (h : superM1 C = true) {f : PQ} (hf : superF C = some f) :
    Nat.gcd C.n f.natDegree = 1 := by
  unfold superM1 inScope5 at h
  rw [hf] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1

set_option synthInstance.maxHeartbeats 200000 in
/-- **The infinite place.** The single infinite place of the base change lies over the single
infinite place of `C`, with index 1 (`v(x) = exp n` at both). -/
theorem b3_inf (hK : Algebra.IsAlgebraic ℚ K) (C : Curve) [Fact (Irreducible C.toPolyK)]
    (h : superM1 C = true) [Fact (Irreducible (C.baseChange K).toPolyK)] (f : PQ)
    (hf : superF C = some f) {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p]) (w0 : InfPlace C) :
    (∀ Q e, LiesOver C K Q (.inr w0) e → e = 1) ∧
      ptsRed (p := p) C f (.inr w0) =
        ∑ Q ∈ (finite_liesOver C K (.inr w0)).toFinset,
          Risch.G5.K.ptsRedσ σ (C.baseChange K) (mapP f) Q := by
  obtain ⟨f0, hf0, hsq⟩ := M1.squarefree_of_superM1 h
  have hff : f0 = f := Option.some.inj (hf0.symm.trans hf)
  subst hff
  obtain ⟨gw, hgw⟩ := lb_goodW_of_squarefree hsq
  obtain ⟨gwK, hgwK⟩ := lb_goodW K gw hgw
  have hfQ : Risch.GC.K.superF C = some f0 := hf
  have hfK := cb_superF_bc K C hf
  have hgcd := b3_gcd h hf
  have hgcdK : Nat.gcd (C.baseChange K).n (mapP (K := K) f0).natDegree = 1 := by
    rw [Risch.AlgC.M2.natDegree_mapRingHom]; exact hgcd
  have hn : 2 ≤ C.n := two_le_n_of_superF hf
  have hvK : ∀ wq : Risch.GC.K.InfPlace (C.baseChange K),
      Risch.GC.K.Place.val (C.baseChange K) (.inr wq) (xF (C.baseChange K)) =
        WithZero.exp (C.n : ℤ) := by
    intro wq
    have hl := Risch.G5.K.log_vInf_xFK (C.baseChange K) (mapP f0) hfK hgcdK gwK hgwK wq
    rw [← Risch.G5.K.vInf_applyK, ← WithZero.exp_log (Risch.G5.K.vInf_xF_ne_zeroK _ wq), hl]
    rfl
  have hvQ : Place.val C (.inr w0) (xF C) = WithZero.exp (C.n : ℤ) := by
    have hl := Risch.G5.K.log_vInf_xFK C f0 hfQ hgcd gw hgw w0
    rw [Risch.G5.vInfK_eq] at hl
    have hne : vInf C w0 (xF C) ≠ 0 := by
      rw [← Risch.G5.vInfK_eq]; exact Risch.G5.K.vInf_xF_ne_zeroK C w0
    rw [← vInf_apply, ← WithZero.exp_log hne, hl]
  have hover : ∀ Q e, LiesOver C K Q (.inr w0) e → (∃ wq, Q = .inr wq) ∧ e = 1 := by
    intro Q e hlo
    rcases Q with v | wq
    · exact absurd hlo (b3_inl_not_over_inr C v w0 e)
    · refine ⟨⟨wq, rfl⟩, ?_⟩
      have h1 := hlo.2 (xF C)
      rw [bcMap_x, hvK, hvQ, ← WithZero.exp_nsmul, WithZero.exp_inj, nsmul_eq_mul] at h1
      have hn0 : (C.n : ℤ) ≠ 0 := by exact_mod_cast (show C.n ≠ 0 by omega)
      have : (e : ℤ) = 1 := by
        have := mul_right_cancel₀ hn0 (h1.symm.trans (one_mul _).symm)
        exact this
      exact_mod_cast this
  refine ⟨fun Q e hlo => (hover Q e hlo).2, ?_⟩
  obtain ⟨wK⟩ := Risch.G5.K.exists_infPlace'K (C.baseChange K)
  have hF : (finite_liesOver C K (.inr w0)).toFinset = {.inr wK} := by
    ext Q
    rw [Set.Finite.mem_toFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨e, hlo⟩
      obtain ⟨⟨wq, rfl⟩, -⟩ := hover Q e hlo
      rw [Risch.G5.K.infPlace_uniqueK (C.baseChange K) (mapP f0) hfK hgcdK gwK hgwK wq wK]
    · rintro rfl
      obtain ⟨P', e, he, hval⟩ := exists_place_over K hK C (bcMap K C) (bcMap_x K C) (bcMap_y K C)
        (.inr wK)
      have hlo : LiesOver C K (.inr wK) P' e := ⟨he, hval⟩
      rcases P' with v | w'
      · exact absurd hlo (b3_inr_not_over_inl C wK v e)
      · rw [Risch.G5.K.infPlace_uniqueK C f0 hfQ hgcd gw hgw w' w0] at hlo
        exact ⟨e, hlo⟩
  rw [hF, Finset.sum_singleton]
  have hs : {pt | OverPl (p := p) C f0 (.inr w0) pt} =
      {pt | Risch.G5.K.OverPlσ (Risch.G5.K.embσ σ) (C.baseChange K) (mapP f0) (.inr wK) pt} := by
    ext pt
    rcases pt with _ | ⟨ξ, η⟩ <;> exact Iff.rfl
  unfold ptsRed Risch.G5.K.ptsRedσ
  exact b3_fsum_congr hs _

end Inf

/-! ## The key identity and B3 -/

section Key

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W]

/-- The reduced curve polynomial of `T`'s base change is `T`'s reduction (`σ` fixes ℚ). -/
lemma b3_redPolyσ_mapP {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p]) (f : PQ) :
    Risch.G5.K.redPolyσ σ (CPolynomial.toPoly (mapP f)) = redPoly (p := p) (CPolynomial.toPoly f) := by
  unfold Risch.G5.K.redPolyσ redPoly Risch.G5.K.toKKσ toKK
  rw [CPolynomial.toPoly_mapRingHom, Polynomial.map_map,
    RingHom.ext_rat ((Risch.G5.K.embσ σ).comp (Rat.castHom K)) (algebraMap ℚ (PadicAlgCl p))]

/-- **The key identity (★★).** The reduction of `divBC D` through `σ` is the reduction of `D`. -/
theorem b3_redDivσ_divBC (hK : Algebra.IsAlgebraic ℚ K) (S : IrrCertSystem K W) (Fs : FactorSystem K)
    (C : Curve) [Fact (Irreducible C.toPolyK)] (h : superM1 C = true)
    [Fact (Irreducible (C.baseChange K).toPolyK)] (f : PQ) (hf : superF C = some f)
    {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p]) (D : Divisor C) :
    Risch.G5.K.redDivσ σ (C.baseChange K) (mapP f) (divBC K C D) = redDiv (p := p) C f D := by
  classical
  have hpl : ∀ P : Place C, (∀ Q e, LiesOver C K Q P e → e = 1) ∧
      ptsRed (p := p) C f P = ∑ Q ∈ (finite_liesOver C K P).toFinset,
        Risch.G5.K.ptsRedσ σ (C.baseChange K) (mapP f) Q := by
    rintro (P | w0)
    · exact b3_fin hK S Fs C h f hf σ P
    · exact b3_inf hK C h f hf σ w0
  set F : Place C → Finset (Risch.GC.K.Place (C.baseChange K)) :=
    fun P => (finite_liesOver C K P).toFinset with hF
  have hFmem : ∀ P Q, Q ∈ F P ↔ ∃ e, LiesOver C K Q P e := fun P Q => by
    rw [hF, Set.Finite.mem_toFinset]; rfl
  have hsub : (divBC K C D).support ⊆ D.support.biUnion F := by
    intro Q hQ
    rw [Finsupp.mem_support_iff, divBC_apply] at hQ
    by_cases hex : ∃ P e, LiesOver C K Q P e
    · obtain ⟨P, e, hlo⟩ := hex
      rw [divBCFun_eq C K D hlo] at hQ
      exact Finset.mem_biUnion.2 ⟨P, Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hQ),
        (hFmem P Q).2 ⟨e, hlo⟩⟩
    · exfalso; apply hQ
      unfold divBCFun
      rw [dite_eq_right_of_eq_false (eq_false hex)]
  have hdisj : (D.support : Set (Place C)).PairwiseDisjoint F := by
    intro P₁ _ P₂ _ hne
    refine Finset.disjoint_left.2 fun Q h₁ h₂ => hne ?_
    obtain ⟨e₁, hlo₁⟩ := (hFmem P₁ Q).1 h₁
    obtain ⟨e₂, hlo₂⟩ := (hFmem P₂ Q).1 h₂
    exact (liesOver_unique hlo₁ hlo₂).1
  unfold Risch.G5.K.redDivσ redDiv
  rw [Finsupp.sum_of_support_subset _ hsub
    (fun v m => m • Risch.G5.K.ptsRedσ σ (C.baseChange K) (mapP f) v) (fun _ _ => zero_smul _ _),
    Finset.sum_biUnion hdisj]
  unfold Finsupp.sum
  refine Finset.sum_congr rfl fun P _ => ?_
  show _ = D P • ptsRed (p := p) C f P
  rw [(hpl P).2, Finset.smul_sum]
  refine Finset.sum_congr rfl fun Q hQ => ?_
  obtain ⟨e, hlo⟩ := (hFmem P Q).1 hQ
  rw [divBC_apply, divBCFun_eq C K D hlo, (hpl P).1 Q e hlo, Nat.cast_one, one_mul]

end Key

/-- **Bridge B3 (new; the reduction equation over `K`).** At a degree-1 prime of `K = NF P` above
`p` (realized by `σ`), ℚ's reduction equation for `N·D` gives the one for `N·divBC D` (both reduce
to the same `𝓀[𝕂]`-points: `𝕂 ⊇ σ(K)`). -/
theorem redEq_baseChange (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    (C : Curve) [Fact (Irreducible C.toPolyK)] (h : superM1 C = true)
    [Fact (Irreducible (C.baseChange (Risch.NumField.NF P)).toPolyK)] (f : PQ)
    (hf : superF C = some f) {p : ℕ} [Fact p.Prime] (σ : Risch.NumField.NF P →+* ℚ_[p])
    (D : Divisor C) (N : ℕ)
    (hred : LinEqK C.n (redPoly (p := p) (CPolynomial.toPoly f)) (N • redDiv (p := p) C f D) 0) :
    LinEqK (C.baseChange (Risch.NumField.NF P)).n
      (Risch.G5.K.redPolyσ σ (CPolynomial.toPoly (CPolynomial.mapRingHom (Rat.castHom _) f)))
      (N • Risch.G5.K.redDivσ σ (C.baseChange (Risch.NumField.NF P))
        (CPolynomial.mapRingHom (Rat.castHom _) f) (divBC (Risch.NumField.NF P) C D)) 0 := by
  have hkey := b3_redDivσ_divBC Risch.NumField.NF.isAlgebraic (W := Unit) (Risch.AlgC.F2.irrCertNF P)
    (Risch.AlgC.F2.factorSystemNF P) C h f hf σ D
  rw [show CPolynomial.mapRingHom (Rat.castHom (Risch.NumField.NF P)) f = mapP f from rfl, hkey,
    b3_redPolyσ_mapP]
  exact hred


end Risch.AlgC.M2
