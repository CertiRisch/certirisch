import Risch.GC.K.Place
import Risch.GC.K.Sep
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.NumberTheory.RamificationInertia.Ramification

/-!
# S7: the place ideal, `e` and `f` (ADR 0025, stage G2b)

For a passing place witness and any `ε` with `IsExpansion`:
* `π(α) = 0` (`ev2_pi`), and `π(x(t))` has `t`-order exactly `e`, since `π′(α) ≠ 0` (`π` is
  irreducible over `K`, hence separable): `ρ(π) = π′(α)·c·tᵉ + O(t^{2e})`;
* `P` is maximal, lies over `(π)`, has the valuation of `ε` (the uniformizer), ramification index
  `e`, and residue field `O/P ≅ K(θ)` (the residue generator), so `f = deg μ / deg π`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [PerfectField K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open CompPoly Polynomial

section Pi

variable {w : (PlaceWK K W)}

/-- Evaluation of `K[x]` at `α ∈ K(θ)`. -/
noncomputable def ev2 (w : (PlaceWK K W)) (p : K[X]) : Kμ w.μ :=
  p.eval₂ (algebraMap K (Kμ w.μ)) (ev w.μ w.α)

/-- Evaluation at a constant series, along any `K → Kc⟦t⟧`, is the constant of `ev2`. -/
lemma eval₂_C_eq (p : K[X]) :
    Polynomial.eval₂ (algebraMap K (PowerSeries (Kμ w.μ))) (PowerSeries.C (ev w.μ w.α)) p =
      PowerSeries.C (ev2 w p) := by
  rw [ev2, Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun a => PowerSeries.algebraMap_apply

/-- `aeval` at a constant series is the constant of `ev2`. -/
lemma aeval_C_eq (p : K[X]) :
    Polynomial.aeval (PowerSeries.C (ev w.μ w.α)) p = PowerSeries.C (ev2 w p) := by
  rw [Polynomial.aeval_def]; exact eval₂_C_eq p

lemma constantCoeff_xPS (he : 1 ≤ w.e) : PowerSeries.constantCoeff (xPS w) = ev w.μ w.α := by
  rw [xPS, map_add, map_mul, map_pow, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_C,
    PowerSeries.constantCoeff_X, zero_pow (by omega), mul_zero, add_zero]

/-- The constant coefficient of `ρ(p)` is `p(α)`. -/
lemma constantCoeff_rhoW (he : 1 ≤ w.e) (p : K[X]) :
    PowerSeries.constantCoeff (rhoW w p) = ev2 w p := by
  rw [rhoW, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_def, Polynomial.hom_eval₂,
    constantCoeff_xPS he, ev2]
  congr 1

lemma head!_eq_lget (l : List (Poly K)) : l.head! = lget l 0 := by cases l <;> rfl

/-- **`π(α) = 0`** from the check's conjunct. -/
lemma ev2_pi {π : (Poly K)} (hμ : (CPolynomial.toPoly w.μ).Monic)
    (hα : nred w.μ (sevalQ w.μ 1 π [w.α]).head! = 0) : ev2 w (CPolynomial.toPoly π) = 0 := by
  have hx : Approx w.μ 1 [w.α] (PowerSeries.C (ev w.μ w.α)) := by
    intro k hk
    obtain rfl : k = 0 := by omega
    simp [lget]
  have h := approx_sevalQ hμ le_rfl π hx 0 one_pos
  rw [aeval_C_eq, PowerSeries.coeff_zero_C, ← head!_eq_lget, ← ev_nred hμ, hα, map_zero] at h
  exact h.symm

/-- `π′(α) ≠ 0`: `π` is irreducible over `K`, hence separable. -/
lemma ev2_derivative_ne [Nontrivial (Kμ w.μ)] {π : (Poly K)} (hirr : Irreducible (CPolynomial.toPoly π))
    (h0 : ev2 w (CPolynomial.toPoly π) = 0) : ev2 w (derivative (CPolynomial.toPoly π)) ≠ 0 := by
  obtain ⟨a, b, hab⟩ := PerfectField.separable_of_irreducible hirr
  have := congrArg (ev2 w) hab
  simp only [ev2, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one] at this
  rw [show Polynomial.eval₂ (algebraMap K (Kμ w.μ)) (ev w.μ w.α) (CPolynomial.toPoly π) = 0 from h0,
    mul_zero, zero_add] at this
  intro hd
  rw [show Polynomial.eval₂ (algebraMap K (Kμ w.μ)) (ev w.μ w.α) (derivative (CPolynomial.toPoly π)) = 0
    from hd, mul_zero] at this
  exact zero_ne_one this

/-- **`π(x(t))` has `t`-order exactly `e`:** `tᵏ ∣ ρ(π) ↔ k ≤ e`. -/
lemma X_pow_dvd_rhoW_pi_iff {π : (Poly K)} [Fact (Irreducible (CPolynomial.toPoly w.μ))]
    (hirr : Irreducible (CPolynomial.toPoly π)) (he : 1 ≤ w.e) (hc : ev w.μ w.c ≠ 0)
    (h0 : ev2 w (CPolynomial.toPoly π) = 0) (k : ℕ) :
    PowerSeries.X ^ k ∣ rhoW w (CPolynomial.toPoly π) ↔ k ≤ w.e := by
  set f := (CPolynomial.toPoly π).map (algebraMap K (PowerSeries (Kμ w.μ)))
  set y : PowerSeries (Kμ w.μ) := PowerSeries.C (ev w.μ w.c) * PowerSeries.X ^ w.e
  obtain ⟨q, hq⟩ := Polynomial.binomExpansion f (PowerSeries.C (ev w.μ w.α)) y
  have hrho : rhoW w (CPolynomial.toPoly π) = Polynomial.eval (PowerSeries.C (ev w.μ w.α) + y) f := by
    rw [Polynomial.eval_map, rhoW, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_def]
    congr 1
  have h1 : Polynomial.eval (PowerSeries.C (ev w.μ w.α)) f = 0 := by
    rw [Polynomial.eval_map, eval₂_C_eq, h0, map_zero]
  have h2 : Polynomial.eval (PowerSeries.C (ev w.μ w.α)) (derivative f) =
      PowerSeries.C (ev2 w (derivative (CPolynomial.toPoly π))) := by
    rw [Polynomial.derivative_map, Polynomial.eval_map, eval₂_C_eq]
  rw [hrho, hq, h1, h2, zero_add]
  set d := ev2 w (derivative (CPolynomial.toPoly π))
  have hd := ev2_derivative_ne hirr h0
  have hcoeff : ∀ j, PowerSeries.coeff j (PowerSeries.C d * y + q * y ^ 2) =
      (if j = w.e then d * ev w.μ w.c else 0) + PowerSeries.coeff j (q * y ^ 2) := by
    intro j
    rw [map_add, show PowerSeries.C d * y = PowerSeries.C (d * ev w.μ w.c) * PowerSeries.X ^ w.e by
      rw [map_mul]; ring, PowerSeries.coeff_C_mul_X_pow]
  have hq2 : ∀ j < 2 * w.e, PowerSeries.coeff j (q * y ^ 2) = 0 := by
    intro j hj
    rw [show q * y ^ 2 = PowerSeries.X ^ (2 * w.e) * (q * PowerSeries.C (ev w.μ w.c) ^ 2) by ring,
      PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  rw [PowerSeries.X_pow_dvd_iff]
  constructor
  · intro hk
    by_contra hlt
    have := hk w.e (by omega)
    rw [hcoeff, if_pos rfl, hq2 _ (by omega), add_zero] at this
    exact mul_ne_zero hd hc this
  · intro hk j hj
    rw [hcoeff, if_neg (by omega), hq2 _ (by omega), add_zero]

end Pi

/-! ## The place ideal of a passing witness -/

section Facts

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] {B : OrderBasis K} {mc : MaxCert K} {π : (Poly K)}
  {w : (PlaceWK K W)} [Fact (Irreducible (CPolynomial.toPoly w.μ))]
  {ε : FF C →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C w (RingEquiv.refl _) ε)
  (hmax : BasisFacts C B mc) (h : checkPlaceK S C B π w = true)

instance instTorsionFreeOC : Module.IsTorsionFree K[X] (OC C) :=
  Module.isTorsionFree_iff_algebraMap_injective.2 (algebraMap_OC_injective C)

variable (S) in
/-- The conjuncts of `checkPlace` that S7 uses. -/
structure PlaceCheck (C : Curve K) (B : OrderBasis K) (π : (Poly K)) (w : (PlaceWK K W)) : Prop where
  πlc : π.leadingCoeff = 1
  μlc : w.μ.leadingCoeff = 1
  πIrr : S.check π w.πIrr = true
  μIrr : S.check w.μ w.μIrr = true
  e_pos : 1 ≤ w.e
  α_root : nred w.μ (sevalQ w.μ 1 π [w.α]).head! = 0
  c_unit : nred w.μ (w.c * w.cinv) = 1
  unif : sord w.μ (max (w.M + 1) (w.ys.length + 1))
      (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) w.unif).2 + 1 < w.ys.length ∧
    sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) w.unif).1 =
      sord w.μ (max (w.M + 1) (w.ys.length + 1))
        (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) w.unif).2 + 1
  resgen : (sord w.μ (max (w.M + 1) (w.ys.length + 1))
      (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) w.resgen).2 < w.ys.length ∧
      sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) w.resgen).1 ≥
        sord w.μ (max (w.M + 1) (w.ys.length + 1))
          (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) w.resgen).2) ∧
    nred w.μ (lget (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) w.resgen).1
        (sord w.μ (max (w.M + 1) (w.ys.length + 1))
          (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) w.resgen).2) -
      pXK * lget (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) w.resgen).2
        (sord w.μ (max (w.M + 1) (w.ys.length + 1))
          (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) w.resgen).2)) = 0

omit [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] [Fact (Irreducible (CPolynomial.toPoly w.μ))] in
lemma placeCheck_of (h : checkPlaceK S C B π w = true) : PlaceCheck S C B π w := by
  simp only [checkPlaceK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hπl, hμl⟩, hπ⟩, hμ⟩, he⟩, hα⟩, hc⟩, _⟩, _⟩, hu⟩, hr⟩ := h
  exact ⟨hπl, hμl, hπ, hμ, he, hα, hc, hu, hr⟩

omit [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] in
lemma ev_c_ne (hμm : (CPolynomial.toPoly w.μ).Monic) (hc : nred w.μ (w.c * w.cinv) = 1) :
    ev w.μ w.c ≠ 0 := by
  intro h0
  have := congrArg (ev w.μ) hc
  rw [ev_nred hμm, map_mul, h0, zero_mul, map_one] at this
  exact zero_ne_one this

variable (pc : PlaceCheck S C B π w)

include pc in
lemma X_pow_dvd_rho_pi (k : ℕ) : PowerSeries.X ^ k ∣ rhoW w (CPolynomial.toPoly π) ↔ k ≤ w.e :=
  X_pow_dvd_rhoW_pi_iff (S.sound _ _ pc.πIrr) pc.e_pos
    (ev_c_ne (monic_of_lc pc.μlc) pc.c_unit) (ev2_pi (monic_of_lc pc.μlc) pc.α_root) k

include pc in
lemma placeW_isMaximal : (placeW hε).IsMaximal :=
  placeIdeal_isMaximal ε (rhoW w) (eps_algebraMap hε) (S.sound _ _ pc.πIrr).ne_zero
    (by rw [← pow_one PowerSeries.X]; exact (X_pow_dvd_rho_pi pc 1).2 pc.e_pos)

lemma mem_placeW_pow_iff [(placeW hε).IsMaximal] (u : OC C) (hu1 : PowerSeries.X ∣ sigmaW hε u)
    (hu2 : ¬ PowerSeries.X ^ 2 ∣ sigmaW hε u) (z : OC C) (k : ℕ) :
    z ∈ placeW hε ^ k ↔ PowerSeries.X ^ k ∣ sigmaW hε z := by
  constructor
  · intro hz
    have := placeIdeal_pow_le ε (rhoW w) (eps_algebraMap hε) k hz
    rwa [Ideal.mem_comap, Ideal.mem_span_singleton] at this
  · intro hz
    exact comap_le_placeIdeal_pow ε (rhoW w) (eps_algebraMap hε) u hu1 hu2 k
      (by rw [Ideal.mem_comap, Ideal.mem_span_singleton]; exact hz)

include pc hmax in
lemma unif_facts : PowerSeries.X ∣ sigmaW hε (zOC hmax w.unif) ∧
    ¬ PowerSeries.X ^ 2 ∣ sigmaW hε (zOC hmax w.unif) :=
  uniformizer_order hε hmax (monic_of_lc pc.μlc) (T := max (w.M + 1) (w.ys.length + 1))
    (by omega) w.unif pc.unif.1 pc.unif.2

include pc in
lemma placeW_liesOver : (placeW hε).LiesOver (Ideal.span {CPolynomial.toPoly π}) := by
  have := placeW_isMaximal hε pc
  refine ⟨(PrincipalIdealRing.isMaximal_of_irreducible (S.sound _ _ pc.πIrr)).eq_of_le
    (Ideal.comap_ne_top _ (Ideal.IsMaximal.ne_top inferInstance)) ?_⟩
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, mem_placeIdeal_iff,
    sigma_algebraMap, constantCoeff_rhoW pc.e_pos, ev2_pi (monic_of_lc pc.μlc) pc.α_root]

include pc hmax in
lemma placeW_ramificationIdx : (placeW hε).ramificationIdx K[X] = w.e := by
  have := placeW_isMaximal hε pc
  have := placeW_liesOver hε pc
  have hirr := S.sound _ _ pc.πIrr
  have hne : Ideal.span {CPolynomial.toPoly π} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hirr.ne_zero
  obtain ⟨hu1, hu2⟩ := unif_facts hε hmax pc
  have key : ∀ k, Ideal.map (algebraMap K[X] (OC C)) (Ideal.span {CPolynomial.toPoly π}) ≤ placeW hε ^ k ↔
      k ≤ w.e := by
    intro k
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem,
      mem_placeW_pow_iff hε _ hu1 hu2, sigma_algebraMap, X_pow_dvd_rho_pi pc]
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx _ _ hne]
  exact Ideal.ramificationIdx'_spec ((key _).2 le_rfl) (fun h => by have := (key _).1 h; omega)

/-- The residue map `O → K(θ)`, `z ↦ σ(z)(0)`. -/
noncomputable abbrev resW : OC C →+* Kμ w.μ := PowerSeries.constantCoeff.comp (sigmaW hε)

lemma ker_resW : RingHom.ker (resW hε) = placeW hε := by
  ext z; rw [RingHom.mem_ker, mem_placeIdeal_iff]; rfl

include pc in
/-- The residue map is `K`-linear on constants (from ADR 0057 amendment B, through `ε`). -/
lemma resW_C (a : K) : resW hε (algebraMap K[X] (OC C) (Polynomial.C a)) = algebraMap K (Kμ w.μ) a := by
  rw [RingHom.comp_apply, sigma_algebraMap, constantCoeff_rhoW pc.e_pos, ev2, Polynomial.eval₂_C]

include pc hmax in
lemma resW_surjective : Function.Surjective (resW hε) := by
  intro k
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective k
  have hr : resW hε (zOC hmax w.resgen) = AdjoinRoot.root (CPolynomial.toPoly w.μ) :=
    resgen_value hε hmax (monic_of_lc pc.μlc) (T := max (w.M + 1) (w.ys.length + 1)) (by omega)
      w.resgen pc.resgen.1.1 pc.resgen.2
  refine ⟨Polynomial.eval₂ ((algebraMap K[X] (OC C)).comp Polynomial.C) (zOC hmax w.resgen) p, ?_⟩
  rw [Polynomial.hom_eval₂, hr, ← AdjoinRoot.aeval_eq, Polynomial.aeval_def]
  congr 1
  exact RingHom.ext fun a => resW_C hε pc a

include pc hmax in
lemma placeW_inertiaDeg [(placeW hε).IsMaximal] [(placeW hε).LiesOver (Ideal.span {CPolynomial.toPoly π})] :
    (placeW hε).inertiaDeg K[X] = w.μ.natDegree / π.natDegree := by
  have hirr := S.sound _ _ pc.πIrr
  haveI hπmax : (Ideal.span {CPolynomial.toPoly π}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hirr
  rw [Ideal.inertiaDeg_eq_of_isMaximal (Ideal.span {CPolynomial.toPoly π}) (placeW hε)]
  letI : Field (K[X] ⧸ Ideal.span {CPolynomial.toPoly π}) := Ideal.Quotient.field _
  have hπ0 : resW hε (algebraMap K[X] (OC C) (CPolynomial.toPoly π)) = 0 := by
    rw [RingHom.comp_apply, sigma_algebraMap, constantCoeff_rhoW pc.e_pos,
      ev2_pi (monic_of_lc pc.μlc) pc.α_root]
  let ρb : (K[X] ⧸ Ideal.span {CPolynomial.toPoly π}) →+* Kμ w.μ :=
    Ideal.Quotient.lift _ ((resW hε).comp (algebraMap K[X] (OC C))) (fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [RingHom.comp_apply, map_mul, map_mul, hπ0, mul_zero])
  letI : Algebra (K[X] ⧸ Ideal.span {CPolynomial.toPoly π}) (Kμ w.μ) := ρb.toAlgebra
  let eL : (OC C ⧸ placeW hε) ≃+* Kμ w.μ :=
    (Ideal.quotEquivOfEq (ker_resW hε).symm).trans
      (RingHom.quotientKerEquivOfSurjective (resW_surjective hε hmax pc))
  let eA : (OC C ⧸ placeW hε) ≃ₐ[K[X] ⧸ Ideal.span {CPolynomial.toPoly π}] Kμ w.μ :=
    AlgEquiv.ofRingEquiv (f := eL) (fun x => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [Ideal.Quotient.algebraMap_mk_of_liesOver]
      rfl)
  rw [eA.toLinearEquiv.finrank_eq]
  haveI : IsScalarTower K (K[X] ⧸ Ideal.span {CPolynomial.toPoly π}) (Kμ w.μ) :=
    IsScalarTower.of_algebraMap_eq fun x => (resW_C hε pc x).symm
  have htower := Module.finrank_mul_finrank K (K[X] ⧸ Ideal.span {CPolynomial.toPoly π}) (Kμ w.μ)
  have hF : Module.finrank K (K[X] ⧸ Ideal.span {CPolynomial.toPoly π}) = π.natDegree := by
    rw [CPolynomial.natDegree_toPoly]
    have := (AdjoinRoot.powerBasis hirr.ne_zero).finrank
    rw [AdjoinRoot.powerBasis_dim] at this
    exact this
  have hK : Module.finrank K (Kμ w.μ) = w.μ.natDegree := by
    rw [CPolynomial.natDegree_toPoly]
    have := (AdjoinRoot.powerBasis (S.sound _ _ pc.μIrr).ne_zero).finrank
    rw [AdjoinRoot.powerBasis_dim] at this
    convert this
  rw [hF, hK] at htower
  have hpos : 0 < π.natDegree := by
    rw [CPolynomial.natDegree_toPoly]; exact Polynomial.natDegree_pos_iff_degree_pos.2
      (Polynomial.degree_pos_of_irreducible hirr)
  exact (Nat.div_eq_of_eq_mul_left hpos (by rw [← htower, mul_comm])).symm

end Facts



/-! ## S7 -/

section S7

lemma checkMaxAt_of_checkMax {C : Curve K} {B : OrderBasis K} {mc : MaxCert K} (hB : checkMax C B mc = true) :
    checkMaxAt C B mc = true := by
  simp only [checkMax, Bool.and_eq_true] at hB; exact hB.1.1

/-- S7's conclusions for a basis with (c0)–(c1)'s facts only (S9 uses it at `t`; ADR 0054 on the
closed-form bases). -/
theorem place_ideal_of_basis {C : Curve K} [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] (B : OrderBasis K)
    (mc : MaxCert K) (hmax : BasisFacts C B mc) (π : (Poly K)) (w : (PlaceWK K W))
    (h : checkPlaceK S C B π w = true) :
    ∃ (ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ))) (P : Ideal (OC C)),
      IsExpansion C w (RingEquiv.refl _) ε ∧ IsPlaceValuation C ε P ∧ P.IsMaximal ∧
      P.LiesOver (Ideal.span {CPolynomial.toPoly π}) ∧
      P.ramificationIdx (Polynomial K) = w.e ∧
      P.inertiaDeg (Polynomial K) = w.μ.natDegree / π.natDegree := by
  have pc := placeCheck_of h
  haveI : Fact (Irreducible (CPolynomial.toPoly w.μ)) := ⟨S.sound _ _ pc.μIrr⟩
  obtain ⟨ε, hε⟩ := exists_expansion S C B π w h
  haveI := placeW_isMaximal hε pc
  haveI := placeW_liesOver hε pc
  obtain ⟨hu1, hu2⟩ := unif_facts hε hmax pc
  exact ⟨ε, placeW hε, hε, isPlaceValuation_of_uniformizer _ _ _ (zOC hmax w.unif) hu1 hu2,
    inferInstance, inferInstance, placeW_ramificationIdx hε hmax pc, placeW_inertiaDeg hε hmax pc⟩

theorem place_ideal_of_checkMaxAt {C : Curve K} [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] (B : OrderBasis K)
    (mc : MaxCert K) (hmax : checkMaxAt C B mc = true) (π : (Poly K)) (w : (PlaceWK K W))
    (h : checkPlaceK S C B π w = true) :
    ∃ (ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ))) (P : Ideal (OC C)),
      IsExpansion C w (RingEquiv.refl _) ε ∧ IsPlaceValuation C ε P ∧ P.IsMaximal ∧
      P.LiesOver (Ideal.span {CPolynomial.toPoly π}) ∧
      P.ramificationIdx (Polynomial K) = w.e ∧
      P.inertiaDeg (Polynomial K) = w.μ.natDegree / π.natDegree :=
  place_ideal_of_basis B mc (checkMaxAt_basis hmax) π w h

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]

variable (S) in
/-- **S7 (G2).** With a maximal basis, a passing place witness gives the expansion `ε` (S6's
coefficients) and a maximal ideal `P` of `O` over `(π)` whose valuation is `ord_t ∘ ε`, with
ramification index `e` and inertia degree `deg μ / deg π`. (v2: no divisibility hypothesis, and
`π`'s irreducibility is certified by the place check, review H-1.) -/
theorem place_ideal (B : OrderBasis K) (mc : MaxCert K) (hB : checkMax C B mc = true) (π : (Poly K))
    (w : (PlaceWK K W)) (h : checkPlaceK S C B π w = true) :
    ∃ (ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ))) (P : Ideal (OC C)),
      IsExpansion C w (RingEquiv.refl _) ε ∧ IsPlaceValuation C ε P ∧ P.IsMaximal ∧
      P.LiesOver (Ideal.span {CPolynomial.toPoly π}) ∧
      P.ramificationIdx (Polynomial K) = w.e ∧
      P.inertiaDeg (Polynomial K) = w.μ.natDegree / π.natDegree := by
  exact place_ideal_of_basis B mc (checkMaxAt_basis (checkMaxAt_of_checkMax hB)) π w h

end S7

end Risch.GC.K
