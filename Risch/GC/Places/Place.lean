import Risch.GC.Places.Elem

/-!
# A passing place witness and its place (ADR 0025 S7, stage G2b)

For a place witness `w` that passes `checkPlace`, a basis `B` that passes `checkMaxAt`, and any `ε`
with `IsExpansion C w (RingEquiv.refl _) ε` (S6):
* `ε` sends `ℚ[x]` into `K⟦t⟧` by `ρ = aeval (x(t))` (`eps_algebraMap`), so `σ : O → K⟦t⟧` and
  `P = σ⁻¹(t)` exist (`Valuation.lean`);
* the element with coordinates `u` satisfies `σ(z_u) · ρ(D) = Σᵢ ρ(numᵢ) Yⁱ` with `Y = σ(y)`
  (`sigma_zOC_mul`), which the checker's series approximate (`Elem.lean`);
* hence the uniformizer has order exactly 1, the residue generator has value `θ`, and `π(x(t))`
  has order exactly `e` (`π` is separable).
-/

namespace Risch.GC

open CompPoly Polynomial

/-! ## Power series facts -/

section PS

variable {K : Type} [Field K]

/-- If `a·b = c`, the constant coefficient of `a` times `b`'s coefficient at its order `o` is `c`'s
coefficient at `o`. -/
lemma constantCoeff_mul_coeff {a b c : PowerSeries K} (h : a * b = c) {o : ℕ}
    (hb : ∀ j < o, PowerSeries.coeff j b = 0) :
    PowerSeries.constantCoeff a * PowerSeries.coeff o b = PowerSeries.coeff o c := by
  rw [← h, PowerSeries.coeff_mul, Finset.sum_eq_single (0, o)]
  · rw [PowerSeries.coeff_zero_eq_constantCoeff]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    have : j < o := by
      rcases Nat.eq_zero_or_pos i with hi | hi
      · subst hi; simp at hij; exact absurd (by simp [hij]) hne
      · omega
    rw [hb j this, mul_zero]
  · intro h0; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp)) h0

/-- If `a·b = c` with `b` of order `o` and `c` of order `o + 1`, then `a` has order exactly 1. -/
lemma order_one_of_mul {a b c : PowerSeries K} (h : a * b = c) {o : ℕ}
    (hb0 : ∀ j < o, PowerSeries.coeff j b = 0) (hbo : PowerSeries.coeff o b ≠ 0)
    (hc0 : ∀ j < o + 1, PowerSeries.coeff j c = 0) (hco : PowerSeries.coeff (o + 1) c ≠ 0) :
    PowerSeries.X ∣ a ∧ ¬ PowerSeries.X ^ 2 ∣ a := by
  have hb : b.order = o := PowerSeries.order_eq_nat.2 ⟨hbo, hb0⟩
  have hc : c.order = (o + 1 : ℕ) := PowerSeries.order_eq_nat.2 ⟨hco, hc0⟩
  rw [← h, PowerSeries.order_mul, hb] at hc
  have ha : a.order = 1 := by
    cases ha : a.order with
    | top =>
      rw [ha] at hc
      exfalso
      exact ENat.natCast_ne_top (o + 1) (by rw [Nat.cast_succ]; exact hc.symm)
    | coe m =>
      rw [ha] at hc
      have : m + o = o + 1 := by exact_mod_cast hc
      rw [show m = 1 by omega]; rfl
  obtain ⟨h1, h0⟩ := PowerSeries.order_eq_nat.1 (show a.order = (1 : ℕ) from ha)
  refine ⟨PowerSeries.X_dvd_iff.2 (by simpa using h0 0 one_pos), fun h2 => h1 ?_⟩
  exact PowerSeries.X_pow_dvd_iff.1 h2 1 (by norm_num)

end PS

/-! ## The place of a passing witness -/

section Place

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {w : PlaceW}


/-- `ρ = aeval (x(t)) : ℚ[x] → K⟦t⟧`. -/
noncomputable def rhoW (w : PlaceW) : ℚ[X] →+* PowerSeries (Kμ w.μ) :=
  (Polynomial.aeval (xPS w)).toRingHom

lemma xSeries_eq (w : PlaceW) : w.xSeries = HahnSeries.ofPowerSeries ℤ _ (xPS w) := rfl

lemma eps_xF {ε : FF C →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C w (RingEquiv.refl _) ε) :
    ε (xF C) = HahnSeries.ofPowerSeries ℤ _ (xPS w) := by
  rw [hε.1, xSeries_eq]
  ext g
  rw [HahnSeries.map_coeff]
  rfl

lemma eps_algebraMap {ε : FF C →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C w (RingEquiv.refl _) ε)
    (a : ℚ[X]) : ε (algebraMap ℚ[X] (FF C) a) = HahnSeries.ofPowerSeries ℤ _ (rhoW w a) := by
  have := Polynomial.ringHom_ext (f := ε.comp (algebraMap ℚ[X] (FF C)))
    (g := (HahnSeries.ofPowerSeries ℤ (Kμ w.μ)).comp (rhoW w))
    (fun b => RingHom.congr_fun (Subsingleton.elim
      ((ε.comp (algebraMap ℚ[X] (FF C))).comp Polynomial.C)
      (((HahnSeries.ofPowerSeries ℤ (Kμ w.μ)).comp (rhoW w)).comp Polynomial.C)) b)
    (by
      simp only [RingHom.comp_apply, rhoW, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
      rw [← eps_xF hε, xF, IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) (FF C),
        RatFunc.algebraMap_X])
  exact RingHom.congr_fun this a

end Place

/-! ## Elements of `O` -/

section Elements

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

lemma isIntegral_yF : IsIntegral ℚ[X] (yF C) := ⟨C.toPoly, toPoly_monic C, eval₂_curve_yF C⟩

/-- `y` as an element of `O`. -/
noncomputable def yOC : OC C := ⟨yF C, isIntegral_yF C⟩

variable {C} {B : OrderBasis} {mc : MaxCert}

lemma ord_fg (hmax : checkMaxAt C B mc = true) : (ord hmax).toSubmodule.FG :=
  Submodule.fg_span (Set.finite_range _)

/-- The element with coordinates `u` (in the basis `B`), in `O`. -/
noncomputable def zOC (hmax : checkMaxAt C B mc = true) (u : List PQ) : OC C :=
  ⟨vecL B C u, IsIntegral.of_mem_of_fg (ord hmax) (ord_fg hmax) _ (vecL_mem hmax u)⟩

lemma length_ladd (u v : List PQ) : (ladd u v).length = max u.length v.length := by simp [ladd]

lemma length_numPolyL (hmax : checkMaxAt C B mc = true) (u : List PQ) :
    (numPolyL B C.n u).length ≤ C.n := by
  have hlen := (checkMaxAt_order hmax).len
  have : ∀ m ≤ C.n, ((List.range m).foldl (fun acc j =>
      ladd acc (lscale (lget u j * denExcept B C.n j) (B.num.getD j []))) []).length ≤ C.n := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, length_ladd]
      refine max_le (ih (by omega)) ?_
      simpa [lscale] using hlen m (by omega)
  exact this C.n le_rfl

end Elements

section PlaceSigma

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert} {w : PlaceW}
  [Fact (Irreducible (CPolynomial.toPoly w.μ))]
  {ε : FF C →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C w (RingEquiv.refl _) ε)

/-- `σ` for the expansion. -/
noncomputable abbrev sigmaW : OC C →+* PowerSeries (Kμ w.μ) := sigma ε (rhoW w) (eps_algebraMap hε)

/-- The place ideal for the expansion. -/
noncomputable abbrev placeW : Ideal (OC C) := placeIdeal ε (rhoW w) (eps_algebraMap hε)

/-- `y`'s first `N` coefficients are the witnessed ones. -/
lemma coeff_sigma_yOC (k : ℕ) (hk : k < w.ys.length) :
    PowerSeries.coeff k (sigmaW hε (yOC C)) = ev w.μ (lget w.ys k) := by
  have h1 := hε.2.1 k hk
  rw [show yF C = (yOC C).1 from rfl, ← ofPS_sigma ε (rhoW w) (eps_algebraMap hε),
    HahnSeries.ofPowerSeries_apply_coeff] at h1
  exact h1

/-- **The element identity:** `σ(z_u) · ρ(D) = Σᵢ ρ(numᵢ) · σ(y)ⁱ`. -/
lemma sigma_zOC_mul (hmax : checkMaxAt C B mc = true) (u : List PQ) :
    sigmaW hε (zOC hmax u) * rhoW w (CPolynomial.toPoly (denExcept B C.n C.n)) =
      ∑ i ∈ Finset.range C.n, rhoW w (CPolynomial.toPoly (lget (numPolyL B C.n u) i)) *
        sigmaW hε (yOC C) ^ i := by
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  rw [map_mul, ofPS_sigma, ← eps_algebraMap hε, ← map_mul, show (zOC hmax u).1 = vecL B C u from rfl,
    vecL_mul_den hmax, yval_eq_sum C _ C.n (length_numPolyL hmax u), map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow, eps_algebraMap hε, ofPS_sigma]
  rfl

end PlaceSigma

section Conjuncts

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert} {w : PlaceW}
  [Fact (Irreducible (CPolynomial.toPoly w.μ))]
  {ε : FF C →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C w (RingEquiv.refl _) ε)
  (hmax : checkMaxAt C B mc = true) (hμm : (CPolynomial.toPoly w.μ).Monic)

include hμm in
/-- The numerator and denominator series of an element, against the checker's. -/
lemma elem_approx (T : ℕ) (hT : w.ys.length ≤ T) (u : List PQ) :
    Approx w.μ w.ys.length (w.elemSeries C B T u).1 (∑ i ∈ Finset.range C.n,
      rhoW w (CPolynomial.toPoly (lget (numPolyL B C.n u) i)) * sigmaW hε (yOC C) ^ i) ∧
    Approx w.μ T (w.elemSeries C B T u).2 (rhoW w (CPolynomial.toPoly (denExcept B C.n C.n))) :=
  ⟨approx_elem_num hμm hT (fun k hk => (coeff_sigma_yOC hε k hk).symm) u, approx_elem_den hμm T u⟩

include hmax hμm in
/-- **The uniformizer conjunct:** `σ(z_u)` has order exactly 1. -/
lemma uniformizer_order {T : ℕ} (hT : w.ys.length ≤ T) (u : List PQ)
    (h1 : sord w.μ T (w.elemSeries C B T u).2 + 1 < w.ys.length)
    (h2 : sord w.μ T (w.elemSeries C B T u).1 = sord w.μ T (w.elemSeries C B T u).2 + 1) :
    PowerSeries.X ∣ sigmaW hε (zOC hmax u) ∧ ¬ PowerSeries.X ^ 2 ∣ sigmaW hε (zOC hmax u) := by
  obtain ⟨hn, hd⟩ := elem_approx (B := B) hε hμm T hT u
  set o := sord w.μ T (w.elemSeries C B T u).2
  obtain ⟨hd0, hdo⟩ := sord_approx (T := T) hμm hd
  obtain ⟨hn0, hno⟩ := sord_approx (T := T) hμm hn
  refine order_one_of_mul (sigma_zOC_mul hε hmax u) (o := o)
    (fun j hj => hd0 j hj (by omega)) (hdo (by omega) (by omega))
    (fun j hj => hn0 j (by omega) (by omega)) ?_
  rw [← h2]; exact hno (by omega) (by omega)

include hmax hμm in
/-- **The residue-generator conjunct:** `σ(z_u)` has value `θ` at `t = 0`. -/
lemma resgen_value {T : ℕ} (hT : w.ys.length ≤ T) (u : List PQ)
    (h1 : sord w.μ T (w.elemSeries C B T u).2 < w.ys.length)
    (h3 : nred w.μ (lget (w.elemSeries C B T u).1 (sord w.μ T (w.elemSeries C B T u).2) -
      pX * lget (w.elemSeries C B T u).2 (sord w.μ T (w.elemSeries C B T u).2)) = 0) :
    PowerSeries.constantCoeff (sigmaW hε (zOC hmax u)) = AdjoinRoot.root (CPolynomial.toPoly w.μ) := by
  obtain ⟨hn, hd⟩ := elem_approx (B := B) hε hμm T hT u
  set o := sord w.μ T (w.elemSeries C B T u).2
  obtain ⟨hd0, hdo⟩ := sord_approx (T := T) hμm hd
  have hdo' := hdo (by omega) (by omega)
  have key := constantCoeff_mul_coeff (sigma_zOC_mul hε hmax u) (o := o) (fun j hj => hd0 j hj (by omega))
  have hval : ev w.μ (lget (w.elemSeries C B T u).1 o) =
      AdjoinRoot.root (CPolynomial.toPoly w.μ) * ev w.μ (lget (w.elemSeries C B T u).2 o) := by
    have := congrArg (ev w.μ) h3
    rw [ev_nred hμm, map_sub, map_mul, map_zero, sub_eq_zero] at this
    rw [this, ev_apply, pX, CPolynomial.X_toPoly, AdjoinRoot.mk_X]
  rw [hn o h1, hd o (by omega)] at hval
  rw [hval] at key
  exact mul_right_cancel₀ hdo' key

include hmax hμm in
/-- **A separator at its own place:** numerator order above the denominator's puts `z_u` in `P`. -/
lemma sep_mem {T : ℕ} (hT : w.ys.length ≤ T) (u : List PQ)
    (h1 : sord w.μ T (w.elemSeries C B T u).2 + 1 < w.ys.length)
    (h2 : sord w.μ T (w.elemSeries C B T u).1 > sord w.μ T (w.elemSeries C B T u).2) :
    zOC hmax u ∈ placeW hε := by
  obtain ⟨hn, hd⟩ := elem_approx (B := B) hε hμm T hT u
  set o := sord w.μ T (w.elemSeries C B T u).2
  obtain ⟨hd0, hdo⟩ := sord_approx (T := T) hμm hd
  obtain ⟨hn0, -⟩ := sord_approx (T := T) hμm hn
  have key := constantCoeff_mul_coeff (sigma_zOC_mul hε hmax u) (o := o) (fun j hj => hd0 j hj (by omega))
  rw [hn0 o h2 (by omega)] at key
  rw [mem_placeIdeal_iff]
  exact (mul_eq_zero.1 key).resolve_right (hdo (by omega) (by omega))

include hmax hμm in
/-- **A separator at the other place:** equal orders make `z_u` a unit there, so not in `P`. -/
lemma sep_not_mem {T : ℕ} (hT : w.ys.length ≤ T) (u : List PQ)
    (h1 : sord w.μ T (w.elemSeries C B T u).2 < w.ys.length)
    (h2 : sord w.μ T (w.elemSeries C B T u).1 = sord w.μ T (w.elemSeries C B T u).2) :
    zOC hmax u ∉ placeW hε := by
  obtain ⟨hn, hd⟩ := elem_approx (B := B) hε hμm T hT u
  set o := sord w.μ T (w.elemSeries C B T u).2
  obtain ⟨hd0, -⟩ := sord_approx (T := T) hμm hd
  obtain ⟨-, hno⟩ := sord_approx (T := T) hμm hn
  have key := constantCoeff_mul_coeff (sigma_zOC_mul hε hmax u) (o := o) (fun j hj => hd0 j hj (by omega))
  have hne := hno (by omega) (by omega)
  rw [h2] at hne
  rw [mem_placeIdeal_iff]
  intro h0
  rw [h0, zero_mul] at key
  exact hne key.symm

end Conjuncts

end Risch.GC
