import Risch.GC.K.LinAlg
import Risch.GC.K.Sep
import Risch.GC.K.Bridge

/-!
# Divisors: the bands against the expansions (ADR 0029, stage G3b)

The `L(D)` check reads the numerator series of an element at a band of positions. Here:

* orders of Laurent series against coefficients (`le_orderTop_iff_coeff`), and through an exact
  denominator (`orderTop_iff_of_mul`);
* an exact `sord` is the true order of an approximated series (`order_eq_of_sord`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [PerfectField K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open Polynomial CompPoly

local notation "ofPS" => HahnSeries.ofPowerSeries ℤ

section Orders

variable {Kc : Type} [Field Kc]

/-- `k ≤ ord x` iff every coefficient below `k` vanishes. -/
lemma le_orderTop_iff_coeff (x : LaurentSeries Kc) (k : ℤ) :
    (k : WithTop ℤ) ≤ x.orderTop ↔ ∀ i < k, x.coeff i = 0 := by
  constructor
  · intro h i hi
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.2 hi) h)
  · intro h
    by_cases hx : x = 0
    · rw [hx, HahnSeries.orderTop_zero]; exact le_top
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx, WithTop.coe_le_coe]
    by_contra hlt
    exact hx (HahnSeries.coeff_order_eq_zero.1 (h _ (not_le.1 hlt)))

/-- The coefficients of `ofPS S` at natural indices. -/
lemma coeff_ofPS_nat (S : PowerSeries Kc) (j : ℕ) : (ofPS Kc S).coeff (j : ℤ) = PowerSeries.coeff j S :=
  HahnSeries.ofPowerSeries_apply_coeff S j

lemma coeff_ofPS_neg (S : PowerSeries Kc) {i : ℤ} (hi : i < 0) : (ofPS Kc S).coeff i = 0 := by
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨j, hj⟩
  have : (j : ℤ) = i := by simpa using hj
  omega

/-- `ord (ofPS Q) = o` for a power series of order `o`. -/
lemma orderTop_ofPS {Q : PowerSeries Kc} {o : ℕ} (hQ : Q.order = o) :
    (ofPS Kc Q).orderTop = ((o : ℤ) : WithTop ℤ) := by
  obtain ⟨hc, hlt⟩ := PowerSeries.order_eq_nat.1 hQ
  have hne : ofPS Kc Q ≠ 0 := by
    intro h; apply hc; rw [← coeff_ofPS_nat, h]; rfl
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne, WithTop.coe_inj]
  apply le_antisymm
  · exact HahnSeries.order_le_of_coeff_ne_zero (by rw [coeff_ofPS_nat]; exact hc)
  · by_contra hlt'
    have hc' : (ofPS Kc Q).coeff (ofPS Kc Q).order ≠ 0 := fun h => hne (HahnSeries.coeff_order_eq_zero.1 h)
    rcases lt_or_ge (HahnSeries.order (ofPS Kc Q)) 0 with hn | hn
    · exact hc' (coeff_ofPS_neg Q hn)
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hn
      rw [hm, coeff_ofPS_nat] at hc'
      exact hc' (hlt m (by omega))

/-- **Orders through an exact denominator.** If `z · Q = S` with `ord Q = o`, then `k ≤ ord z` iff
`S`'s coefficients below `k + o` vanish. -/
lemma orderTop_iff_of_mul {z : LaurentSeries Kc} {Q S : PowerSeries Kc} {o : ℕ} (hQ : Q.order = o)
    (hz : z * ofPS Kc Q = ofPS Kc S) (k : ℤ) :
    (k : WithTop ℤ) ≤ z.orderTop ↔ ∀ j : ℕ, (j : ℤ) < k + o → PowerSeries.coeff j S = 0 := by
  have hord : (ofPS Kc S).orderTop = z.orderTop + ((o : ℤ) : WithTop ℤ) := by
    rw [← hz, HahnSeries.orderTop_mul, orderTop_ofPS hQ]
  have step : (k : WithTop ℤ) ≤ z.orderTop ↔ ((k + o : ℤ) : WithTop ℤ) ≤ (ofPS Kc S).orderTop := by
    rw [hord]
    cases z.orderTop with
    | top => simp
    | coe a => rw [← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe]; omega
  rw [step, le_orderTop_iff_coeff]
  constructor
  · intro h j hj; rw [← coeff_ofPS_nat]; exact h j hj
  · intro h i hi
    rcases lt_or_ge i 0 with hn | hn
    · exact coeff_ofPS_neg S hn
    · lift i to ℕ using hn
      rw [coeff_ofPS_nat]; exact h i hi

end Orders

section Sord

variable {μ : (Poly K)}

/-- An exact `sord` is the true order. -/
lemma order_eq_of_sord (hμ : (CPolynomial.toPoly μ).Monic) {T : ℕ} {s : List (Poly K)}
    {S : PowerSeries (Kμ μ)} (hS : Approx μ T s S) (hT : sord μ T s < T) :
    S.order = (sord μ T s : ℕ) := by
  obtain ⟨h0, h1⟩ := sord_approx (T := T) hμ hS
  refine PowerSeries.order_eq_nat.2 ⟨h1 hT hT, fun i hi => h0 i hi (by omega)⟩

end Sord

/-! ## At one finite place -/

section Place

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] {B : OrderBasis K} {mc : MaxCert K}
  (hmax : BasisFacts C B mc) {w : (PlaceWK K W)} [Fact (Irreducible (CPolynomial.toPoly w.μ))]
  (hμm : (CPolynomial.toPoly w.μ).Monic)
  {ε : FF C →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C w (RingEquiv.refl _) ε)

local notation "ιA" => algebraMap (Polynomial K) (FF C)

/-- The true numerator series of the element with coordinates `u`: `σ(z_u) · ρ(Π den)`. -/
noncomputable def numTrue (u : List (Poly K)) : PowerSeries (Kμ w.μ) :=
  sigmaW hε (zOC hmax u) * rhoW w (CPolynomial.toPoly (denExcept B C.n C.n))

/-- The common denominator's series `ρ(Π den) · ρ(δ)`. -/
noncomputable def qSer (w : (PlaceWK K W)) (δ : (Poly K)) : PowerSeries (Kμ w.μ) :=
  rhoW w (CPolynomial.toPoly (denExcept B C.n C.n)) * rhoW w (CPolynomial.toPoly δ)

/-- **B1.** `ε(v) · ρ(Q) = ofPS (num)` for `v = vecL u / δ`. -/
lemma eps_mul_qSer (u : List (Poly K)) {δ : (Poly K)} (hδ : CPolynomial.toPoly δ ≠ 0) :
    ε (vecL B C u / ιA (CPolynomial.toPoly δ)) * ofPS (Kμ w.μ) (qSer (B := B) (C := C) w δ) =
      ofPS (Kμ w.μ) (numTrue hmax hε u) := by
  have hδ' : ιA (CPolynomial.toPoly δ) ≠ 0 :=
    fun h => hδ (algebraMap_injective C (h.trans (map_zero _).symm))
  rw [qSer, numTrue, map_mul, map_mul, ← eps_algebraMap hε, ← eps_algebraMap hε, ofPS_sigma,
    show (zOC hmax u).1 = vecL B C u from rfl]
  rw [mul_comm (ε (ιA _)) (ε (ιA (CPolynomial.toPoly δ))), ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hδ']

include hμm in
/-- **B2.** The common denominator's order is the one `sord` reads, when exact. -/
lemma order_qSer {T : ℕ} (δ : (Poly K)) (hD : sord w.μ T (sevalQ w.μ T (denExcept B C.n C.n) (w.xs T)) < T)
    (hd : sord w.μ T (sevalQ w.μ T δ (w.xs T)) < T) :
    (qSer (B := B) (C := C) w δ).order =
      ((sord w.μ T (sevalQ w.μ T (denExcept B C.n C.n) (w.xs T)) +
        sord w.μ T (sevalQ w.μ T δ (w.xs T)) : ℕ) : ℕ∞) := by
  rw [qSer, PowerSeries.order_mul]
  simp only [rhoW, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [order_eq_of_sord hμm (approx_sevalQ hμm le_rfl _ (approx_xs w T)) hD,
    order_eq_of_sord hμm (approx_sevalQ hμm le_rfl _ (approx_xs w T)) hd]
  push_cast; rfl

include hμm hε in
/-- The computed numerator approximates the true one below the precision. -/
lemma approx_num (u : List (Poly K)) :
    Approx w.μ w.ys.length (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).1
      (numTrue hmax hε u) := by
  rw [numTrue, sigma_zOC_mul hε hmax u]
  exact (elem_approx (B := B) hε hμm _ (by omega) u).1

include hmax hμm hε in
/-- **B3 (K2).** The numerator vanishing below the band gives `ord v ≥ -m`. -/
lemma ord_of_memFin {δ : (Poly K)} (hδ : CPolynomial.toPoly δ ≠ 0) {m : ℤ} {u : List (Poly K)}
    (h : memFin C B δ w m u = true) :
    ((-m : ℤ) : WithTop ℤ) ≤ (ε (vecL B C u / ιA (CPolynomial.toPoly δ))).orderTop := by
  simp only [memFin, finBand, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq] at h
  obtain ⟨⟨⟨hD, hd⟩, hN⟩, hz⟩ := h
  rw [orderTop_iff_of_mul (order_qSer hμm δ hD hd) (eps_mul_qSer hmax hε u hδ)]
  intro j hj
  have hjN : j < w.ys.length := by omega
  rw [← approx_num hmax hμm hε u j hjN, ← ev_nred hμm, hz j (by omega), map_zero]

/-- The `θ`-coordinates, read with `getD`. -/
lemma resCoords_getD (μ a : (Poly K)) (q : ℕ) :
    (resCoords μ a).getD q 0 = if q < μ.natDegree then (CPolynomial.toPoly (nred μ a)).coeff q else 0 := by
  unfold resCoords
  split_ifs with hq
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hq, Option.map_some,
      Option.getD_some, CPolynomial.coeff_toPoly]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (by simpa using hq)]
    rfl

omit [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] [Fact (Irreducible (CPolynomial.toPoly w.μ))] in
include hμm in
lemma toPoly_nred_zero : CPolynomial.toPoly (nred w.μ 0) = 0 := by
  rw [nred, toPoly_mod_monic hμm, CPolynomial.toPoly_zero, EuclideanDomain.zero_mod]

omit [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] [Fact (Irreducible (CPolynomial.toPoly w.μ))] in
include hμm in
/-- For monic `μ`, the Euclidean remainder is `%ₘ`. -/
lemma toPoly_nred (a : (Poly K)) : CPolynomial.toPoly (nred w.μ a) = CPolynomial.toPoly a %ₘ CPolynomial.toPoly w.μ := by
  rw [nred, toPoly_mod_monic hμm, Polynomial.mod_def, hμm.leadingCoeff, inv_one, Polynomial.C_1, mul_one]

/-- `Σ (p_b mod q) = (Σ p_b) mod q`. -/
lemma sum_modByMonic {Kc : Type*} [Field Kc] {q : Kc[X]} (S : Finset ℕ) (f : ℕ → Kc[X]) :
    (∑ b ∈ S, f b) %ₘ q = ∑ b ∈ S, f b %ₘ q := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, add_modByMonic, ih, Finset.sum_insert ha]

include hmax hμm hε in
/-- **B4 (the band rows).** A combination `Σ c_b v_b` with `ord ≥ -m + e` has every band row zero:
`Σ_b c_b · (coordinate q of the numerator's coefficient at lo + r) = 0`. -/
lemma band_rows_zero {δ : (Poly K)} (hδ : CPolynomial.toPoly δ ≠ 0) {m : ℤ}
    (hok : (finBand C B δ w m []).2.2 = true) (S : Finset ℕ) (c : ℕ → K) (u : ℕ → List (Poly K))
    (hz : ((-m + w.e : ℤ) : WithTop ℤ) ≤
      (ε (∑ b ∈ S, ιA (Polynomial.C (c b)) * (vecL B C (u b) / ιA (CPolynomial.toPoly δ)))).orderTop) :
    ∀ r < w.e, ∀ q, ∑ b ∈ S, c b *
      (resCoords w.μ (iget (finBand C B δ w m (u b)).2.1 ((finBand C B δ w m []).1 + r))).getD q 0 = 0 := by
  simp only [finBand, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hD, hd⟩, hN⟩ := hok
  set T := max (w.M + 1) (w.ys.length + 1)
  set o := sord w.μ T (sevalQ w.μ T (denExcept B C.n C.n) (w.xs T)) + sord w.μ T (sevalQ w.μ T δ (w.xs T))
  -- the combination's numerator
  have hcomb : ε (∑ b ∈ S, ιA (Polynomial.C (c b)) * (vecL B C (u b) / ιA (CPolynomial.toPoly δ))) *
      ofPS (Kμ w.μ) (qSer (B := B) (C := C) w δ) =
      ofPS (Kμ w.μ) (∑ b ∈ S, rhoW w (Polynomial.C (c b)) * numTrue hmax hε (u b)) := by
    rw [map_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, mul_assoc, eps_mul_qSer hmax hε (u b) hδ, eps_algebraMap hε, ← map_mul]
  have hcoef := (orderTop_iff_of_mul (order_qSer hμm δ hD hd) hcomb (-m + w.e)).1 hz
  intro r hr q
  set pos : ℤ := (o : ℤ) - m + r with hposdef
  have hfst : ∀ v, (finBand C B δ w m v).1 = (o : ℤ) - m := fun v => by simp only [finBand]; push_cast; rfl
  have hsnd : ∀ v, (finBand C B δ w m v).2.1 = (w.elemSeries C B T v).1 := fun v => rfl
  simp only [hfst, hsnd, resCoords_getD]
  split_ifs with hq
  swap
  · simp
  by_cases hpos : pos < 0
  · have : ∀ b, iget (w.elemSeries C B T (u b)).1 ((o : ℤ) - m + r) = 0 := fun b => by
      simp only [iget]; rw [if_pos (by rw [← hposdef]; exact hpos)]
    simp [this, toPoly_nred_zero hμm]
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 hpos)
  have hjN : j < w.ys.length := by omega
  have hget : ∀ b, iget (w.elemSeries C B T (u b)).1 ((o : ℤ) - m + r) = lget (w.elemSeries C B T (u b)).1 j :=
    fun b => by simp only [iget]; rw [if_neg (by rw [← hposdef]; exact hpos), ← hposdef, hj]; rfl
  simp only [hget]
  have hsum := hcoef j (by push_cast; omega)
  -- each term: `c_b · mk(X_b)`
  have hterm : ∀ b, PowerSeries.coeff j (rhoW w (Polynomial.C (c b)) * numTrue hmax hε (u b)) =
      AdjoinRoot.mk (CPolynomial.toPoly w.μ)
        (Polynomial.C (c b) * CPolynomial.toPoly (lget (w.elemSeries C B T (u b)).1 j)) := fun b => by
    simp only [rhoW, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C,
      PowerSeries.algebraMap_apply, PowerSeries.coeff_C_mul]
    rw [← approx_num hmax hμm hε (u b) j hjN, ev_apply, map_mul, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]
  rw [map_sum, Finset.sum_congr rfl fun b _ => hterm b, ← map_sum, AdjoinRoot.mk_eq_zero,
    ← modByMonic_eq_zero_iff_dvd hμm, sum_modByMonic] at hsum
  have hcoeff := congrArg (fun p => Polynomial.coeff p q) hsum
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hcoeff
  rw [← hcoeff]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [toPoly_nred hμm, ← smul_eq_C_mul, smul_modByMonic, Polynomial.coeff_smul, smul_eq_mul]

end Place

end Risch.GC.K
