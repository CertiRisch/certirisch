import Risch.GC.C4.Exist

/-!
# ADR 0065 C4-S1 assembled: the reading exists and `reading/e` is a root of `R_fin`

* `prec_fibreC2`: the places of `fibreC2` carry more than `e·v_π(dall)` coefficients (amendment F);
* `ev_evalMod`: `evalMod` computes `p(z)` in `ℚ(θ)`;
* **`readFin_root`** (C4-S1 v2: with `V` monic, as `hermC`'s is).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C4

open Polynomial CompPoly Risch.GC Risch.GCInt Risch.GC.C2

local notation "tp" => CPolynomial.toPoly

/-- The places of `fibreC2` carry more than `e·v_π(dall)` coefficients (`NC = e_max·precK + 3`, ADR 0065 amendment F;
before it `e·deg dall` with `deg` in place of `v_π` (amendment D, G1), and before G1 the exact length with `n`). -/
lemma prec_fibreC2 (C : Curve) (B : OrderBasis) (mc : MaxCert) (π : PQ)
    (w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert)) (hw : w ∈ (fibreC2 F S C B mc π).places) :
    w.e * vpi π (denExcept B C.n C.n) < w.ys.length := by
  unfold fibreC2 at hw
  split at hw
  · simp at hw
  · rename_i u _
    simp only [fibreTr, List.mem_map] at hw
    obtain ⟨wθ, hwθ, rfl⟩ := hw
    have he := fibreP_e_le F S (thetaCurve C.n mc u) π _ wθ hwθ
    have hlen : (placeTr C B mc u wθ (emaxOf F (thetaCurve C.n mc u) π * precK C B mc π + 3)).ys.length =
        emaxOf F (thetaCurve C.n mc u) π * precK C B mc π + 3 := by
      simp only [placeTr, List.length_take]
      rw [min_eq_left]
      simp [ySeriesT, smul']
    rw [hlen]
    show wθ.e * _ < _
    have hk : vpi π (denExcept B C.n C.n) ≤ precK C B mc π :=
      le_trans (Nat.le_add_left _ _) (vpi_le_precK_N C B mc π)
    have : wθ.e * vpi π (denExcept B C.n C.n) ≤ emaxOf F (thetaCurve C.n mc u) π * precK C B mc π :=
      Nat.mul_le_mul he hk
    omega

/-- Horner's rule as a fold. -/
lemma horner_fold {R : Type} [CommRing R] (z : R) (c : ℕ → R) (m : ℕ) (a : R) :
    (List.range m).reverse.foldl (fun a k => a * z + c k) a = a * z ^ m + ∑ k ∈ Finset.range m, c k * z ^ k := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.foldl_cons, ih,
      Finset.sum_range_succ]
    ring

/-- `evalMod` is evaluation in `ℚ(θ)`. -/
lemma ev_evalMod {μ : PQ} (hμ : (tp μ).Monic) (p z : PQ) :
    Risch.GC.K.ev μ (evalMod μ p z) = Polynomial.aeval (Risch.GC.K.ev μ z) (tp p) := by
  have key : ∀ (l : List ℕ) (acc : PQ), Risch.GC.K.ev μ (l.foldl (fun acc k => (acc * z + pC (p.coeff k)) % μ) acc) =
      l.foldl (fun a k => a * Risch.GC.K.ev μ z + algebraMap ℚ _ (p.coeff k)) (Risch.GC.K.ev μ acc) := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons k l ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih]
      congr 1
      rw [← Risch.GC.nred, Risch.GC.K.ev_nred hμ, map_add, map_mul]
      congr 1
      rw [Risch.GC.K.ev_apply, pC, CPolynomial.C_toPoly, AdjoinRoot.mk_C]
      rfl
  rw [evalMod, ← Risch.GC.nred, Risch.GC.K.ev_nred hμ, key, map_zero, horner_fold, zero_mul, zero_add,
    Polynomial.aeval_eq_sum_range, ← CPolynomial.natDegree_toPoly]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.smul_def, CPolynomial.coeff_toPoly, mul_comm]

/-- The run's quotient series at a finite place (as in `readFinC`). -/
def qOf (C : Curve) (B : OrderBasis) (R : BElt) (w : PlaceW) : List PQ :=
  let N := w.ys.length
  let Qd := R.d * denExcept B C.n C.n
  let T := w.e * Qd.natDegree + N + 1
  let num := (w.elemSeries C B T R.c).1
  let den := sevalQ w.μ T Qd (w.xs T)
  let o := sord w.μ T den
  smul' w.μ T num (sinvT w.μ T (den.drop o))

lemma readFinC_eq_q (C : Curve) (B : OrderBasis) (R : BElt) (w : PlaceW) :
    readFinC C B R w = resFinAt C B R w (qOf C B R w) := rfl

lemma dvd_of_mem_factorQ {g : PQ} (hg : g ≠ 0) {qe : PQ × ℕ} (h : qe ∈ Risch.AlgC.factorQ g) : tp qe.1 ∣ tp g := by
  obtain ⟨hex, -, hfac⟩ := Risch.AlgC.factorQ_spec g hg
  have h1 := (hfac qe h).2.2
  rw [← hex, Risch.AlgC.expandF, CPolynomial.toPoly_mul]
  refine dvd_mul_of_dvd_right ?_ _
  have : qe.1 ∣ (List.map (fun qe => qe.1 ^ qe.2) (Risch.AlgC.factorQ g)).prod :=
    (dvd_pow_self _ (by omega)).trans (List.dvd_prod (List.mem_map.2 ⟨qe, h, rfl⟩))
  have h2 := map_dvd (CPolynomial.ringEquiv (R := ℚ)) this
  simpa only [CPolynomial.ringEquiv_apply] using h2

/-- **The reading and its value** at a ℚ place witness: it exists, and `ev v = e·A(P)/V′(α)` (`A(P)` the constant term of
`ε(A)`, for every power series `sA` of `ε(A)`). -/
theorem readFin_value_W {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}
    (hB : checkMax C B mc = true) (R : BElt) (hR : IsCoprime (CPolynomial.toPoly R.d)
      (Polynomial.derivative (CPolynomial.toPoly R.d))) (hVm : (CPolynomial.toPoly R.d).Monic) {π : PQ}
    (hdvd : tp π ∣ tp R.d) {wq : PlaceW} [Fact (Irreducible (tp wq.μ))] (pc : PlaceCheck C B π wq)
    (ε : FF C →+* LaurentSeries (Kμ wq.μ)) (hε' : IsExpansion C wq (RingEquiv.refl _) ε)
    (hεK' : ∀ a : ℚ, ε (algebraMap ℚ (FF C) a) = HahnSeries.C (algebraMap ℚ (Kμ wq.μ) a))
    (hprec : wq.e * vpi π (denExcept B C.n C.n) < wq.ys.length) :
    ∀ sA : PowerSeries (Kμ wq.μ), ε (vecL B C R.c) = HahnSeries.ofPowerSeries ℤ _ sA →
      ∃ v, readFinC C B R wq = some v ∧ ev wq.μ v = (wq.e : Kμ wq.μ) * PowerSeries.constantCoeff sA /
        Polynomial.aeval (ev wq.μ wq.α) (derivative (tp R.d)) := by
  intro sA₀ hsA₀
  classical
  have hmax : BasisFacts C B mc := checkMaxAt_basis (checkMaxAt_of_checkMax hB)
  have hmaxK : Risch.GC.K.BasisFacts C B mc :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  have hspan := Risch.GC.K.span_eq_integralClosure C B mc hB
  have hd : R.d ≠ 0 := by
    intro h0
    rw [h0, CPolynomial.toPoly_zero, Polynomial.derivative_zero] at hR
    exact not_isCoprime_zero_zero hR
  have hμi : Irreducible (tp wq.μ) := Fact.out
  have hμm : (tp wq.μ).Monic := monic_of_checkIrrQZ pc.μIrr
  have hεx : ε (xF C) = HahnSeries.ofPowerSeries ℤ _ (xPS wq) := by
    rw [hε'.1]; ext g; rw [HahnSeries.map_coeff]; rfl
  have he : 1 ≤ wq.e := pc.e_pos
  have hcu : nred wq.μ (wq.c * wq.cinv) = 1 := pc.c_unit
  have hc0 : ev wq.μ wq.c ≠ 0 := by
    intro h0
    have := congrArg (ev wq.μ) hcu
    rw [ev_nred hμm, map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  -- `α` is a root of `π`, hence of `V`
  have hαπ : Polynomial.aeval (ev wq.μ wq.α) (tp π) = 0 := by
    have hαr : nred wq.μ (sevalQ wq.μ 1 π [wq.α]).head! = 0 := pc.α_root
    have hx1 : Risch.GC.K.Approx wq.μ 1 [wq.α] (PowerSeries.C (Risch.GC.K.ev wq.μ wq.α)) := by
      intro k hk; obtain rfl : k = 0 := by omega
      simp [lget]
    have h := Risch.GC.K.approx_sevalQ hμm le_rfl π hx1 0 one_pos
    rw [← Risch.GC.K.head!_eq_lget] at h
    rw [← Risch.GC.K.ev_nred_eq_zero hμm, Risch.GC.K.ev_nred hμm, h, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Risch.AlgC.M4.P6.cc_aeval, PowerSeries.constantCoeff_C] at hαr
    exact hαr
  have hαV : Polynomial.aeval (ev wq.μ wq.α) (tp R.d) = 0 := by
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, map_mul, hαπ, zero_mul]
  have hV' : Polynomial.aeval (ev wq.μ wq.α) (derivative (tp R.d)) ≠ 0 :=
    (show (tp R.d).Separable from hR).aeval_derivative_ne_zero hαV
  -- power series of integral elements
  have hρ : ∀ a, ε (algebraMap ℚ[X] (FF C) a) = HahnSeries.ofPowerSeries ℤ _ ((rhoW wq) a) :=
    fun a => eps_algebraMap hε' a
  have hint : ∀ z ∈ Risch.GC.K.OC C, ∃ t, ε z = HahnSeries.ofPowerSeries ℤ _ t :=
    fun z hz => Risch.GC.K.exists_ps_of_integral ε _ hρ hz
  have hbO : ∀ j < C.n, bE C B j ∈ Risch.GC.K.OC C := fun j hj => Risch.GC.C3.bE_mem_OC hmaxK hspan ⟨j, hj⟩
  have hAO : vecL B C R.c ∈ Risch.GC.K.OC C := by
    refine Subalgebra.sum_mem _ fun j _ => Subalgebra.smul_mem _ (hbO j j.2) _
  obtain ⟨sA, hsA⟩ := hint _ hAO
  have hs : ∀ j, ∃ t, j < C.n → ε (bE C B j) = HahnSeries.ofPowerSeries ℤ _ t := fun j => by
    by_cases hj : j < C.n
    · obtain ⟨t, ht⟩ := hint _ (hbO j hj); exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose s hs using hs
  -- the denominator series and its order
  set dall := denExcept B C.n C.n
  obtain ⟨U, hU, hU0⟩ := aeval_xs_split (tp R.d) (ev wq.μ wq.α) (ev wq.μ wq.c) wq.e he hαV
  have hU0' : PowerSeries.constantCoeff U ≠ 0 := by rw [hU0]; exact mul_ne_zero hc0 hV'
  set D2 : PowerSeries (Kμ wq.μ) := rhoW wq (tp dall)
  have hdall : tp dall ≠ 0 := toPoly_denAll_ne_zero hmax
  have hD2 : D2 ≠ 0 := by
    intro h0
    have := hρ (tp dall)
    rw [show rhoW wq (tp dall) = D2 from rfl, h0, map_zero] at this
    exact hdall ((map_eq_zero_iff _ (algebraMap_injective C)).1 (ε.injective (this.trans (map_zero ε).symm)))
  have hD2o : D2.order.toNat ≤ wq.e * vpi π dall := by
    have hπi : Irreducible (tp π) := Risch.GC.irreducible_of_checkIrrQZ _ _ _ pc.πIrr
    have h3 := order_aeval_le_vpi (K := ℚ) (ev wq.μ wq.α) (ev wq.μ wq.c) hc0 wq.e he hπi hαπ dall hdall
    have hfin : D2.order ≠ ⊤ := by rwa [Ne, PowerSeries.order_eq_top]
    have h4 : D2.order ≤ _ := h3
    rw [← ENat.natCast_toNat hfin] at h4
    have h5 : D2.order.toNat ≤ vpi π dall * wq.e := by exact_mod_cast h4
    rw [Nat.mul_comm]; exact h5
  have hDen : rhoW wq (tp (R.d * dall)) = PowerSeries.X ^ wq.e * (U * D2) := by
    rw [CPolynomial.toPoly_mul, map_mul, ← mul_assoc, ← hU]; rfl
  have hDen0 : rhoW wq (tp (R.d * dall)) ≠ 0 := by
    rw [hDen]; exact mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero) (mul_ne_zero
      (fun h => hU0' (by rw [h, map_zero])) hD2)
  set o' := (rhoW wq (tp (R.d * dall))).order.toNat
  have hoeq : o' = wq.e + D2.order.toNat := by
    have hUo : U.order = 0 := by
      have := (PowerSeries.order_eq_nat (φ := U) (n := 0)).2 ⟨by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply],
        fun i hi => absurd hi (Nat.not_lt_zero _)⟩
      exact_mod_cast this
    have := congrArg PowerSeries.order hDen
    rw [PowerSeries.order_mul, PowerSeries.order_mul, PowerSeries.order_X_pow, hUo, zero_add,
      Risch.GC.C3.ord_ne_top hD2] at this
    simp only [o', this]
    rfl
  have hN : o' < wq.e + wq.ys.length := by
    rw [hoeq]
    omega
  obtain ⟨v, hv⟩ := readFinC_some hmax hd pc hε' o'
    (fun j hj => PowerSeries.coeff_of_lt_order_toNat _ hj) (PowerSeries.coeff_order hDen0) hN
  refine ⟨v, hv, ?_⟩
  -- the value: `ev v = e·A(P)/V′(α)`
  have hv2 : resFinAt C B R wq (qOf C B R wq) = some v := hv
  have core := res_fin_alg hmax hd pc hε' hv2
  haveI : CharZero (Kμ wq.μ) := charZero_of_injective_algebraMap (algebraMap ℚ _).injective
  have hεx' : ε (xF C) = HahnSeries.ofPowerSeries ℤ (Kμ wq.μ) (PowerSeries.C (ev wq.μ wq.α) +
      PowerSeries.C (ev wq.μ wq.c) * PowerSeries.X ^ wq.e) := hεx
  have hval := res_value (L := Kμ wq.μ) ε (ev wq.μ wq.α) (ev wq.μ wq.c) wq.e he hc0 hεx' hεK' R.d hαV hV' R.c sA hsA
  rw [core] at hval
  rw [hsA₀] at hsA
  have := HahnSeries.ofPowerSeries_injective hsA
  subst this
  exact hval

/-- **C4-S1's core, at a ℚ place witness** `wq` with an expansion `ε` over `ℚ(θ)` and C2's precision. -/
theorem readFin_root_W {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}
    (hB : checkMax C B mc = true) (R : BElt) (hR : IsCoprime (CPolynomial.toPoly R.d)
      (Polynomial.derivative (CPolynomial.toPoly R.d))) (hVm : (CPolynomial.toPoly R.d).Monic) {π : PQ}
    (hdvd : tp π ∣ tp R.d) {wq : PlaceW} [Fact (Irreducible (tp wq.μ))] (pc : PlaceCheck C B π wq)
    (ε : FF C →+* LaurentSeries (Kμ wq.μ)) (hε' : IsExpansion C wq (RingEquiv.refl _) ε)
    (hεK' : ∀ a : ℚ, ε (algebraMap ℚ (FF C) a) = HahnSeries.C (algebraMap ℚ (Kμ wq.μ) a))
    (hprec : wq.e * vpi π (denExcept B C.n C.n) < wq.ys.length) :
    ∃ v, readFinC C B R wq = some v ∧
      evalMod wq.μ (resFinC C.n mc R) (nred wq.μ (pC (1 / (wq.e : ℚ)) * v)) = 0 := by
  classical
  have hmax : BasisFacts C B mc := checkMaxAt_basis (checkMaxAt_of_checkMax hB)
  have hmaxK : Risch.GC.K.BasisFacts C B mc :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  have hspan := Risch.GC.K.span_eq_integralClosure C B mc hB
  have hd : R.d ≠ 0 := by
    intro h0
    rw [h0, CPolynomial.toPoly_zero, Polynomial.derivative_zero] at hR
    exact not_isCoprime_zero_zero hR
  have hμi : Irreducible (tp wq.μ) := Fact.out
  have hμm : (tp wq.μ).Monic := monic_of_checkIrrQZ pc.μIrr
  have hεx : ε (xF C) = HahnSeries.ofPowerSeries ℤ _ (xPS wq) := by
    rw [hε'.1]; ext g; rw [HahnSeries.map_coeff]; rfl
  have he : 1 ≤ wq.e := pc.e_pos
  have hcu : nred wq.μ (wq.c * wq.cinv) = 1 := pc.c_unit
  have hc0 : ev wq.μ wq.c ≠ 0 := by
    intro h0
    have := congrArg (ev wq.μ) hcu
    rw [ev_nred hμm, map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  -- `α` is a root of `π`, hence of `V`
  have hαπ : Polynomial.aeval (ev wq.μ wq.α) (tp π) = 0 := by
    have hαr : nred wq.μ (sevalQ wq.μ 1 π [wq.α]).head! = 0 := pc.α_root
    have hx1 : Risch.GC.K.Approx wq.μ 1 [wq.α] (PowerSeries.C (Risch.GC.K.ev wq.μ wq.α)) := by
      intro k hk; obtain rfl : k = 0 := by omega
      simp [lget]
    have h := Risch.GC.K.approx_sevalQ hμm le_rfl π hx1 0 one_pos
    rw [← Risch.GC.K.head!_eq_lget] at h
    rw [← Risch.GC.K.ev_nred_eq_zero hμm, Risch.GC.K.ev_nred hμm, h, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Risch.AlgC.M4.P6.cc_aeval, PowerSeries.constantCoeff_C] at hαr
    exact hαr
  have hαV : Polynomial.aeval (ev wq.μ wq.α) (tp R.d) = 0 := by
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, map_mul, hαπ, zero_mul]
  have hV' : Polynomial.aeval (ev wq.μ wq.α) (derivative (tp R.d)) ≠ 0 :=
    (show (tp R.d).Separable from hR).aeval_derivative_ne_zero hαV
  -- power series of integral elements
  have hρ : ∀ a, ε (algebraMap ℚ[X] (FF C) a) = HahnSeries.ofPowerSeries ℤ _ ((rhoW wq) a) :=
    fun a => eps_algebraMap hε' a
  have hint : ∀ z ∈ Risch.GC.K.OC C, ∃ t, ε z = HahnSeries.ofPowerSeries ℤ _ t :=
    fun z hz => Risch.GC.K.exists_ps_of_integral ε _ hρ hz
  have hbO : ∀ j < C.n, bE C B j ∈ Risch.GC.K.OC C := fun j hj => Risch.GC.C3.bE_mem_OC hmaxK hspan ⟨j, hj⟩
  have hAO : vecL B C R.c ∈ Risch.GC.K.OC C := by
    refine Subalgebra.sum_mem _ fun j _ => Subalgebra.smul_mem _ (hbO j j.2) _
  obtain ⟨sA, hsA⟩ := hint _ hAO
  have hs : ∀ j, ∃ t, j < C.n → ε (bE C B j) = HahnSeries.ofPowerSeries ℤ _ t := fun j => by
    by_cases hj : j < C.n
    · obtain ⟨t, ht⟩ := hint _ (hbO j hj); exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose s hs using hs
  -- the denominator series and its order
  set dall := denExcept B C.n C.n
  obtain ⟨U, hU, hU0⟩ := aeval_xs_split (tp R.d) (ev wq.μ wq.α) (ev wq.μ wq.c) wq.e he hαV
  have hU0' : PowerSeries.constantCoeff U ≠ 0 := by rw [hU0]; exact mul_ne_zero hc0 hV'
  set D2 : PowerSeries (Kμ wq.μ) := rhoW wq (tp dall)
  have hdall : tp dall ≠ 0 := toPoly_denAll_ne_zero hmax
  have hD2 : D2 ≠ 0 := by
    intro h0
    have := hρ (tp dall)
    rw [show rhoW wq (tp dall) = D2 from rfl, h0, map_zero] at this
    exact hdall ((map_eq_zero_iff _ (algebraMap_injective C)).1 (ε.injective (this.trans (map_zero ε).symm)))
  have hD2o : D2.order.toNat ≤ wq.e * vpi π dall := by
    have hπi : Irreducible (tp π) := Risch.GC.irreducible_of_checkIrrQZ _ _ _ pc.πIrr
    have h3 := order_aeval_le_vpi (K := ℚ) (ev wq.μ wq.α) (ev wq.μ wq.c) hc0 wq.e he hπi hαπ dall hdall
    have hfin : D2.order ≠ ⊤ := by rwa [Ne, PowerSeries.order_eq_top]
    have h4 : D2.order ≤ _ := h3
    rw [← ENat.natCast_toNat hfin] at h4
    have h5 : D2.order.toNat ≤ vpi π dall * wq.e := by exact_mod_cast h4
    rw [Nat.mul_comm]; exact h5
  have hDen : rhoW wq (tp (R.d * dall)) = PowerSeries.X ^ wq.e * (U * D2) := by
    rw [CPolynomial.toPoly_mul, map_mul, ← mul_assoc, ← hU]; rfl
  have hDen0 : rhoW wq (tp (R.d * dall)) ≠ 0 := by
    rw [hDen]; exact mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero) (mul_ne_zero
      (fun h => hU0' (by rw [h, map_zero])) hD2)
  set o' := (rhoW wq (tp (R.d * dall))).order.toNat
  have hoeq : o' = wq.e + D2.order.toNat := by
    have hUo : U.order = 0 := by
      have := (PowerSeries.order_eq_nat (φ := U) (n := 0)).2 ⟨by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply],
        fun i hi => absurd hi (Nat.not_lt_zero _)⟩
      exact_mod_cast this
    have := congrArg PowerSeries.order hDen
    rw [PowerSeries.order_mul, PowerSeries.order_mul, PowerSeries.order_X_pow, hUo, zero_add,
      Risch.GC.C3.ord_ne_top hD2] at this
    simp only [o', this]
    rfl
  have hN : o' < wq.e + wq.ys.length := by
    rw [hoeq]
    omega
  obtain ⟨v, hv⟩ := readFinC_some hmax hd pc hε' o'
    (fun j hj => PowerSeries.coeff_of_lt_order_toNat _ hj) (PowerSeries.coeff_order hDen0) hN
  refine ⟨v, hv, ?_⟩
  -- the value: `ev v = e·A(P)/V′(α)`
  have hv2 : resFinAt C B R wq (qOf C B R wq) = some v := hv
  have core := res_fin_alg hmax hd pc hε' hv2
  haveI : CharZero (Kμ wq.μ) := charZero_of_injective_algebraMap (algebraMap ℚ _).injective
  have hεx' : ε (xF C) = HahnSeries.ofPowerSeries ℤ (Kμ wq.μ) (PowerSeries.C (ev wq.μ wq.α) +
      PowerSeries.C (ev wq.μ wq.c) * PowerSeries.X ^ wq.e) := hεx
  have hval := res_value (L := Kμ wq.μ) ε (ev wq.μ wq.α) (ev wq.μ wq.c) wq.e he hc0 hεx' hεK' R.d hαV hV' R.c sA hsA
  rw [core] at hval
  -- `z = v/e` and `z·V′(α) = A(P)`
  set z := nred wq.μ (pC (1 / (wq.e : ℚ)) * v)
  have hz : ev wq.μ z * Polynomial.aeval (ev wq.μ wq.α) (derivative (tp R.d)) = PowerSeries.constantCoeff sA := by
    have he0 : (wq.e : Kμ wq.μ) ≠ 0 := by exact_mod_cast (show wq.e ≠ 0 by omega)
    rw [ev_nred hμm, map_mul, ev_pC, hval, one_div, map_inv₀, map_natCast]
    field_simp
  -- the eigenvector
  have hdet := det_eigen hmax R.c (ev wq.μ wq.α) ε (xPS wq) hεx hεK' (by simp [xPS, show wq.e ≠ 0 by omega])
    sA hsA s hs
  -- embed `ℚ(θ)` in `ℚ̄`
  obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_root ((tp wq.μ).map (algebraMap ℚ (AlgebraicClosure ℚ)))
    (by rw [Polynomial.degree_map]; exact (Polynomial.degree_pos_of_irreducible hμi).ne')
  have hθ' : (tp wq.μ).eval₂ (Algebra.ofId ℚ (AlgebraicClosure ℚ)) θ = 0 := by
    rw [← Polynomial.eval_map]; exact hθ
  set σ : Kμ wq.μ →ₐ[ℚ] AlgebraicClosure ℚ := AdjoinRoot.liftAlgHom (tp wq.μ) (Algebra.ofId ℚ _) θ hθ'
  set β := σ (ev wq.μ wq.α)
  have hβ : β ∈ ((tp R.d).map (algebraMap ℚ (AlgebraicClosure ℚ))).roots := by
    rw [Polynomial.mem_roots (hVm.map _).ne_zero, Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def,
      Polynomial.aeval_algHom_apply, hαV, map_zero]
  have hσM : ∀ p : ℚ[X], Polynomial.aeval β p = σ (Polynomial.aeval (ev wq.μ wq.α) p) := fun p =>
    Polynomial.aeval_algHom_apply σ _ p
  have hPC : (PC (Ck := AlgebraicClosure ℚ) C.n mc R).eval (σ (ev wq.μ z)) = 0 := by
    rw [PC, Polynomial.eval_multiset_prod]
    refine Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨_, Multiset.mem_map.2 ⟨β, hβ, rfl⟩, ?_⟩)
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    have hmat : (Polynomial.evalRingHom (σ (ev wq.μ z))).mapMatrix (matZ C.n mc R β) =
        (σ : Kμ wq.μ →+* AlgebraicClosure ℚ).mapMatrix (Matrix.of fun i j : Fin C.n =>
          (if i = j then PowerSeries.constantCoeff sA else 0) -
            Polynomial.aeval (ev wq.μ wq.α) (tp (mget (multMat mc C.n R.c) i j))) := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, matZ, Matrix.of_apply, Polynomial.coe_evalRingHom,
        eval_sub, eval_C, map_sub, hσM]
      split_ifs
      · rw [eval_mul, eval_C, eval_X, ← hz, map_mul]
        simp only [AlgHom.coe_toRingHom]
        ring
      · simp
    rw [hmat, ← RingHom.map_det, hdet, map_zero]
  have hVs : (tp R.d).Separable := hR
  have hroot := (resFinC_root_iff (Ck := AlgebraicClosure ℚ) C.n mc R hVs hVm (σ (ev wq.μ z))).2 hPC
  rw [Polynomial.aeval_algHom_apply] at hroot
  have hroot' : Polynomial.aeval (ev wq.μ z) (tp (resFinC C.n mc R)) = 0 :=
    (σ : Kμ wq.μ →+* AlgebraicClosure ℚ).injective (by rw [map_zero]; exact hroot)
  have hev := ev_evalMod hμm (resFinC C.n mc R) z
  exact (Risch.GC.K.ev_nred_eq_zero hμm _).1 (hev.trans hroot')

/-- **C4-S1 (v2: `V` monic, as `hermC`'s is) (Trager p. 57; the `e_P` factor).** At every place `w` of C2's fibre over
a factor `π` of `V`, the reading `v` exists and `v/e_w` is a root of `R_fin` (in `ℚ(θ_w)`): the residue is `e_w` times a
root. -/
theorem readFin_root (C : Curve) [Fact (Irreducible C.toPolyK)] (B : OrderBasis) (mc : MaxCert)
    (hB : checkMax C B mc = true) (R : BElt) (hR : IsCoprime (CPolynomial.toPoly R.d)
      (Polynomial.derivative (CPolynomial.toPoly R.d))) (hVm : (CPolynomial.toPoly R.d).Monic) (π : PQ)
    (hπ : π ∈ (Risch.AlgC.factorQ R.d).map (·.1))
    (w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert))
    (hw : w ∈ (fibreC2 F S C B mc π).places) :
    ∃ v, readFinC C B R (ofK w) = some v ∧
      evalMod w.μ (resFinC C.n mc R) (nred w.μ (pC (1 / (w.e : ℚ)) * v)) = 0 := by
  classical
  have hmaxK : Risch.GC.K.BasisFacts C B mc :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  have hspan := Risch.GC.K.span_eq_integralClosure C B mc hB
  have hd : R.d ≠ 0 := by
    intro h0
    rw [h0, CPolynomial.toPoly_zero, Polynomial.derivative_zero] at hR
    exact not_isCoprime_zero_zero hR
  obtain ⟨qe, hqe, rfl⟩ := List.mem_map.1 hπ
  obtain ⟨hlc, hirr, -⟩ := (Risch.AlgC.factorQ_spec _ hd).2.2 qe hqe
  have hdvd := dvd_of_mem_factorQ hd hqe
  set fw := fibreC2 F S C B mc qe.1
  have hfw := checkFibre_fibreC2 F S hB hmaxK hspan qe.1 hlc hirr
  have pc := placeCheck_ofK hfw (fibreC2_π F S C B mc qe.1) hw
  have hμi : Irreducible (tp w.μ) := Risch.GC.irreducible_of_checkIrrQZ _ _ _ pc.μIrr
  haveI : Fact (Irreducible (tp (ofK w).μ)) := ⟨hμi⟩
  have hprec : (ofK w).e * vpi qe.1 (denExcept B C.n C.n) < (ofK w).ys.length :=
    prec_fibreC2 C B mc qe.1 w hw
  obtain ⟨Pf, -, hexp, -, -⟩ := Risch.GC.K.fibre_complete (S := S) C B mc hB fw hfw
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hw
  obtain ⟨ε, hε, -⟩ := hexp i
  have hε' : IsExpansion C (ofK (fw.places.get i)) (RingEquiv.refl _) ε := ⟨hε.1, hε.2.1, hε.2.2.1⟩
  have hεK' : ∀ a : ℚ, ε (algebraMap ℚ (FF C) a) =
      HahnSeries.C (algebraMap ℚ (Kμ (ofK (fw.places.get i)).μ) a) := fun a => by
    have h := hε.2.2.2 a
    simp only [eq_ratCast, RingEquiv.refl_apply] at h ⊢
    exact h
  exact readFin_root_W hB R hR hVm hdvd pc ε hε' hεK' hprec

end Risch.GC.C4
