import Risch.GK.C4.Exist

/-!
# ADR 0065 GK group 3 (over a field `K`): ADR 0065 C4-S1 assembled: the reading exists and `reading/e` is a root of `R_fin`

Ported from `Risch/GC/C4/Root.lean` (ADR 0065 §28.49, route R): only the declarations in the closure of class C's old ℚ run
(`integrateMCc`, removed in ADR 0065 §28.59) and its completeness proof that are specific to `ℚ`, with a constant field `K` for `ℚ`; same bodies and
proofs, the generic twins (`Risch.GC.K`) in place of the ℚ lemmas. The ℚ file is unchanged. Its original description
follows.

* `prec_fibreC2`: the places of `fibreC2` carry more than `e·v_π(dall)` coefficients (amendment F);
* `ev_evalMod`: `evalMod` computes `p(z)` in `K(θ)`;
* **`readFin_root`** (C4-S1 v2: with `V` monic, as `hermC`'s is).
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.C4

open Risch.GC.C4 hiding dvd_of_mem_factorQ ev_evalMod qOf readFin_root_W readFin_value_W

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
open scoped Differential Risch
variable [Differential K] [Fact (∀ c : K, c′ = 0)]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open Polynomial CompPoly Risch.GC.K Risch.GK.GCInt Risch.GC.C2
open Risch.GC hiding BasisFacts IsExpansion Kμ PlaceCheck algebraMap_injective bE checkMaxAt_basis checkMaxAt_of_checkMax eps_algebraMap ev ev_nred ev_pC hk rhoW toPoly_denAll_ne_zero vecL xPS

local notation "tp" => CPolynomial.toPoly

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
/-- `evalMod` is evaluation in `K(θ)`. -/
lemma ev_evalMod {μ : (Poly K)} (hμ : (tp μ).Monic) (p z : (Poly K)) :
    Risch.GC.K.ev μ (evalMod μ p z) = Polynomial.aeval (Risch.GC.K.ev μ z) (tp p) := by
  have key : ∀ (l : List ℕ) (acc : (Poly K)), Risch.GC.K.ev μ (l.foldl (fun acc k => (acc * z + pCK (p.coeff k)) % μ) acc) =
      l.foldl (fun a k => a * Risch.GC.K.ev μ z + algebraMap K _ (p.coeff k)) (Risch.GC.K.ev μ acc) := by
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
      rw [Risch.GC.K.ev_apply, pCK, CPolynomial.C_toPoly, AdjoinRoot.mk_C]
      rfl
  rw [evalMod, ← Risch.GC.nred, Risch.GC.K.ev_nred hμ, key, map_zero, Risch.GC.C4.horner_fold, zero_mul, zero_add,
    Polynomial.aeval_eq_sum_range, ← CPolynomial.natDegree_toPoly]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.smul_def, CPolynomial.coeff_toPoly, mul_comm]

/-- The run's quotient series at a finite place (as in `readFinC`). -/
def qOf (C : Curve K) (B : OrderBasis K) (R : BElt K) (w : (PlaceWK K W)) : List (Poly K) :=
  let N := w.ys.length
  let Qd := R.d * denExcept B C.n C.n
  let T := w.e * Qd.natDegree + N + 1
  let num := (w.elemSeries C B T R.c).1
  let den := sevalQ w.μ T Qd (w.xs T)
  let o := sord w.μ T den
  smul' w.μ T num (sinvT w.μ T (den.drop o))

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
/-- A factor of a factorization system's output divides the input (over K: any `FactorSystem K`, e.g. a
`ClassCBase`'s `fs`, in place of `factorQ`). -/
lemma dvd_of_mem_factorQ (F : Risch.AlgC.FactorSystem K) {g : (Poly K)} (hg : g ≠ 0) {qe : (Poly K) × ℕ}
    (h : qe ∈ F.factor g) : tp qe.1 ∣ tp g := by
  obtain ⟨hex, -, hfac⟩ := F.spec g hg
  have h1 := (hfac qe h).2.2
  rw [← hex, CPolynomial.toPoly_mul]
  refine dvd_mul_of_dvd_right ?_ _
  have : qe.1 ∣ (List.map (fun qe => qe.1 ^ qe.2) (F.factor g)).prod :=
    (dvd_pow_self _ (by omega)).trans (List.dvd_prod (List.mem_map.2 ⟨qe, h, rfl⟩))
  have h2 := map_dvd (CPolynomial.ringEquiv (R := K)) this
  simpa only [CPolynomial.ringEquiv_apply] using h2

/-- **The reading and its value** at a K place witness: it exists, and `ev v = e·A(P)/V′(α)` (`A(P)` the constant term of
`ε(A)`, for every power series `sA` of `ε(A)`). -/
theorem readFin_value_W {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}
    (hB : checkMax C B mc = true) (R : BElt K) (hR : IsCoprime (CPolynomial.toPoly R.d)
      (Polynomial.derivative (CPolynomial.toPoly R.d))) (hVm : (CPolynomial.toPoly R.d).Monic) {π : (Poly K)}
    (hdvd : tp π ∣ tp R.d) {wq : (PlaceWK K W)} [Fact (Irreducible (tp wq.μ))] (pc : PlaceCheck S C B π wq)
    (ε : FF C →+* LaurentSeries (Kμ wq.μ)) (hε' : IsExpansion C wq (RingEquiv.refl _) ε)
    (hεK' : ∀ a : K, ε (algebraMap K (FF C) a) = HahnSeries.C (algebraMap K (Kμ wq.μ) a))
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
  have hμm : (tp wq.μ).Monic := monic_of_lc pc.μlc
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
  have hρ : ∀ a, ε (algebraMap K[X] (FF C) a) = HahnSeries.ofPowerSeries ℤ _ ((rhoW wq) a) :=
    fun a => eps_algebraMap hε' a
  have hint : ∀ z ∈ Risch.GC.K.OC C, ∃ t, ε z = HahnSeries.ofPowerSeries ℤ _ t :=
    fun z hz => Risch.GC.K.exists_ps_of_integral ε _ hρ hz
  have hbO : ∀ j < C.n, bE C B j ∈ Risch.GC.K.OC C := fun j hj => Risch.GK.C3.bE_mem_OC hmaxK hspan ⟨j, hj⟩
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
    have hπi : Irreducible (tp π) := S.sound _ _ pc.πIrr
    have h3 := order_aeval_le_vpi (K := K) (ev wq.μ wq.α) (ev wq.μ wq.c) hc0 wq.e he hπi hαπ dall hdall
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
  haveI : CharZero (Kμ wq.μ) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have hεx' : ε (xF C) = HahnSeries.ofPowerSeries ℤ (Kμ wq.μ) (PowerSeries.C (ev wq.μ wq.α) +
      PowerSeries.C (ev wq.μ wq.c) * PowerSeries.X ^ wq.e) := hεx
  have hval := res_value (L := Kμ wq.μ) ε (ev wq.μ wq.α) (ev wq.μ wq.c) wq.e he hc0 hεx' hεK' R.d hαV hV' R.c sA hsA
  rw [core] at hval
  rw [hsA₀] at hsA
  have := HahnSeries.ofPowerSeries_injective hsA
  subst this
  exact hval

/-- **C4-S1's core, at a K place witness** `wq` with an expansion `ε` over `K(θ)` and C2's precision. -/
theorem readFin_root_W {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}
    (hB : checkMax C B mc = true) (R : BElt K) (hR : IsCoprime (CPolynomial.toPoly R.d)
      (Polynomial.derivative (CPolynomial.toPoly R.d))) (hVm : (CPolynomial.toPoly R.d).Monic) {π : (Poly K)}
    (hdvd : tp π ∣ tp R.d) {wq : (PlaceWK K W)} [Fact (Irreducible (tp wq.μ))] (pc : PlaceCheck S C B π wq)
    (ε : FF C →+* LaurentSeries (Kμ wq.μ)) (hε' : IsExpansion C wq (RingEquiv.refl _) ε)
    (hεK' : ∀ a : K, ε (algebraMap K (FF C) a) = HahnSeries.C (algebraMap K (Kμ wq.μ) a))
    (hprec : wq.e * vpi π (denExcept B C.n C.n) < wq.ys.length) :
    ∃ v, readFinC C B R wq = some v ∧
      evalMod wq.μ (resFinC C.n mc R) (nred wq.μ (pCK (1 / (wq.e : K)) * v)) = 0 := by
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
  have hμm : (tp wq.μ).Monic := monic_of_lc pc.μlc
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
  have hρ : ∀ a, ε (algebraMap K[X] (FF C) a) = HahnSeries.ofPowerSeries ℤ _ ((rhoW wq) a) :=
    fun a => eps_algebraMap hε' a
  have hint : ∀ z ∈ Risch.GC.K.OC C, ∃ t, ε z = HahnSeries.ofPowerSeries ℤ _ t :=
    fun z hz => Risch.GC.K.exists_ps_of_integral ε _ hρ hz
  have hbO : ∀ j < C.n, bE C B j ∈ Risch.GC.K.OC C := fun j hj => Risch.GK.C3.bE_mem_OC hmaxK hspan ⟨j, hj⟩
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
    have hπi : Irreducible (tp π) := S.sound _ _ pc.πIrr
    have h3 := order_aeval_le_vpi (K := K) (ev wq.μ wq.α) (ev wq.μ wq.c) hc0 wq.e he hπi hαπ dall hdall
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
  haveI : CharZero (Kμ wq.μ) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have hεx' : ε (xF C) = HahnSeries.ofPowerSeries ℤ (Kμ wq.μ) (PowerSeries.C (ev wq.μ wq.α) +
      PowerSeries.C (ev wq.μ wq.c) * PowerSeries.X ^ wq.e) := hεx
  have hval := res_value (L := Kμ wq.μ) ε (ev wq.μ wq.α) (ev wq.μ wq.c) wq.e he hc0 hεx' hεK' R.d hαV hV' R.c sA hsA
  rw [core] at hval
  -- `z = v/e` and `z·V′(α) = A(P)`
  set z := nred wq.μ (pCK (1 / (wq.e : K)) * v)
  have hz : ev wq.μ z * Polynomial.aeval (ev wq.μ wq.α) (derivative (tp R.d)) = PowerSeries.constantCoeff sA := by
    have he0 : (wq.e : Kμ wq.μ) ≠ 0 := by exact_mod_cast (show wq.e ≠ 0 by omega)
    rw [ev_nred hμm, map_mul, ev_pC, hval, one_div, map_inv₀, map_natCast]
    field_simp
  -- the eigenvector
  have hdet := det_eigen hmax R.c (ev wq.μ wq.α) ε (xPS wq) hεx hεK' (by simp [xPS, show wq.e ≠ 0 by omega])
    sA hsA s hs
  -- embed `K(θ)` in `K̄`
  obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_root ((tp wq.μ).map (algebraMap K (AlgebraicClosure K)))
    (by rw [Polynomial.degree_map]; exact (Polynomial.degree_pos_of_irreducible hμi).ne')
  have hθ' : (tp wq.μ).eval₂ (Algebra.ofId K (AlgebraicClosure K)) θ = 0 := by
    rw [← Polynomial.eval_map]; exact hθ
  set σ : Kμ wq.μ →ₐ[K] AlgebraicClosure K := AdjoinRoot.liftAlgHom (tp wq.μ) (Algebra.ofId K _) θ hθ'
  set β := σ (ev wq.μ wq.α)
  have hβ : β ∈ ((tp R.d).map (algebraMap K (AlgebraicClosure K))).roots := by
    rw [Polynomial.mem_roots (hVm.map _).ne_zero, Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def,
      Polynomial.aeval_algHom_apply, hαV, map_zero]
  have hσM : ∀ p : K[X], Polynomial.aeval β p = σ (Polynomial.aeval (ev wq.μ wq.α) p) := fun p =>
    Polynomial.aeval_algHom_apply σ _ p
  have hPC : (PC (Ck := AlgebraicClosure K) C.n mc R).eval (σ (ev wq.μ z)) = 0 := by
    rw [PC, Polynomial.eval_multiset_prod]
    refine Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨_, Multiset.mem_map.2 ⟨β, hβ, rfl⟩, ?_⟩)
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    have hmat : (Polynomial.evalRingHom (σ (ev wq.μ z))).mapMatrix (matZ C.n mc R β) =
        (σ : Kμ wq.μ →+* AlgebraicClosure K).mapMatrix (Matrix.of fun i j : Fin C.n =>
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
  have hroot := (resFinC_root_iff (Ck := AlgebraicClosure K) C.n mc R hVs hVm (σ (ev wq.μ z))).2 hPC
  rw [Polynomial.aeval_algHom_apply] at hroot
  have hroot' : Polynomial.aeval (ev wq.μ z) (tp (resFinC C.n mc R)) = 0 :=
    (σ : Kμ wq.μ →+* AlgebraicClosure K).injective (by rw [map_zero]; exact hroot)
  have hev := ev_evalMod hμm (resFinC C.n mc R) z
  exact (Risch.GC.K.ev_nred_eq_zero hμm _).1 (hev.trans hroot')

end Risch.GK.C4
