import Risch.AlgC.M1.Place

/-!
# ADR 0054 stage M1c: an unramified place passes `checkPlace` on the power basis

`unramW C T π μ A B rg` (residue field `ℚ[z]/(μ)`, `x = A + t`, `y(0) = B`) passes
`checkPlace C (powB n) π` when `μ` and `π` are monic irreducible, `π(A) = 0 ≠ π′(A)`,
`Bⁿ = T(A) ≠ 0`, and `rg`'s element has value `θ` (`checkPlace_unramW`).
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.G5 Polynomial

local notation "tp" => CPolynomial.toPoly

variable {μ : PQ}

lemma serOf_congr {s s' : List PQ} (h : ∀ j, ev μ (lget s j) = ev μ (lget s' j)) : serOf μ s = serOf μ s' := by
  ext j; rw [serOf, serOf, PowerSeries.coeff_mk, PowerSeries.coeff_mk, h]

/-- `rootSer`'s values in `Kμ μ` depend only on those of `G`. -/
lemma ev_rootSer_congr (hμ : (tp μ).Monic) (n : ℕ) (s0 : PQ) {G G' : ℕ → PQ} :
    ∀ K, (∀ k < K, ev μ (G k) = ev μ (G' k)) →
      ∀ j, ev μ (lget (rootSer μ n s0 G K) j) = ev μ (lget (rootSer μ n s0 G' K) j) := by
  intro K
  induction K with
  | zero => intro _ j; simp [rootSer, lget]
  | succ K ih =>
    intro h j
    have ih' := ih fun k hk => h k (by omega)
    rcases lt_trichotomy j K with hj | rfl | hj
    · simp only [rootSer, lget]
      rw [List.getD_append _ _ _ _ (by rw [length_rootSer]; exact hj),
        List.getD_append _ _ _ _ (by rw [length_rootSer]; exact hj)]
      exact ih' j
    · simp only [rootSer, lget]
      rw [List.getD_append_right _ _ _ _ (by rw [length_rootSer]),
        List.getD_append_right _ _ _ _ (by rw [length_rootSer]), length_rootSer, length_rootSer, Nat.sub_self]
      simp only [List.getD_cons_zero]
      split_ifs
      · rfl
      · rw [ev_nred hμ, ev_nred hμ, map_mul, map_mul, map_sub, map_sub, ev_powK hμ, ev_powK hμ,
          serOf_congr ih', h j (by omega)]
    · rw [lget_eq_zero (by rw [length_rootSer]; omega), lget_eq_zero (by rw [length_rootSer]; omega)]

/-- The input series `A + c·tᵉ`. -/
lemma approx_taylorList (A c : PQ) (e L : ℕ) :
    Approx μ L ((List.range L).map fun k => (if k = 0 then A else 0) + (if k = e then c else 0))
      (PowerSeries.C (ev μ A) + PowerSeries.C (ev μ c) * PowerSeries.X ^ e) := by
  intro k hk
  rw [lget_map_range _ hk, map_add, map_add, PowerSeries.coeff_C, PowerSeries.coeff_C_mul_X_pow]
  split_ifs <;> simp

lemma ev_taylorT (hμ : (tp μ).Monic) (T A c : PQ) (e L : ℕ) {k : ℕ} (hk : k < L) :
    ev μ (lget (taylorT μ T A c e L) k) = PowerSeries.coeff k (Polynomial.aeval
      (PowerSeries.C (ev μ A) + PowerSeries.C (ev μ c) * PowerSeries.X ^ e) (tp T)) :=
  approx_sevalQ hμ le_rfl T (approx_taylorList A c e L) k hk

lemma aeval_C_PS (a : Kμ μ) (p : ℚ[X]) :
    Polynomial.aeval (PowerSeries.C a) p = PowerSeries.C (Polynomial.aeval a p) := by
  have hq : ∀ q : ℚ, algebraMap ℚ (PowerSeries (Kμ μ)) q = PowerSeries.C (AdjoinRoot.of (tp μ) q) :=
    fun q => RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ (PowerSeries (Kμ μ)))
      ((PowerSeries.C : Kμ μ →+* PowerSeries (Kμ μ)).comp (AdjoinRoot.of (tp μ)))) q
  induction p using Polynomial.induction_on with
  | C q => simp [Polynomial.aeval_C, hq]
  | add p q hp hq' => simp [hp, hq']
  | monomial k q _ => simp [map_mul, map_pow, hq]

/-- **`π(α) = 0`** in the residue field, as `checkPlace` reads it. -/
lemma nred_alpha (hμm : (tp μ).Monic) (π A : PQ) (hA : Polynomial.aeval (ev μ A) (tp π) = 0) :
    nred μ (sevalQ μ 1 π [A % μ]).head! = 0 := by
  have hx : Approx μ 1 [A % μ] (PowerSeries.C (ev μ A)) := by
    intro k hk
    obtain rfl : k = 0 := by omega
    simp [lget, ev_mod hμm]
  have h := approx_sevalQ hμm le_rfl π hx 0 one_pos
  rw [aeval_C_PS, PowerSeries.coeff_zero_C, hA, ← head!_eq_lget] at h
  rw [← ev_nred_eq_zero hμm, ev_nred hμm, h]

/-- `p(a + t)` as a power series is the Taylor polynomial of `p` at `a`. -/
lemma aeval_C_add_X (a : Kμ μ) (p : ℚ[X]) :
    Polynomial.aeval (PowerSeries.C a + PowerSeries.X) p =
      ((Polynomial.taylor a (p.map (algebraMap ℚ (Kμ μ)))) : PowerSeries (Kμ μ)) := by
  have hq : ∀ q : ℚ, algebraMap ℚ (PowerSeries (Kμ μ)) q = PowerSeries.C (algebraMap ℚ (Kμ μ) q) :=
    fun q => RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ (PowerSeries (Kμ μ)))
      ((PowerSeries.C : Kμ μ →+* PowerSeries (Kμ μ)).comp (algebraMap ℚ (Kμ μ)))) q
  rw [Polynomial.taylor_apply]
  induction p using Polynomial.induction_on with
  | C q => simp [hq]
  | add p q hp hq' => simp [hp, hq', Polynomial.add_comp]
  | monomial k q _ =>
    simp [hq, Polynomial.mul_comp, map_mul, map_pow, add_comm]

lemma coeff_zero_aeval_C_add_X (a : Kμ μ) (p : ℚ[X]) :
    PowerSeries.coeff 0 (Polynomial.aeval (PowerSeries.C a + PowerSeries.X) p) = Polynomial.aeval a p := by
  rw [aeval_C_add_X, Polynomial.coeff_coe, Polynomial.taylor_coeff_zero, Polynomial.eval_map,
    ← Polynomial.aeval_def]

lemma coeff_one_aeval_C_add_X (a : Kμ μ) (p : ℚ[X]) :
    PowerSeries.coeff 1 (Polynomial.aeval (PowerSeries.C a + PowerSeries.X) p) =
      Polynomial.aeval a (Polynomial.derivative p) := by
  rw [aeval_C_add_X, Polynomial.coeff_coe, Polynomial.taylor_coeff_one, Polynomial.derivative_map,
    Polynomial.eval_map, ← Polynomial.aeval_def]

lemma checkIrrQZ_zcert {π : PQ} (hπ : π.leadingCoeff = 1) (hirr : Irreducible (tp π)) (c : IrrCert) :
    checkIrrQZ π c (some (zcertOf π)) = true := by
  simp [checkIrrQZ, Risch.AlgC.zcertOf_complete π hπ hirr]

lemma monic_of_lc {π : PQ} (hπ : π.leadingCoeff = 1) : (tp π).Monic := by
  rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly]; exact hπ

/-- **An unramified place passes `checkPlace`** on the power basis. -/
theorem checkPlace_unramWN {C : Curve} {T : PQ} (hT : superF C = some T) (π μ A B : PQ) (rg : List PQ)
    (N : ℕ) (hN : 2 ≤ N)
    (hπ : π.leadingCoeff = 1) (hπirr : Irreducible (tp π))
    (hμ : μ.leadingCoeff = 1) (hμirr : Irreducible (tp μ))
    (hA : Polynomial.aeval (ev μ A) (tp π) = 0)
    (hA' : Polynomial.aeval (ev μ A) (Polynomial.derivative (tp π)) ≠ 0)
    (hB : ev μ B ^ C.n = Polynomial.aeval (ev μ A) (tp T)) (hB0 : ev μ B ≠ 0)
    (hrg : ∑ k ∈ Finset.range C.n, Polynomial.aeval (ev μ A) (tp (lget rg k)) * ev μ B ^ k = ev μ pX) :
    checkPlace C (powB C.n) π (unramW C T π μ A B rg N) = true := by
  classical
  have hμm := monic_of_lc hμ
  have hdeg : 0 < (tp μ).natDegree := hμirr.natDegree_pos
  have : Fact (Irreducible (tp μ)) := ⟨hμirr⟩
  have hn2 : 2 ≤ C.n := by
    obtain ⟨hV, -, -⟩ := superF_valid hT
    simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hV; exact hV.1
  set w := unramW C T π μ A B rg N with hw
  have hwμ : w.μ = μ := rfl
  have : CharZero (Kμ μ) := algebraRat.charZero _
  set Gw : ℕ → PQ := lget (taylorT μ T A 1 1 (N + 2)) with hGw
  set S := rootSer μ C.n B Gw (N + 1) with hS
  have hys : w.ys = S.take N := rfl
  have hlen : w.ys.length = N := by rw [hys, List.length_take, hS, length_rootSer]; omega
  have hM : w.M = N := rfl
  have hz0 : w.z0 = lget S N := rfl
  have hev1 : ev μ (1 : PQ) = 1 := map_one _
  set xs : PowerSeries (Kμ μ) := PowerSeries.C (ev μ A) + PowerSeries.X with hxs
  have hxPS : xPS w = xs := by
    show (PowerSeries.C (ev μ (A % μ)) + PowerSeries.C (ev μ (1 : PQ)) * PowerSeries.X ^ 1 :
      PowerSeries (Kμ μ)) = xs
    rw [ev_mod hμm, hev1, map_one, pow_one, one_mul]
  have hTt : max (w.M + 1) (w.ys.length + 1) = N + 1 := by rw [hM, hlen]; simp
  -- the exact root `Y`, `Yⁿ = T(x(t))`
  set Xt := Polynomial.aeval xs (tp T) with hXt
  set G' : ℕ → PQ := fun k => liftK μ (PowerSeries.coeff k Xt) with hG'
  set Y := rootPS μ C.n B G' with hYd
  have hevG' : ∀ k, ev μ (G' k) = PowerSeries.coeff k Xt := fun k => ev_liftK μ _
  have hXt0 : PowerSeries.coeff 0 Xt = Polynomial.aeval (ev μ A) (tp T) := coeff_zero_aeval_C_add_X _ _
  have hd : ev μ (pC (C.n : ℚ) * B ^ (C.n - 1)) ≠ 0 := by
    rw [map_mul, map_pow, ev_pC, map_natCast]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) (pow_ne_zero _ hB0)
  have hY : Y ^ C.n = Xt := by
    rw [hYd, rootPS_pow hμm hμirr C.n B G' (by rw [hevG', hXt0, hB]; rfl) hd]
    ext k; rw [PowerSeries.coeff_mk, hevG']
  -- the witness's coefficients are `Y`'s
  have hGw : ∀ k < N + 1, ev μ (Gw k) = ev μ (G' k) := fun k hk => by
    rw [hevG', hGw, ev_taylorT hμm T A 1 1 (N + 2) (by omega), hev1, map_one, pow_one, one_mul]; rfl
  have hcong := ev_rootSer_congr hμm C.n B (N + 1) hGw
  have hYc : ∀ j < N + 1, PowerSeries.coeff j Y = ev μ (lget S j) := fun j hj => by
    rw [hYd, rootPS, PowerSeries.coeff_mk, hS, hcong j, lget_rootSer _ _ _ hj]
  have hyw : ∀ k, ev μ (lget w.ys k) = if k < N then PowerSeries.coeff k Y else 0 := by
    intro k
    rw [hys]
    split_ifs with hk
    · rw [hYc k (by omega)]
      simp [lget, List.getD_eq_getElem?_getD, hk]
    · rw [lget_eq_zero (by rw [List.length_take]; omega), map_zero]
  -- the element series on the power basis: denominator `1`
  have hden : ∀ u, Approx μ (N + 1) (w.elemSeries C (powB C.n) (N + 1) u).2 1 := fun u => by
    have h := approx_elem_den (C := C) (B := powB C.n) (w := w) hμm (N + 1) u
    rwa [denExcept_powB, CPolynomial.toPoly_one, map_one] at h
  have hde : ∀ u, sord μ (N + 1) (w.elemSeries C (powB C.n) (N + 1) u).2 = 0 := fun u =>
    sord_eq_of_coeff hμm (hden u) (fun j hj => absurd hj (Nat.not_lt_zero _)) (by simp) (by omega) (by omega)
  have hnum : ∀ u, Approx μ N (w.elemSeries C (powB C.n) (N + 1) u).1 (∑ i ∈ Finset.range C.n,
      Polynomial.aeval xs (tp (lget u i)) * Y ^ i) := fun u => by
    have h := approx_elem_num (C := C) (B := powB C.n) (w := w) hμm (N := N) (T := N + 1) (by omega)
      (fun k hk => by rw [hyw, if_pos hk]) u
    rw [hxPS] at h
    rwa [Finset.sum_congr rfl fun i hi => by rw [lget_numPolyL_powB _ _ _ (Finset.mem_range.1 hi)]] at h
  simp only [checkPlace, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨checkIrrQZ_zcert hπ hπirr _, checkIrrQZ_zcert hμ hμirr _⟩, le_rfl⟩, ?_⟩, ?_⟩,
    by rw [hlen, hM]⟩, ?_⟩, ?_⟩, ?_⟩
  · exact nred_alpha hμm π A hA
  · exact nred_eq_one hμm hdeg (show ev μ (1 * 1) = 1 by rw [map_mul, hev1, mul_one])
  · -- the Hensel conjuncts
    set R : PowerSeries (Kμ μ) := PowerSeries.mk fun j => PowerSeries.coeff (j + N) Y with hR
    have hW : PowerSeries.X ^ 0 * Y = yPS w + PowerSeries.X ^ w.ys.length * R := by
      ext j
      rw [pow_zero, one_mul, map_add, hlen, PowerSeries.coeff_X_pow_mul', yPS, PowerSeries.coeff_mk, hyw]
      by_cases h1 : j < N
      · rw [if_pos h1, if_neg (by omega), add_zero]
      · rw [if_neg h1, if_pos (by omega), zero_add, hR, PowerSeries.coeff_mk, Nat.sub_add_cancel (by omega)]
    obtain ⟨P, hfac, hPbar⟩ := fPS_fac_gen hT w 0 (by rw [hlen]; omega) Y R
      (by rw [pow_zero, one_mul, hxPS, hY]; rfl) hW
    have hY0 : PowerSeries.constantCoeff Y = ev μ B := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hYc 0 (by omega), hS,
        lget_rootSer _ _ _ (by omega), rsC_zero, ev_mod hμm]
    have hR0 : PowerSeries.constantCoeff R = ev μ w.z0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hR, PowerSeries.coeff_mk, zero_add,
        hYc N (by omega), hz0]
    rw [hY0, hR0] at hPbar
    rw [mul_zero, zero_add, hlen, ← hM] at hfac
    refine hensel_conj (C := C) (w := w) hμm hdeg (by rw [hTt, hM]; omega) P hfac _ hPbar ?_
    show (C.n : Kμ μ) * ev μ B ^ (C.n - 1) * ev μ (invModP μ (pC (C.n : ℚ) * B ^ (C.n - 1))) = 1
    have := ev_invModP hμm hμirr hd
    rw [map_mul, map_pow, ev_pC, map_natCast] at this
    rw [mul_comm]; exact this
  · -- the uniformizer `π(x)`: order 1
    rw [hTt, hde]
    have hu : ∀ i ∈ Finset.range C.n, Polynomial.aeval xs (tp (lget w.unif i)) * Y ^ i =
        if i = 0 then Polynomial.aeval xs (tp π) else 0 := by
      intro i hi
      have hu' : lget w.unif i = if i = 0 then π else 0 := by
        show lget (π :: List.replicate (C.n - 1) 0) i = _
        rcases i with _ | i
        · simp [lget]
        · rw [if_neg (Nat.succ_ne_zero i)]
          show (List.replicate (C.n - 1) (0 : PQ)).getD i 0 = 0
          rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
          split_ifs <;> rfl
      rw [hu']
      split_ifs with h0
      · rw [h0, pow_zero, mul_one]
      · rw [CPolynomial.toPoly_zero, map_zero, zero_mul]
    have h := hnum w.unif
    rw [Finset.sum_congr rfl hu, Finset.sum_ite_eq' (Finset.range C.n) 0, if_pos (Finset.mem_range.2 (by omega))] at h
    refine ⟨by rw [hlen]; omega, sord_eq_of_coeff hμm h (fun j hj => ?_) ?_ (by omega) (by omega)⟩
    · obtain rfl : j = 0 := by omega
      rw [hxs]; erw [coeff_zero_aeval_C_add_X, hA]
    · rw [zero_add, hxs]; erw [coeff_one_aeval_C_add_X]; exact hA'
  · -- the residue generator: value `θ`
    rw [hTt, hde]
    have h := hnum w.resgen
    refine ⟨⟨by rw [hlen]; omega, Nat.zero_le _⟩, ?_⟩
    rw [← ev_nred_eq_zero hμm, ev_nred hμm, map_sub, map_mul, h 0 (by omega), hden w.resgen 0 (by omega),
      PowerSeries.coeff_one, if_pos rfl, mul_one, map_sum]
    rw [← hrg]
    refine sub_eq_zero.2 (Finset.sum_congr rfl fun i _ => ?_)
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      hxs]
    erw [coeff_zero_aeval_C_add_X]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hYc 0 (by omega), hS,
      lget_rootSer _ _ _ (by omega), rsC_zero, ev_mod hμm]


theorem checkPlace_unramW {C : Curve} {T : PQ} (hT : superF C = some T) (π μ A B : PQ) (rg : List PQ)
    (hπ : π.leadingCoeff = 1) (hπirr : Irreducible (tp π))
    (hμ : μ.leadingCoeff = 1) (hμirr : Irreducible (tp μ))
    (hA : Polynomial.aeval (ev μ A) (tp π) = 0)
    (hA' : Polynomial.aeval (ev μ A) (Polynomial.derivative (tp π)) ≠ 0)
    (hB : ev μ B ^ C.n = Polynomial.aeval (ev μ A) (tp T)) (hB0 : ev μ B ≠ 0)
    (hrg : ∑ k ∈ Finset.range C.n, Polynomial.aeval (ev μ A) (tp (lget rg k)) * ev μ B ^ k = ev μ pX) :
    checkPlace C (powB C.n) π (unramW C T π μ A B rg) = true :=
  checkPlace_unramWN hT π μ A B rg 2 le_rfl hπ hπirr hμ hμirr hA hA' hB hB0 hrg

end Risch.AlgC.M1
