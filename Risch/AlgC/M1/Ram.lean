import Risch.AlgC.M1.Unram

/-!
# ADR 0054 stage M1c: the ramified place over `π ∣ T` passes `checkPlace` on the power basis

`ramW C T π` (`μ = π`, `x = z + c·tⁿ` with `c = T′(z)ⁿ⁻¹`, `y = t·S(t)`, `S(0) = T′(z)`) passes
`checkPlace C (powB n) π` when `π` is monic irreducible, `T(θ) = 0` and `T′(θ) ≠ 0`
(`checkPlace_ramW`). `T(x(t)) = tⁿ·G(t)` with `G(0) = T′(θ)·c = T′(θ)ⁿ` (`aeval_ram_split`, from
Mathlib's `binomExpansion`), so `Y = t·S` with `Sⁿ = G` is the root, and `fPS_fac_gen` with `r = 1`
gives the Hensel conjuncts at `M = N + n − 1`.
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.G5 Polynomial

local notation "tp" => CPolynomial.toPoly

variable {μ : PQ}

lemma aeval_ev_pX (a : PQ) : Polynomial.aeval (ev μ pX) (tp a) = ev μ a := by
  rw [ev_apply, ev_apply, show tp pX = X from CPolynomial.X_toPoly, AdjoinRoot.mk_X, AdjoinRoot.aeval_eq]

/-- `p(a + c·tᵉ) = tᵉ·G(t)` with `G(0) = p′(a)·c` when `p(a) = 0`. -/
lemma aeval_ram_split (a c : Kμ μ) {e : ℕ} (he : 1 ≤ e) (p : ℚ[X]) (hpa : Polynomial.aeval a p = 0) :
    ∃ Gs : PowerSeries (Kμ μ), Polynomial.aeval (PowerSeries.C a + PowerSeries.C c * PowerSeries.X ^ e) p =
      PowerSeries.X ^ e * Gs ∧ PowerSeries.constantCoeff Gs = Polynomial.aeval a (Polynomial.derivative p) * c := by
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion (p.map (algebraMap ℚ (PowerSeries (Kμ μ))))
    (PowerSeries.C a) (PowerSeries.C c * PowerSeries.X ^ e)
  have hev : ∀ (x : PowerSeries (Kμ μ)) (q : ℚ[X]),
      Polynomial.eval x (q.map (algebraMap ℚ (PowerSeries (Kμ μ)))) = Polynomial.aeval x q := fun x q => by
    rw [Polynomial.eval_map, Polynomial.aeval_def]
  rw [hev, Polynomial.derivative_map, hev, hev, aeval_C_PS, aeval_C_PS, hpa, map_zero, zero_add] at hk
  refine ⟨PowerSeries.C (Polynomial.aeval a (Polynomial.derivative p) * c) +
    k * PowerSeries.C (c ^ 2) * PowerSeries.X ^ e, ?_, ?_⟩
  · rw [hk, map_mul, map_pow]; ring
  · rw [map_add, PowerSeries.constantCoeff_C, map_mul, map_mul, map_pow (PowerSeries.constantCoeff) PowerSeries.X,
      PowerSeries.constantCoeff_X, zero_pow (by omega), mul_zero, add_zero]

/-- **The ramified place passes `checkPlace`** on the power basis. -/
theorem checkPlace_ramWN {C : Curve} {T : PQ} (hT : superF C = some T) (π : PQ) (N : ℕ) (hN : 2 ≤ N)
    (hπ : π.leadingCoeff = 1) (hπirr : Irreducible (tp π))
    (hπT : ev π T = 0) (hT' : ev π (CPolynomial.derivative T) ≠ 0) :
    checkPlace C (powB C.n) π (ramW C T π N) = true := by
  classical
  have hμm := monic_of_lc hπ
  have hdeg : 0 < (tp π).natDegree := hπirr.natDegree_pos
  have : Fact (Irreducible (tp π)) := ⟨hπirr⟩
  have : CharZero (Kμ π) := algebraRat.charZero _
  have hn2 : 2 ≤ C.n := by
    obtain ⟨hV, -, -⟩ := superF_valid hT
    simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hV; exact hV.1
  set n := C.n with hn
  set w := ramW C T π N with hw
  set d := CPolynomial.derivative T % π with hd
  set c := d ^ (n - 1) % π with hc
  set θ : Kμ π := ev π pX with hθ
  have hevd : ev π d = ev π (CPolynomial.derivative T) := ev_mod hμm _
  have hevc : ev π c = ev π d ^ (n - 1) := by rw [hc, ev_mod hμm, map_pow]
  have hd0 : ev π d ≠ 0 := by rw [hevd]; exact hT'
  set Hw : ℕ → PQ := fun k => lget (taylorT π T pX c n (N + 2 * n + 2)) (k + n) with hHw
  set S := rootSer π n d Hw (N + 1) with hS
  have hys : w.ys = (0 :: S).take N := rfl
  have hlen : w.ys.length = N := by rw [hys]; simp [hS, length_rootSer]; omega
  have hM : w.M = N + n - 1 := rfl
  have hz0 : w.z0 = lget (0 :: S) N := rfl
  set xs : PowerSeries (Kμ π) := PowerSeries.C θ + PowerSeries.C (ev π c) * PowerSeries.X ^ n with hxs
  have hxPS : xPS w = xs := rfl
  have hTt : max (w.M + 1) (w.ys.length + 1) = N + n := by rw [hM, hlen]; omega
  -- `T(x(t)) = tⁿ·G`, `G(0) = T′(θ)·c = dⁿ`
  have hTθ : Polynomial.aeval θ (tp T) = 0 := by rw [hθ]; erw [aeval_ev_pX (μ := π) T]; exact hπT
  obtain ⟨Gs, hGs, hGs0⟩ := aeval_ram_split θ (ev π c) (by omega : 1 ≤ n) (tp T) hTθ
  have hG0 : PowerSeries.constantCoeff Gs = ev π d ^ n := by
    rw [hGs0, hθ, ← CPolynomial.derivative_toPoly]
    erw [aeval_ev_pX (μ := π) (CPolynomial.derivative T)]
    rw [← hevd, hevc, ← pow_succ', Nat.sub_add_cancel (by omega)]
  set G' : ℕ → PQ := fun k => liftK π (PowerSeries.coeff k Gs) with hG'
  set Sk := rootPS π n d G' with hSk
  have hevG' : ∀ k, ev π (G' k) = PowerSeries.coeff k Gs := fun k => ev_liftK π _
  have hdd : ev π (pC (n : ℚ) * d ^ (n - 1)) ≠ 0 := by
    rw [map_mul, map_pow, ev_pC, map_natCast]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) (pow_ne_zero _ hd0)
  have hSkn : Sk ^ n = Gs := by
    rw [hSk, rootPS_pow hμm hπirr n d G' (by rw [hevG', PowerSeries.coeff_zero_eq_constantCoeff_apply, hG0]) hdd]
    ext k; rw [PowerSeries.coeff_mk, hevG']
  have hY : (PowerSeries.X ^ 1 * Sk) ^ n = Polynomial.aeval (xPS w) (tp T) := by
    rw [pow_one, mul_pow, hSkn, hxPS, hxs]; exact hGs.symm
  -- the witness's coefficients are `Sk`'s
  have hHw : ∀ k < N + 1, ev π (Hw k) = ev π (G' k) := fun k hk => by
    rw [hevG', hHw]
    simp only
    rw [ev_taylorT hμm T pX c n _ (by omega), ← hθ]
    erw [hGs]
    rw [PowerSeries.coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel]
  have hcong := ev_rootSer_congr hμm n d (N + 1) hHw
  have hSc : ∀ j < N + 1, PowerSeries.coeff j Sk = ev π (lget S j) := fun j hj => by
    rw [hSk, rootPS, PowerSeries.coeff_mk, hS, hcong j, lget_rootSer _ _ _ hj]
  have hSk0 : PowerSeries.constantCoeff Sk = ev π d := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hSc 0 (by omega), hS, lget_rootSer _ _ _ (by omega),
      rsC_zero, ev_mod hμm]
  have htk : ∀ k < N, lget ((0 :: S).take N) k = lget (0 :: S) k := fun k hk => by
    simp [lget, List.getD_eq_getElem?_getD, List.getElem?_take, hk]
  have hyw : ∀ k, ev π (lget w.ys k) = if k < N then PowerSeries.coeff k (PowerSeries.X ^ 1 * Sk) else 0 := by
    intro k
    rw [hys]
    split_ifs with hk
    · rw [htk k hk]
      rcases k with _ | j
      · simp [lget]
      · rw [pow_one, PowerSeries.coeff_succ_X_mul, hSc j (by omega)]
        simp [lget]
    · rw [lget_eq_zero (by simp; omega), map_zero]
  set Yt : PowerSeries (Kμ π) := PowerSeries.X ^ 1 * Sk with hYt
  -- the element series on the power basis
  have hden : ∀ u, Approx π (N + n) (w.elemSeries C (powB C.n) (N + n) u).2 1 := fun u => by
    have h := approx_elem_den (C := C) (B := powB C.n) (w := w) hμm (N + n) u
    rwa [denExcept_powB, CPolynomial.toPoly_one, map_one] at h
  have hde : ∀ u, sord π (N + n) (w.elemSeries C (powB C.n) (N + n) u).2 = 0 := fun u =>
    sord_eq_of_coeff hμm (hden u) (fun j hj => absurd hj (Nat.not_lt_zero _)) (by simp) (by omega) (by omega)
  have hnum : ∀ u, Approx π N (w.elemSeries C (powB C.n) (N + n) u).1 (∑ i ∈ Finset.range C.n,
      Polynomial.aeval xs (tp (lget u i)) * Yt ^ i) := fun u => by
    have h := approx_elem_num (C := C) (B := powB C.n) (w := w) hμm (N := N) (T := N + n) (by omega)
      (fun k hk => by rw [hyw, if_pos hk]) u
    rw [hxPS] at h
    rwa [Finset.sum_congr rfl fun i hi => by rw [lget_numPolyL_powB _ _ _ (Finset.mem_range.1 hi)]] at h
  simp only [checkPlace, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨checkIrrQZ_zcert hπ hπirr _, checkIrrQZ_zcert hπ hπirr _⟩, by show 1 ≤ n; omega⟩, ?_⟩, ?_⟩,
    by rw [hlen, hM]; omega⟩, ?_⟩, ?_⟩, ?_⟩
  · -- `π(z) = 0`
    have hx : Approx π 1 [pX] (PowerSeries.C (ev π pX)) := by
      intro k hk
      obtain rfl : k = 0 := by omega
      simp [lget]
    have h := approx_sevalQ hμm le_rfl π hx 0 one_pos
    rw [aeval_C_PS, PowerSeries.coeff_zero_C, ← head!_eq_lget] at h
    erw [aeval_ev_pX (μ := π) π, ev_self] at h
    show nred π (sevalQ π 1 π [pX]).head! = 0
    rw [← ev_nred_eq_zero hμm, ev_nred hμm, h]
  · have hc0 : ev π c ≠ 0 := by rw [hevc]; exact pow_ne_zero _ hd0
    refine nred_eq_one hμm hdeg ?_
    show ev π (c * invModP π c) = 1
    rw [map_mul, mul_comm]; exact ev_invModP hμm hπirr hc0
  · -- the Hensel conjuncts
    set R : PowerSeries (Kμ π) := PowerSeries.mk fun j => PowerSeries.coeff (j + N) Yt with hR
    have hW : PowerSeries.X ^ 1 * Sk = yPS w + PowerSeries.X ^ w.ys.length * R := by
      rw [← hYt]
      ext j
      rw [map_add, hlen, PowerSeries.coeff_X_pow_mul' R N j, yPS, PowerSeries.coeff_mk, hyw]
      by_cases h1 : j < N
      · rw [if_pos h1, if_neg (by omega), add_zero]
      · rw [if_neg h1, if_pos (by omega), zero_add, hR, PowerSeries.coeff_mk, Nat.sub_add_cancel (by omega)]
    obtain ⟨P, hfac, hPbar⟩ := fPS_fac_gen hT w 1 (by rw [hlen]; omega) Sk R hY hW
    have hR0 : PowerSeries.constantCoeff R = ev π w.z0 := by
      obtain ⟨N', hN'⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hR, PowerSeries.coeff_mk, zero_add, hYt, pow_one,
        hN', PowerSeries.coeff_succ_X_mul, hSc N' (by omega), hz0, hN']
      rfl
    rw [hSk0, hR0] at hPbar
    rw [hlen, show (C.n - 1) * 1 + N = w.M by rw [hM]; omega] at hfac
    refine hensel_conj (C := C) (w := w) hμm hdeg (by rw [hTt, hM]; omega) P hfac _ hPbar ?_
    show (C.n : Kμ π) * ev π d ^ (C.n - 1) * ev π (invModP π (pC (n : ℚ) * d ^ (n - 1))) = 1
    have := ev_invModP hμm hπirr hdd
    rw [map_mul, map_pow, ev_pC, map_natCast] at this
    rw [mul_comm]; exact this
  · -- the uniformizer `y`: order 1
    rw [hTt, hde]
    have hu : ∀ i ∈ Finset.range C.n, Polynomial.aeval xs (tp (lget w.unif i)) * Yt ^ i =
        if i = 1 then Yt else 0 := by
      intro i hi
      have hu' : lget w.unif i = if i = 1 then 1 else 0 := by
        show lget ((List.range n).map fun i => if i = 1 then (1 : PQ) else 0) i = _
        rw [lget_map_range _ (Finset.mem_range.1 hi)]
      rw [hu']
      split_ifs with h1
      · rw [h1, CPolynomial.toPoly_one, map_one, one_mul, pow_one]
      · rw [CPolynomial.toPoly_zero, map_zero, zero_mul]
    have h := hnum w.unif
    rw [Finset.sum_congr rfl hu, Finset.sum_ite_eq' (Finset.range C.n) 1, if_pos (Finset.mem_range.2 (by omega))] at h
    refine ⟨by rw [hlen]; omega, sord_eq_of_coeff hμm h (fun j hj => ?_) ?_ (by omega) (by omega)⟩
    · obtain rfl : j = 0 := by omega
      rw [hYt, pow_one, PowerSeries.coeff_zero_X_mul]
    · rw [zero_add, hYt, pow_one, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, hSk0]
      exact hd0
  · -- the residue generator `x`: value `θ`
    rw [hTt, hde]
    have h := hnum w.resgen
    refine ⟨⟨by rw [hlen]; omega, Nat.zero_le _⟩, ?_⟩
    rw [← ev_nred_eq_zero hμm, ev_nred hμm, map_sub, map_mul, h 0 (by omega), hden w.resgen 0 (by omega),
      PowerSeries.coeff_one, if_pos rfl, mul_one, map_sum, Finset.sum_eq_single 0]
    · show PowerSeries.coeff 0 (Polynomial.aeval xs (tp (lget [pX] 0)) * Yt ^ 0) - ev π pX = 0
      simp only [lget, List.getD_cons_zero, pow_zero, mul_one]
      rw [show tp pX = X from CPolynomial.X_toPoly, Polynomial.aeval_X, hxs, map_add, PowerSeries.coeff_C,
        if_pos rfl, PowerSeries.coeff_C_mul_X_pow, if_neg (by omega), add_zero, hθ, sub_self]
    · intro i _ hi
      have : lget w.resgen i = 0 := by
        show lget [pX] i = 0
        rcases i with _ | i
        · exact absurd rfl hi
        · rfl
      rw [this, CPolynomial.toPoly_zero, map_zero, zero_mul, map_zero]
    · intro h0; exact absurd (Finset.mem_range.2 (by omega)) h0


/-- **The ramified place passes `checkPlace`** at the default precision. -/
theorem checkPlace_ramW {C : Curve} {T : PQ} (hT : superF C = some T) (π : PQ)
    (hπ : π.leadingCoeff = 1) (hπirr : Irreducible (tp π))
    (hπT : ev π T = 0) (hT' : ev π (CPolynomial.derivative T) ≠ 0) :
    checkPlace C (powB C.n) π (ramW C T π) = true :=
  checkPlace_ramWN hT π 2 le_rfl hπ hπirr hπT hT'

end Risch.AlgC.M1
