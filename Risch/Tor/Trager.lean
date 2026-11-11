import Risch.Tor.AbelJacobi

/-!
# Trager's step with nonzero residues (ADR 0020, U5)

On a checked certificate, an elementary integral of the source gives `m ≥ 1` and `w ≠ 0` whose
orders at the places over the `σαᵢ` are `±m nᵢ` and `0` elsewhere (`trager_step`):
* the source's odd part reduces to `c_r/y` (stage 2a's H4 and the Hermite step), and Liouville
  writes `c_r/y = Σⱼ γⱼ uⱼ′/uⱼ + v′`, so `Σⱼ γⱼ ord_q(uⱼ) = res_q(c_r/y)` at every used place;
* the residues: `0` at `∞` and at the ramified places (stage 2a), `0` over `x = α` where `c_r`
  has no pole (`res_place1_nopole`), and `num(α)/(den′(α)·y(α))` at a simple pole
  (`res_place1_pole`), which the certificate's residue equation makes `±nᵢ·σ(e)`; every pole of
  `c_r` over `C` is some `σαᵢ`, and simple (`Dn`'s Bézout pair and `#places = deg Dn`);
* a `ℚ`-linear `λ` with `λ(σe) = 1`, and a common denominator `m` of the `λ(γⱼ)`, give
  `w = ∏ uⱼ^{m λ(γⱼ)}`.
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Tor

open Risch Risch.Run Risch.G0 Risch.Hyp Risch.HypK Risch.Tor.AJ Polynomial Laurent HahnSeries
open scoped Differential

namespace Tr

/-- The reduced fraction's denominator over `ℚ`. -/
noncomputable def denQ (g : Lvl 0) : ℚ[X] := CompPoly.CPolynomial.toPoly (asFrac g).1.den

lemma dcoeff_eq (g : Lvl 0) (i : ℕ) : dcoeff g i = (denQ g).coeff i :=
  CompPoly.CPolynomial.coeff_toPoly _ _

lemma ddeg_eq (g : Lvl 0) : ddeg g = (denQ g).natDegree :=
  CompPoly.CPolynomial.natDegree_toPoly _

lemma toR0_eq (g : Lvl 0) :
    toR0 g = algebraMap ℚ[X] (RatFunc ℚ) (numQ g) / algebraMap ℚ[X] (RatFunc ℚ) (denQ g) := by
  obtain ⟨h1, h2⟩ := toRF_num_den g
  rw [← h1, denQ, ← h2, RatFunc.num_div_denom]

lemma denQ_ne_zero (g : Lvl 0) : denQ g ≠ 0 := by
  have := (toRF_num_den g).2
  rw [denQ, ← this]; exact RatFunc.denom_ne_zero _

variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]

/-- `ι(g) = num/den` over `C`. -/
lemma iota_eq (g : Lvl 0) :
    iota (C := C) g = algebraMap C[X] (RatFunc C) ((numQ g).map (algebraMap ℚ C)) /
      algebraMap C[X] (RatFunc C) ((denQ g).map (algebraMap ℚ C)) := by
  rw [iota, RingHom.comp_apply, toR0_eq, RatFunc.liftRingHom_apply_div]
  rfl

/-- A level-0 element written as `Σ qᵢ xⁱ`. -/
lemma toR0_polySum (f : ℕ → ℚ) (n : ℕ) :
    toR0 ((List.range n).map fun i => (f i : Lvl 0) * Lvl.x 0 ^ i).sum =
      algebraMap ℚ[X] (RatFunc ℚ) (∑ i ∈ Finset.range n, Polynomial.C (f i) * X ^ i) := by
  rw [map_list_sum, List.map_map, list_sum_range]
  simp only [Function.comp_apply, map_mul, map_pow, map_ratCast, toR0_x, map_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [← RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  congr 1
  exact (eq_ratCast (RatFunc.C (K := ℚ)) (f i)).symm

lemma toR0_Dn (inp : HypInput) (c : TorCert) :
    toR0 (Dn inp c) = algebraMap ℚ[X] (RatFunc ℚ) (denQ (cr inp c)) := by
  rw [Dn, toR0_polySum]
  congr 1
  conv_rhs => rw [(denQ (cr inp c)).as_sum_range_C_mul_X_pow]
  rw [← ddeg_eq]
  apply Finset.sum_congr rfl; intro i _; rw [dcoeff_eq]

/-- `Dn` is separable (the certificate's Bézout pair). -/
lemma denQ_separable {inp : HypInput} {c : TorCert} (h : checkTor inp c = true) :
    (denQ (cr inp c)).Separable := by
  have hdv : checkDivisor inp c = true := by
    simp only [checkTor, Bool.and_eq_true] at h; exact h.1.2
  simp only [checkDivisor, Bool.and_eq_true, decide_eq_true_eq] at hdv
  obtain ⟨⟨⟨⟨⟨⟨⟨hs, ht⟩, hb⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hdv
  have hb' := congrArg toR0 hb
  rw [map_add, map_mul, map_mul, map_one, toR0_D0, toR0_Dn, toRF_of_isPoly hs, toRF_of_isPoly ht,
    ratDeriv_algebraMap, ← map_mul, ← map_mul, ← map_add,
    ← map_one (algebraMap ℚ[X] (RatFunc ℚ))] at hb'
  exact ⟨numQ c.sD, numQ c.tD, RatFunc.algebraMap_injective ℚ hb'⟩

variable {d : ℚ}

/-- `σ` agrees with `ℚ → C`. -/
lemma sigma_rat (σ : QF d →+* C) (q : ℚ) : σ (q : QF d) = (q : C) :=
  show σ (algebraMap ℚ (QF d) q) = _ from eq_ratCast (σ.comp (algebraMap ℚ (QF d))) q

lemma sigma_evNum (σ : QF d →+* C) (g : Lvl 0) (a : QF d) :
    σ (evNum g a) = ((numQ g).map (algebraMap ℚ C)).eval (σ a) := by
  rw [evNum, map_list_sum, List.map_map, list_sum_range, eval_map, eval₂_eq_sum_range, ← pdeg_eq]
  apply Finset.sum_congr rfl; intro i _
  simp [sigma_rat, pcoeff_eq]

lemma sigma_evDen (σ : QF d →+* C) (g : Lvl 0) (a : QF d) :
    σ (evDen g a) = ((denQ g).map (algebraMap ℚ C)).eval (σ a) := by
  rw [evDen, map_list_sum, List.map_map, list_sum_range, eval_map, eval₂_eq_sum_range, ← ddeg_eq]
  apply Finset.sum_congr rfl; intro i _
  simp [sigma_rat, dcoeff_eq]

lemma sigma_evDen' (σ : QF d →+* C) (g : Lvl 0) (a : QF d) :
    σ (evDen' g a) = (derivative ((denQ g).map (algebraMap ℚ C))).eval (σ a) := by
  rw [evDen', map_list_sum, List.map_map, list_sum_range, derivative_eval,
    sum_over_range _ (fun n => by rw [zero_mul, zero_mul]), natDegree_map, ← ddeg_eq]
  apply Finset.sum_congr rfl; intro i _
  simp only [Function.comp_apply, coeff_map]
  rw [map_mul, map_pow, sigma_rat, dcoeff_eq, eq_ratCast (algebraMap ℚ C)]
  push_cast
  ring

/-! ## Residues at a place over `x = α` (`P(α) ≠ 0`) -/

local notation "κ" => algebraMap C (LaurentSeries C)

lemma nn_div {f g : LaurentSeries C} (hf : NN f) (hg : NN g) (h0 : g.coeff 0 ≠ 0) :
    NN (f / g) ∧ (f / g).coeff 0 = f.coeff 0 / g.coeff 0 := by
  have hg0 : g ≠ 0 := by rintro rfl; exact h0 rfl
  have hgo : g.order = 0 := order_zero_of_nn hg h0
  have hnn : NN (f / g) := by
    by_cases hf0 : f = 0
    · rw [hf0, zero_div]; exact fun _ _ => rfl
    apply nn_iff.mpr; right
    rw [order_div hf0 hg0, hgo, sub_zero]
    exact (nn_iff.mp hf).resolve_left hf0
  refine ⟨hnn, ?_⟩
  have e : f / g * g = f := div_mul_cancel₀ f hg0
  have := congrArg (fun h : LaurentSeries C => h.coeff 0) e
  simp only [coeff0_mul hnn hg] at this
  rw [eq_div_iff h0, this]

lemma coeff_Tinv_mul (f : LaurentSeries C) (n : ℤ) : (T⁻¹ * f).coeff n = f.coeff (n + 1) := by
  have hTi : (T⁻¹ : LaurentSeries C) = single (-1) 1 := by
    have := T_inv_pow_eq (C := C) 1; rw [pow_one] at this; rw [this]; rfl
  have := HahnSeries.coeff_single_mul_add (r := (1 : C)) (x := f) (a := n + 1) (b := -1)
  rw [show n + 1 + -1 = n by ring, one_mul] at this
  rw [hTi, this]

lemma kap_coeff (q : C[X]) (n : ℕ) : (kap q).coeff (n : ℤ) = q.coeff n := by
  rw [kap_eq, LaurentSeries.coeff_coe_powerSeries, Polynomial.coeff_coe]

lemma nn_kap (q : C[X]) : NN (kap q) := by rw [kap_eq]; exact nn_ofPS _

variable {L : Type u} [Field L] [Differential L] [Algebra C L] {inp : HypInput} {cc : HypCert}
  {hc : checkCurve inp cc = true} {R : HypRealization inp C L}

lemma expand_eq_shift {s : LaurentSeries C} {α : C} (h : s = κ α + T) (hs : IsTransc s) :
    expand s hs = expand _ (isTransc_shift α) := by subst h; rfl

/-- **The residue of `g dx/y` at a place over `x = α`** (`s = α + t`, `y(0) ≠ 0`): `0` when `g`
has no pole at `α`; `num(α)/(den′(α)·y(0))` at a simple pole. -/
theorem res_kind1 (g : Lvl 0) {p : Place inp C} {α : C} (hs : p.s = κ α + T) (hy : NN p.yp)
    (hy0 : p.yp.coeff 0 ≠ 0) :
    (((denQ g).map (algebraMap ℚ C)).eval α ≠ 0 → p.res hc R (R.ev g / R.y) = 0) ∧
    (((denQ g).map (algebraMap ℚ C)).eval α = 0 →
      (derivative ((denQ g).map (algebraMap ℚ C))).eval α ≠ 0 →
      p.res hc R (R.ev g / R.y) = ((numQ g).map (algebraMap ℚ C)).eval α /
        ((derivative ((denQ g).map (algebraMap ℚ C))).eval α * p.yp.coeff 0)) := by
  set nC := (numQ g).map (algebraMap ℚ C)
  set dC := (denQ g).map (algebraMap ℚ C)
  have hres : p.res hc R (R.ev g / R.y) =
      (kap (taylor α nC) / kap (taylor α dC) / p.yp).coeff (-1) := by
    rw [Place.res, Place.phi_cy, expand_eq_shift hs, iota_eq, map_div₀, expand_shift_poly,
      expand_shift_poly, hs, ld_shift, mul_one, Laurent.res]
  have hdC0 : dC ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ C).injective).mpr (denQ_ne_zero g)
  have hD0 : (kap (taylor α dC)).coeff 0 = dC.eval α := by
    have := kap_coeff (taylor α dC) 0; simp only [Nat.cast_zero] at this; rw [this, taylor_coeff_zero]
  have hD1 : (kap (taylor α dC)).coeff 1 = (derivative dC).eval α := by
    have := kap_coeff (taylor α dC) 1; simp only [Nat.cast_one] at this; rw [this, taylor_coeff_one]
  have hN0 : (kap (taylor α nC)).coeff 0 = nC.eval α := by
    have := kap_coeff (taylor α nC) 0; simp only [Nat.cast_zero] at this; rw [this, taylor_coeff_zero]
  constructor
  · intro hd
    rw [hres]
    obtain ⟨h1, -⟩ := nn_div (nn_kap (taylor α nC)) (nn_kap (taylor α dC)) (by rw [hD0]; exact hd)
    obtain ⟨h2, -⟩ := nn_div h1 hy hy0
    exact h2 (-1) (by norm_num)
  · intro hd hd'
    rw [hres]
    set Dk := kap (taylor α dC)
    set D1 := T⁻¹ * Dk
    have hD1nn : NN D1 := fun n hn => by
      rw [coeff_Tinv_mul]
      rcases lt_or_eq_of_le (show n + 1 ≤ 0 by omega) with h | h
      · exact nn_kap _ _ h
      · rw [h, hD0, hd]
    have hD10 : D1.coeff 0 = (derivative dC).eval α := by rw [coeff_Tinv_mul, zero_add, hD1]
    have hDk : Dk = T * D1 := by simp only [D1]; rw [← mul_assoc, mul_inv_cancel₀ T_ne_zero, one_mul]
    have hyp0 : p.yp ≠ 0 := by rintro h; rw [h] at hy0; exact hy0 rfl
    have hD10' : D1 ≠ 0 := by rintro h; rw [h] at hD10; exact hd' (by rw [← hD10]; rfl)
    have e : kap (taylor α nC) / Dk / p.yp = T⁻¹ * (kap (taylor α nC) / D1 / p.yp) := by
      rw [hDk]; field_simp
    rw [e, coeff_Tinv_mul, show (-1 : ℤ) + 1 = 0 by norm_num]
    obtain ⟨h1, h1c⟩ := nn_div (nn_kap (taylor α nC)) hD1nn (by rw [hD10]; exact hd')
    obtain ⟨-, h2c⟩ := nn_div h1 hy hy0
    rw [h2c, h1c, hN0, hD10, div_div]

/-- `ordAt a b` is the order at a used place over `x = a` with `y(0) = b`. -/
lemma ordAt_place {a b : C} (hα : (Pk (C := C) inp).eval a ≠ 0) (_hb : b ≠ 0)
    (hb2 : b ^ 2 = (Pk (C := C) inp).eval a) (w : L) :
    ∃ q : Place inp C, IsUsed hc q ∧ q.s = κ a + T ∧ NN q.yp ∧ q.yp.coeff 0 = b ∧
      ordAt hc R a b w = (q.phi hc R w).order := by
  set r0 := PowerSeries.constantCoeff (sqrtPS ((taylor a (Pk (C := C) inp) : C[X]) :
    PowerSeries C) (by rw [ofPS_coe_constantCoeff, taylor_coeff_zero]; exact hα))
  have hy1 : (place1 hc a hα).yp.coeff 0 = r0 := ofPS_coeff_zero _
  have hr2 : r0 ^ 2 = (Pk (C := C) inp).eval a := by
    have := congrArg PowerSeries.constantCoeff (sqrtPS_sq ((taylor a (Pk (C := C) inp) : C[X]) :
      PowerSeries C) (by rw [ofPS_coe_constantCoeff, taylor_coeff_zero]; exact hα))
    have hG : PowerSeries.constantCoeff ((taylor a (Pk (C := C) inp) : C[X]) : PowerSeries C) =
        (Pk (C := C) inp).eval a := by rw [ofPS_coe_constantCoeff, taylor_coeff_zero]
    rw [map_pow] at this
    exact this.trans hG
  have hu1 : IsUsed hc (place1 hc a hα) := Or.inl (Or.inl ⟨a, hα, rfl⟩)
  have hnn : NN (place1 hc a hα).yp := nn_ofPS _
  unfold ordAt
  rw [dite_eq_left hα]
  by_cases hr : r0 = b
  · refine ⟨place1 hc a hα, hu1, rfl, hnn, by rw [hy1, hr], ?_⟩
    rw [ite_eq_left hr]
  · refine ⟨(place1 hc a hα).neg, Or.inr ⟨_, Or.inl ⟨a, hα, rfl⟩, rfl⟩, rfl, nn_neg hnn, ?_, ?_⟩
    · change (-(place1 hc a hα).yp).coeff 0 = b
      rw [HahnSeries.coeff_neg, hy1]
      have : (r0 - b) * (r0 + b) = 0 := by linear_combination hr2 - hb2
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (sub_eq_zero.mp h) hr
      · linear_combination -h
    · rw [ite_eq_right hr]

/-- Every pole of `c_r` over `C` is some `σαᵢ`. -/
lemma pole_is_place {inp : HypInput} {c : TorCert} (h : checkTor inp c = true) [Fact (¬ IsSquare c.d)]
    (σ : QF c.d →+* C) {a : C} (ha : ((denQ (cr inp c)).map (algebraMap ℚ C)).eval a = 0) :
    ∃ pl ∈ c.places, a = σ pl.α := by
  classical
  have hdv : checkDivisor inp c = true := by
    simp only [checkTor, Bool.and_eq_true] at h; exact h.1.2
  simp only [checkDivisor, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hdv
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hlen⟩, hnd⟩, hall⟩ := hdv
  set dC := (denQ (cr inp c)).map (algebraMap ℚ C)
  have hdC0 : dC ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ C).injective).mpr (denQ_ne_zero _)
  set S := (c.places.map fun pl => σ pl.α).toFinset
  have hsub : S ⊆ dC.roots.toFinset := by
    intro x hx
    simp only [S, List.mem_toFinset, List.mem_map] at hx
    obtain ⟨pl, hpl, rfl⟩ := hx
    rw [Multiset.mem_toFinset, mem_roots hdC0, IsRoot, ← sigma_evDen, (hall pl hpl).1.1.1, map_zero]
  have hcard : S.card = c.places.length := by
    rw [List.toFinset_card_of_nodup]
    · simp
    · rw [show (c.places.map fun pl => σ pl.α) = (c.places.map (·.α)).map σ by simp [List.map_map]]
      exact hnd.map σ.injective
  have hle : dC.roots.toFinset.card ≤ S.card := by
    rw [hcard, hlen, ddeg_eq, ← natDegree_map_eq_of_injective (algebraMap ℚ C).injective]
    exact (Multiset.toFinset_card_le _).trans (card_roots' _)
  have heq := Finset.eq_of_subset_of_card_le hsub hle
  have : a ∈ dC.roots.toFinset := by rw [Multiset.mem_toFinset, mem_roots hdC0]; exact ha
  rw [← heq] at this
  simp only [S, List.mem_toFinset, List.mem_map] at this
  obtain ⟨pl, hpl, rfl⟩ := this
  exact ⟨pl, hpl, rfl⟩

end Tr

section U5

open Classical Tr

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

local notation "κ" => algebraMap C (LaurentSeries C)

/-- **U5 (Trager's step with nonzero residues).** On a checked certificate, in a realization over
`C` with `σ : ℚ(√d) → C`: if the source has an elementary integral (any constants), there are
`m ≥ 1` and `w ≠ 0` with `ord(w) = m·nᵢ` at `(σαᵢ, σβᵢ)`, `−m·nᵢ` at `(σαᵢ, −σβᵢ)`, and `0` at
every other place of stage 2a's family. -/
theorem trager_step {inp : HypInput} {c : TorCert} (h : checkTor inp c = true)
    (R : HypRealization inp C L) (σ : QF c.d →+* C)
    (he : HasElementaryIntegralAnyConstants L R.srcVal) :
    ∃ (m : ℕ) (w : L), 1 ≤ m ∧ w ≠ 0 ∧
      (∀ pl ∈ c.places,
        ordAt (checkTor_curve h)
          R (σ pl.α) (σ pl.β) w = m * pl.n ∧
        ordAt (checkTor_curve h)
          R (σ pl.α) (-σ pl.β) w = -(m * pl.n)) ∧
      (∀ q : Place inp C, IsUsed (checkTor_curve h) q →
        (∀ pl ∈ c.places, q.s ≠ algebraMap C (LaurentSeries C) (σ pl.α) + T) →
        (q.phi (checkTor_curve h) R w).order = 0) := by
  have := checkTor_fact h
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  have hc := checkTor_curve h
  have h' := h
  simp only [checkTor, checkTorCurve, Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨⟨⟨-, h3⟩, hs⟩, hdv⟩, -⟩ := h'
  have hdv' := hdv
  simp only [checkDivisor, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hdv'
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, he0⟩, -⟩, -⟩, -⟩, hall⟩ := hdv'
  -- the odd part, then `c_r/y`
  have hecr : HasElementaryIntegralAnyConstants L (R.ev (cr inp c) / R.y) := by
    rw [R.srcVal_eq hc hs] at he
    have hB := (hasElementaryIntegral_odd_iff hc R).2.mp he
    have hcr := hasElementaryIntegralAnyConstants_sub_deriv R (R.ev c.base.h * R.y) hB
    rwa [R.sub_deriv_eq_cr hc] at hcr
  -- Liouville (as in H5)
  obtain ⟨ι, _, cc, hcc, u, v, hf⟩ := liouville_anyConstants R.constantsAlgClosed hecr
  choose γ hγ using fun i => R.constants (cc i) (hcc i)
  set u' : ι → L := fun i => if u i = 0 then 1 else u i with hu'def
  have hu' : ∀ i, u' i ≠ 0 := fun i => by
    simp only [hu'def]; split_ifs with h
    · exact one_ne_zero
    · exact h
  have hlu : ∀ i, Differential.logDeriv (u' i) = Differential.logDeriv (u i) := fun i => by
    simp only [hu'def]; split_ifs with h
    · rw [h, Differential.logDeriv_one, Differential.logDeriv_zero]
    · rfl
  have hfF : R.ev (cr inp c) / R.y =
      ∑ i, algebraMap C L (γ i) * Differential.logDeriv (u' i) + v′ := by
    rw [hf]; congr 1; apply Finset.sum_congr rfl; intro i _
    rw [hlu i, hγ i]
  set ν : Place inp C → ι → ℤ := fun q i => (q.phi hc R (u' i)).order
  have hrel : ∀ q : Place inp C, q.res hc R (R.ev (cr inp c) / R.y) =
      ∑ i, γ i * ((ν q i : ℤ) : C) := fun q => by
    rw [hfF, Place.res_add, Place.res_deriv, add_zero, Place.res_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Place.res_const_mul]
    show _ * q.res hc R ((u' i)′ / u' i) = _
    rw [Place.res_logDeriv hc R q (hu' i)]
  -- the functional `λ` with `λ(σe) = 1`
  have hσe : σ c.e ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr he0
  let V := Submodule.span ℚ (insert (σ c.e) (Set.range γ))
  have hV : FiniteDimensional ℚ V :=
    FiniteDimensional.span_of_finite ℚ ((Set.finite_range γ).insert _)
  let eV : V := ⟨σ c.e, Submodule.subset_span (Set.mem_insert _ _)⟩
  let gV : ι → V := fun i => ⟨γ i, Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ V, φ eV ≠ 0 := by
    by_contra hall'
    push Not at hall'
    have := (Module.forall_dual_apply_eq_zero_iff ℚ eV).mp hall'
    exact hσe (congrArg Subtype.val this)
  set lam : Module.Dual ℚ V := (φ eV)⁻¹ • φ
  have hlam : lam eV = 1 := by simp [lam, hφ]
  -- a common denominator of the `λ(γᵢ)`
  obtain ⟨D, hD, hn⟩ := exists_common_den (Finset.univ (α := ι)) (fun i => lam (gV i))
  choose! n hn using hn
  have hnn : ∀ i, (n i : ℚ) = lam (gV i) * D := fun i => hn i (Finset.mem_univ _)
  set w : L := ∏ i, u' i ^ n i
  have hw : w ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hu' i)
  -- the order of `w` where the residue is `k·σe`
  have hord : ∀ (q : Place inp C) (k : ℤ),
      q.res hc R (R.ev (cr inp c) / R.y) = (k : C) * σ c.e →
      (q.phi hc R w).order = D * k := fun q k hk => by
    rw [map_prod, order_prod' _ _ fun i _ => by
      rw [map_zpow₀]; exact zpow_ne_zero _ ((_root_.map_ne_zero _).mpr (hu' i))]
    simp only [map_zpow₀]
    rw [Finset.sum_congr rfl fun i _ => order_zpow' ((_root_.map_ne_zero _).mpr (hu' i)) _]
    have hx : (∑ i, (ν q i : ℚ) • gV i : V) = (k : ℚ) • eV := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, Rat.smul_def, eV, gV]
      push_cast
      rw [← hk, hrel q]
      apply Finset.sum_congr rfl; intro i _; ring
    have := congrArg lam hx
    simp only [map_sum, map_smul, smul_eq_mul, hlam, mul_one] at this
    have : ((∑ i, n i * ν q i : ℤ) : ℚ) = D * k := by
      push_cast
      rw [Finset.sum_congr rfl fun i _ => by rw [hnn i], ← this, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
    exact_mod_cast this
  refine ⟨D, w, hD, hw, ?_, ?_⟩
  · -- the listed places
    intro pl hpl
    obtain ⟨⟨⟨hα0, hβ0⟩, hβ2⟩, hres⟩ := hall pl hpl
    have hPσ : (σ pl.β) ^ 2 = (Pk (C := C) inp).eval (σ pl.α) := by
      rw [Pk, ← sigma_evNum, ← hβ2, map_pow]
    have hσβ : σ pl.β ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hβ0
    have hPα : (Pk (C := C) inp).eval (σ pl.α) ≠ 0 := by rw [← hPσ]; exact pow_ne_zero 2 hσβ
    have hden : ((denQ (cr inp c)).map (algebraMap ℚ C)).eval (σ pl.α) = 0 := by
      rw [← sigma_evDen, hα0, map_zero]
    have hsep := (denQ_separable h).map (f := algebraMap ℚ C)
    have hden' : (derivative ((denQ (cr inp c)).map (algebraMap ℚ C))).eval (σ pl.α) ≠ 0 := by
      have := hsep.aeval_derivative_ne_zero (x := σ pl.α) (by simpa [Polynomial.aeval_def] using hden)
      simpa [Polynomial.aeval_def] using this
    have hnum : ((numQ (cr inp c)).map (algebraMap ℚ C)).eval (σ pl.α) =
        (pl.n : C) * σ c.e *
          (derivative ((denQ (cr inp c)).map (algebraMap ℚ C))).eval (σ pl.α) * σ pl.β := by
      rw [← sigma_evNum, hres, ← sigma_evDen']; simp
    have hside : ∀ b : C, (b = σ pl.β ∨ b = -σ pl.β) →
        ordAt (checkTor_curve h) R (σ pl.α) b w =
          D * (if b = σ pl.β then pl.n else -pl.n) := by
      intro b hb
      have hb0 : b ≠ 0 := by rcases hb with rfl | rfl; exacts [hσβ, neg_ne_zero.mpr hσβ]
      have hb2 : b ^ 2 = (Pk (C := C) inp).eval (σ pl.α) := by
        rcases hb with rfl | rfl; exacts [hPσ, by rw [neg_sq, hPσ]]
      obtain ⟨q, -, hqs, hqn, hq0, hq⟩ := ordAt_place (hc := hc) (R := R) hPα hb0 hb2 w
      rw [hq]
      apply hord
      rw [((res_kind1 (hc := hc) (R := R) (cr inp c) hqs hqn (by rw [hq0]; exact hb0)).2 hden hden'),
        hnum, hq0]
      rcases hb with rfl | rfl
      · rw [ite_eq_left rfl]; field_simp
      · rw [ite_eq_right (fun h => hσβ (by linear_combination -h / 2))]; push_cast; field_simp
    refine ⟨?_, ?_⟩
    · rw [hside _ (Or.inl rfl), ite_eq_left rfl]
    · rw [hside _ (Or.inr rfl), ite_eq_right (fun h => hσβ (by linear_combination -h / 2))]; ring
  · -- every other place: residue `0`
    intro q hq hne
    rw [hord q 0 ?_]
    · simp
    rw [Int.cast_zero, zero_mul]
    rcases used_kind hc h3 hq with ⟨α, hK⟩ | ⟨α, hK⟩ | hK
    · have hs1 := hK.1
      refine (res_kind1 (hc := hc) (R := R) (cr inp c) hs1 (kind1_nn hK).2 (kind1_y0 hK)).1 ?_
      intro h0
      obtain ⟨pl, hpl, rfl⟩ := pole_is_place h σ h0
      exact hne pl hpl hs1
    · -- ramified: `q` is `place2` or its sign change
      rcases hq with hq | ⟨p, hp, rfl⟩
      · rcases hq with ⟨α', hα', rfl⟩ | ⟨α', hα', rfl⟩ | ⟨-, rfl⟩ | ⟨he, -, -, -⟩
        · exfalso
          have h0 := kind2_y0 hK
          change ((ofPowerSeries ℤ C) (sqrtPS _ _)).coeff 0 = 0 at h0
          rw [ofPS_coeff_zero] at h0
          exact sqrtPS_constantCoeff _ _ h0
        · exact res_place2 hc R α' hα' _
        · exfalso
          have := ptc_kind2 hK
          rw [ptc_kind3 (place3_kind (hc := hc) h3)] at this
          simp at this
        · exfalso; rw [h3] at he; exact absurd he (by decide)
      · rw [Place.res_neg_cy]
        rcases hp with ⟨α', hα', rfl⟩ | ⟨α', hα', rfl⟩ | ⟨-, rfl⟩ | ⟨he, -, -, -⟩
        · exfalso
          have := kind2_y0 hK
          change (-((ofPowerSeries ℤ C) (sqrtPS _ _))).coeff 0 = 0 at this
          rw [HahnSeries.coeff_neg, neg_eq_zero, ofPS_coeff_zero] at this
          exact sqrtPS_constantCoeff _ _ this
        · rw [res_place2 hc R α' hα' _, neg_zero]
        · exfalso
          have := ptc_kind2 hK
          rw [ptc_kind3 (q := (place3 hc).neg) (kind3_neg (place3_kind (hc := hc) h3))] at this
          simp at this
        · exfalso; rw [h3] at he; exact absurd he (by decide)
    · rcases hq with hq | ⟨p, hp, rfl⟩
      · rcases hq with ⟨α', hα', rfl⟩ | ⟨α', hα', rfl⟩ | ⟨ho, rfl⟩ | ⟨he, -, -, -⟩
        · exfalso
          have := ptc_kind1 (q := place1 hc α' hα') ⟨rfl, _, rfl, sqrtPS_constantCoeff _ _⟩
          rw [ptc_kind3 hK] at this; simp at this
        · exfalso
          have := ptc_kind2 (q := place2 hc α' hα') ⟨rfl, _, rfl⟩
          rw [ptc_kind3 hK] at this; simp at this
        · exact res_place3 hc R ho _
        · exfalso; rw [h3] at he; exact absurd he (by decide)
      · rw [Place.res_neg_cy]
        rcases hp with ⟨α', hα', rfl⟩ | ⟨α', hα', rfl⟩ | ⟨ho, rfl⟩ | ⟨he, -, -, -⟩
        · exfalso
          have := ptc_kind1 (q := (place1 hc α' hα').neg)
            (kind1_neg ⟨rfl, _, rfl, sqrtPS_constantCoeff _ _⟩)
          rw [ptc_kind3 hK] at this; simp at this
        · exfalso
          have := ptc_kind2 (q := (place2 hc α' hα').neg) (kind2_neg ⟨rfl, _, rfl⟩)
          rw [ptc_kind3 hK] at this; simp at this
        · rw [res_place3 hc R ho _, neg_zero]
        · exfalso; rw [h3] at he; exact absurd he (by decide)

end U5

end Risch.Tor
