import Risch.AlgC.M1.DescentCoord

/-!
# ADR 0054 stage M1g-b: M1-S25b and M1-S25's descent at infinity

* `exists_dplace_inf`: a place of `L` at infinity (Super's `placeI` for `T`): `x = t^{−n}`,
  `y = t^{−d}·H(tⁿ)`, so `ord x = −n`, `ord y = −d`.
* `dplace_over_inf`: it lies over the infinite place (`dplace_over`; `infPlace_unique`).
* **M1-S25b `dplace_surj`**: finite places by `dplace_of_emb` at an embedding of the residue field
  (`IsAlgClosed.lift`), the infinite place by `dplace_over_inf`.
* `cl_inf` (M1-S25-4): CL at infinity. The terms `bₖ(x)·yᵏ` have orders `−n·deg bₖ − d·k`, distinct
  mod `n` (`orderTop_cmp_inf`), and by linear independence over `ℚ` the top coefficients of
  `Σⱼ βⱼ·cⱼₖ` do not cancel.
-/

open Polynomial CompPoly Risch Risch.Hyp Risch.GC Risch.GCInt Risch.G5 Laurent IsDedekindDomain
open scoped Differential

namespace Risch.AlgC.M1

section Inf
variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

local notation "ι" => algebraMap Ck[X] (RatFunc Ck)

lemma revTck_cc {T : PQ} (hT0 : tCk (Ck := Ck) T ≠ 0) :
    PowerSeries.constantCoeff ((reverse (tCk (Ck := Ck) T) : Ck[X]) : PowerSeries Ck) ≠ 0 := by
  rw [ofPS_coe_constantCoeff, coeff_zero_reverse, ne_eq, Polynomial.leadingCoeff_eq_zero]
  exact hT0

/-- **A place of `L` at infinity** (Super's `placeI`): `x = t^{−n}`, `y = t^{−d}·H(tⁿ)`. -/
lemma exists_dplace_inf (hS : superM1 inp.C = true) (R : AlgReal inp Ck L) {T : PQ}
    (hT : superF inp.C = some T) :
    ∃ q : DPlace Ck L, q.φ R.x ≠ 0 ∧ (q.φ R.x).order = -(inp.C.n : ℤ) ∧ q.φ R.y ≠ 0 ∧
      (q.φ R.y).order = -((tCk (Ck := Ck) T).natDegree : ℤ) := by
  obtain ⟨T', hTT, hn2, hd2, -⟩ := infData_facts hS
  have hn : 0 < inp.C.n := by omega
  have hTe : T' = T := Option.some.inj (hTT.symm.trans hT)
  subst hTe
  have hT0 : tCk (Ck := Ck) T' ≠ 0 := by
    obtain ⟨T'', hT'', hsq⟩ := squarefree_of_superM1 hS
    have : T'' = T' := Option.some.inj (hT''.symm.trans hT)
    rw [this] at hsq
    exact squarefree_map_of_separable ((PerfectField.separable_iff_squarefree).2 hsq) |>.ne_zero
  set d := (tCk (Ck := Ck) T').natDegree
  set s : LaurentSeries Ck := Risch.Super.powN hn T⁻¹ with hs
  have hsT : IsTransc s := Risch.Super.isTransc_powN hn isTransc_inv
  set H := HahnSeries.ofPowerSeries ℤ Ck (Risch.Super.rootPS hn _ (revTck_cc hT0)) with hH
  set Y : LaurentSeries Ck := (T⁻¹) ^ d * Risch.Super.powN hn H with hY
  have hYn : Y ^ inp.C.n = expand s hsT (ι (tCk T')) := by
    rw [Risch.Super.expand_powN hn isTransc_inv, expand_algebraMap, aeval_inv, kap_eq, hY, hH, mul_pow,
      ← map_pow, ← map_pow, Risch.Super.rootPS_pow, map_mul, map_pow, map_inv₀, Risch.Super.powN_T, inv_pow,
      inv_pow, inv_pow, ← pow_mul, ← pow_mul]
    ring
  obtain ⟨φ, hφ, hφy⟩ := exists_lift hS R hT s hsT Y hYn
  have hsne : s ≠ 0 := by
    rw [hs, map_inv₀, Risch.Super.powN_T]; exact inv_ne_zero (pow_ne_zero _ T_ne_zero)
  have hso : s.order = -(inp.C.n : ℤ) := by
    rw [hs, map_inv₀, Risch.Super.powN_T, ← inv_pow, order_T_inv_pow]
  have hld : ld s ≠ 0 := by
    have := orderTop_ld (f := s) (o := -(inp.C.n : ℤ)) (by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hsne, hso]) (by omega)
    intro h0; rw [h0, HahnSeries.orderTop_zero] at this; exact WithTop.top_ne_coe this
  refine ⟨dplaceOf φ s (fun k => by rw [← R.ψ_C, hφ, Hyp.expand_C, Risch.GCInt.C_eq_algebraMap'])
    hld (lift_deriv hS R hT s hsT Y hYn φ hφ hφy), ?_, ?_, ?_, ?_⟩
  · show φ R.x ≠ 0
    rw [← R.ψ_X, hφ, Hyp.expand_X]; exact hsne
  · show (φ R.x).order = _
    rw [← R.ψ_X, hφ, Hyp.expand_X, hso]
  · show φ R.y ≠ 0
    intro h0
    have : Y ^ inp.C.n = 0 := by rw [← hφy, h0, zero_pow hn.ne']
    rw [hYn] at this
    exact (_root_.map_ne_zero _).2 (RatFunc.algebraMap_ne_zero hT0) this
  · show (φ R.y).order = _
    have hH0 : H ≠ 0 ∧ H.order = 0 := by
      have hc : H.coeff 0 ≠ 0 := by
        rw [hH, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, Risch.GC.coeff_ofPS_nat,
          PowerSeries.coeff_zero_eq_constantCoeff]
        exact Risch.Super.rootPS_constantCoeff hn _ (revTck_cc hT0)
      have hne : H ≠ 0 := fun h0 => hc (by rw [h0]; rfl)
      refine ⟨hne, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc) ?_⟩
      have h1 : (0 : WithTop ℤ) ≤ H.orderTop :=
        (Risch.GC.le_orderTop_iff_coeff _ 0).2 fun i hi => Risch.GC.coeff_ofPS_neg _ hi
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne] at h1
      exact_mod_cast h1
    have hP0 : Risch.Super.powN hn H ≠ 0 := (_root_.map_ne_zero _).2 hH0.1
    rw [hφy, hY, HahnSeries.order_mul (pow_ne_zero _ (inv_ne_zero T_ne_zero)) hP0, order_T_inv_pow,
      Risch.Super.order_powN hn hH0.1, hH0.2, mul_zero, add_zero]

/-- The place of `L` at infinity lies over the (unique) infinite place. -/
lemma dplace_over_inf (hS : superM1 inp.C = true) [Fact (Irreducible inp.C.toPolyK)] (R : AlgReal inp Ck L)
    (w : InfPlace inp.C) (q : DPlace Ck L) (hx0 : q.φ R.x ≠ 0) (hxo : (q.φ R.x).order < 0) :
    ∃ e : ℕ, DOver R q (.inr w) e := by
  obtain ⟨T, hT, hn2, hd2, hgcd, -⟩ := infData_facts hS
  have hxF : xF inp.C ≠ 0 := by
    rw [xF_eq_algebraMap]; intro h0
    exact X_ne_zero (algebraMap_injective inp.C (h0.trans (map_zero _).symm))
  obtain ⟨P, e, hPe⟩ := dplace_over hS Ck L R q ⟨xF inp.C, hxF, by rw [embR_x]; omega⟩
  rcases P with v | w'
  · exfalso
    have h := order_x_nonneg R q v e hPe.2
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx0] at h
    have := WithTop.coe_le_coe.1 h
    omega
  · have : w' = w := infPlace_unique inp.C T hT hgcd (gwOf T) (gwOf_bezout hS hT) w' w
    subst this
    exact ⟨e, hPe⟩

set_option synthInstance.maxHeartbeats 200000 in
open Risch.GCInt in
/-- **M1-S25b (surjectivity; review M-1 item 2).** Every place of `FF C` has a place of `L` over it
(`DOver`, which fixes the index `e`: orders of elements of `FF C` scale by `e`). -/
theorem dplace_surj {inp : AlgInput} (hS : superM1 inp.C = true) [Fact (Irreducible inp.C.toPolyK)]
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (P : Place inp.C) :
    ∃ (q : DPlace Ck L) (e : ℕ), DOver R q P e := by
  rcases P with v | w
  · haveI := v.isMaximal
    letI : Field (OC inp.C ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    have : Algebra.FiniteType ℚ (OC inp.C) :=
      Algebra.FiniteType.trans (S := ℚ[X]) inferInstance inferInstance
    have : Algebra.FiniteType ℚ (OC inp.C ⧸ v.asIdeal) :=
      Algebra.FiniteType.trans (S := OC inp.C) inferInstance inferInstance
    have : Module.Finite ℚ (OC inp.C ⧸ v.asIdeal) :=
      finite_of_finite_type_of_isJacobsonRing ℚ (OC inp.C ⧸ v.asIdeal)
    have : Algebra.IsAlgebraic ℚ (OC inp.C ⧸ v.asIdeal) := Algebra.IsAlgebraic.of_finite ℚ _
    obtain ⟨q, e, hD, -⟩ := dplace_of_emb hS R v (IsAlgClosed.lift : (OC inp.C ⧸ v.asIdeal) →ₐ[ℚ] Ck)
    exact ⟨q, e, hD⟩
  · obtain ⟨T, hT, hn2, -⟩ := infData_facts hS
    obtain ⟨q, hx0, hxo, -⟩ := exists_dplace_inf hS R hT
    obtain ⟨e, he⟩ := dplace_over_inf hS R w q hx0 (by rw [hxo]; omega)
    exact ⟨q, e, he⟩

lemma orderTop_term_inf {n d : ℕ} (hn : 0 < n) {s Y : LaurentSeries Ck}
    (hs : s.orderTop = ((-(n : ℤ) : ℤ) : WithTop ℤ)) (hY : Y.orderTop = ((-(d : ℤ) : ℤ) : WithTop ℤ))
    {q : Ck[X]} (hq : q ≠ 0) (k : ℕ) :
    (aeval s q * Y ^ k).orderTop = ((-(n : ℤ) * q.natDegree - d * k : ℤ) : WithTop ℤ) := by
  rw [HahnSeries.orderTop_mul, orderTop_aeval_neg (by exact_mod_cast hn) hs hq, ← zpow_natCast,
    Risch.GC.orderTop_zpow hY, ← WithTop.coe_add]
  congr 1; ring

/-- **Orders at infinity**: the terms `bₖ(x)·yᵏ` have orders `−n·deg bₖ − d·k`, distinct mod `n`,
so a sum whose coordinates have degrees `≤` those of `B` has order `≥` that of `Σ Bₖ yᵏ`. -/
lemma orderTop_cmp_inf {n d : ℕ} (hn : 0 < n) (hcop : Nat.Coprime n d) {s Y : LaurentSeries Ck}
    (hs : s.orderTop = ((-(n : ℤ) : ℤ) : WithTop ℤ)) (hY : Y.orderTop = ((-(d : ℤ) : ℤ) : WithTop ℤ))
    (B w : Fin n → Ck[X]) (hB : ∃ k, B k ≠ 0)
    (hBw : ∀ k, w k ≠ 0 → B k ≠ 0 ∧ (w k).natDegree ≤ (B k).natDegree) :
    (∑ k, aeval s (B k) * Y ^ (k : ℕ)).orderTop ≤ (∑ k, aeval s (w k) * Y ^ (k : ℕ)).orderTop := by
  classical
  set S := Finset.univ.filter fun k : Fin n => B k ≠ 0 with hS
  obtain ⟨k0, hk0⟩ := hB
  have hk0S : k0 ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hk0⟩
  set o : Fin n → ℤ := fun k => -(n : ℤ) * (B k).natDegree - d * k with ho
  obtain ⟨k1, hk1S, hk1⟩ := S.exists_min_image o ⟨k0, hk0S⟩
  have hk1B : B k1 ≠ 0 := (Finset.mem_filter.1 hk1S).2
  have hBo : (∑ k, aeval s (B k) * Y ^ (k : ℕ)).orderTop = o k1 := by
    refine orderTop_sum_eq _ _ (Finset.mem_univ k1) (orderTop_term_inf hn hs hY hk1B k1) fun k _ hkk1 => ?_
    by_cases hBk : B k = 0
    · rw [hBk, map_zero, zero_mul, HahnSeries.orderTop_zero]; exact WithTop.coe_lt_top _
    rw [orderTop_term_inf hn hs hY hBk k, WithTop.coe_lt_coe]
    have hle := hk1 k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hBk⟩)
    refine lt_of_le_of_ne hle fun heq => hkk1 ?_
    -- equal orders force equal indices
    have h1 : (d : ℤ) * ((k : ℤ) - k1) = (n : ℤ) * ((B k1).natDegree - (B k).natDegree) := by
      simp only [ho] at heq; linarith
    have h2 : (n : ℤ) ∣ (d : ℤ) * ((k : ℤ) - k1) := ⟨_, h1⟩
    have h3 : (n : ℤ) ∣ ((k : ℤ) - k1) :=
      (Int.isCoprime_iff_gcd_eq_one.2 (by simpa [Int.gcd] using hcop)).dvd_of_dvd_mul_left h2
    have h4 : (k : ℤ) - k1 = 0 := Int.eq_zero_of_abs_lt_dvd h3 (abs_lt.mpr ⟨by omega, by omega⟩)
    exact Fin.ext (by omega)
  rw [hBo]
  refine Risch.GC.Key.le_orderTop_sum _ _ _ fun k _ => ?_
  by_cases hwk : w k = 0
  · rw [hwk, map_zero, zero_mul, HahnSeries.orderTop_zero]; exact le_top
  obtain ⟨hBk, hdeg⟩ := hBw k hwk
  rw [orderTop_term_inf hn hs hY hwk k, WithTop.coe_le_coe]
  have hle := hk1 k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hBk⟩)
  simp only [ho] at hle ⊢
  have : (n : ℤ) * (w k).natDegree ≤ (n : ℤ) * (B k).natDegree :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hdeg) (by positivity)
  linarith

/-- **M1-S25-4 (CL at the infinite place).** If `u = Σ βⱼ·aⱼ` (`βⱼ` linearly independent over `ℚ`,
`aⱼ = Σₖ cⱼₖ(x) yᵏ` with `cⱼₖ ∈ ℚ[x]`) has order `≥ e·κ` at every place of `L` over `P∞`, every `aⱼ`
has order `≥ κ` at `P∞`: the top coefficients of `Σⱼ βⱼ cⱼₖ` cannot cancel, so its degree bounds
every `deg cⱼₖ` (`orderTop_cmp_inf`). -/
theorem cl_inf (hS : superM1 inp.C = true) [Fact (Irreducible inp.C.toPolyK)] (R : AlgReal inp Ck L)
    (w : InfPlace inp.C) {r : ℕ} (β : Fin r → Ck) (hβ : LinearIndependent ℚ β)
    (c : Fin r → Fin inp.C.n → ℚ[X]) (κ : ℤ)
    (hu : ∑ j, algebraMap Ck L (β j) * embR R (∑ k, algebraMap (RatFunc ℚ) (FF inp.C)
      (algebraMap ℚ[X] (RatFunc ℚ) (c j k)) * yF inp.C ^ (k : ℕ)) ≠ 0)
    (h : ∀ (q : DPlace Ck L) (e : ℕ), DOver R q (.inr w) e →
      (e : ℤ) * κ ≤ (q.φ (∑ j, algebraMap Ck L (β j) * embR R (∑ k, algebraMap (RatFunc ℚ) (FF inp.C)
        (algebraMap ℚ[X] (RatFunc ℚ) (c j k)) * yF inp.C ^ (k : ℕ)))).order) :
    ∀ j, Place.val inp.C (.inr w) (∑ k, algebraMap (RatFunc ℚ) (FF inp.C)
      (algebraMap ℚ[X] (RatFunc ℚ) (c j k)) * yF inp.C ^ (k : ℕ)) ≤ WithZero.exp (-κ) := by
  classical
  obtain ⟨T, hT, hn2, hd2, hgcd, -⟩ := infData_facts hS
  have hn : 0 < inp.C.n := by omega
  obtain ⟨q, hx0, hxo, hy0, hyo⟩ := exists_dplace_inf hS R hT
  obtain ⟨e, hD⟩ := dplace_over_inf hS R w q hx0 (by rw [hxo]; omega)
  set a : Fin r → FF inp.C := fun j => ∑ k, algebraMap (RatFunc ℚ) (FF inp.C)
      (algebraMap ℚ[X] (RatFunc ℚ) (c j k)) * yF inp.C ^ (k : ℕ) with ha
  set s := q.φ R.x
  set Y := q.φ R.y
  have hs : s.orderTop = ((-(inp.C.n : ℤ) : ℤ) : WithTop ℤ) := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx0, hxo]
  have hdeg : (tCk (Ck := Ck) T).natDegree = T.natDegree := by
    rw [tCk, Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ Ck).injective,
      CPolynomial.natDegree_toPoly]
  have hY : Y.orderTop = ((-((tCk (Ck := Ck) T).natDegree : ℤ) : ℤ) : WithTop ℤ) := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hy0, hyo]
  have hcop : Nat.Coprime inp.C.n (tCk (Ck := Ck) T).natDegree := by rw [hdeg]; exact hgcd
  set mC : ℚ[X] → Ck[X] := Polynomial.map (algebraMap ℚ Ck)
  have haev : ∀ f : ℚ[X], aeval s f = aeval s (mC f) := fun f => by
    rw [aeval_def, aeval_def, eval₂_map]; congr 1; exact RingHom.ext_rat _ _
  have hφa : ∀ j, q.φ (embR R (a j)) = ∑ k, aeval s (mC (c j k)) * Y ^ (k : ℕ) := fun j => by
    rw [ha, phi_embR_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [haev]
  set B : Fin inp.C.n → Ck[X] := fun k => ∑ j, Polynomial.C (β j) * mC (c j k) with hB
  have hφZ : q.φ (∑ j, algebraMap Ck L (β j) * embR R (a j)) = ∑ k, aeval s (B k) * Y ^ (k : ℕ) := by
    rw [map_sum]
    simp_rw [map_mul, q.φ_C, hφa, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hB, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, aeval_C, ← Risch.GCInt.C_eq_algebraMap']; ring
  have hZ0 : q.φ (∑ j, algebraMap Ck L (β j) * embR R (a j)) ≠ 0 := (_root_.map_ne_zero _).2 hu
  -- `deg Bₖ ≥ deg cⱼₖ` by linear independence
  have hBw : ∀ j k, mC (c j k) ≠ 0 → B k ≠ 0 ∧ (mC (c j k)).natDegree ≤ (B k).natDegree := by
    intro j k hc
    have hc' : c j k ≠ 0 := fun h0 => hc (by rw [h0]; exact Polynomial.map_zero _)
    set m := (c j k).natDegree
    have hcoef : ∀ m', (B k).coeff m' = ∑ j', (c j' k).coeff m' • β j' := fun m' => by
      rw [hB, Polynomial.finset_sum_coeff]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, Algebra.smul_def, mul_comm]
    have hm : (B k).coeff m ≠ 0 := by
      intro h0
      rw [hcoef] at h0
      have := (Fintype.linearIndependent_iff.1 hβ) _ h0 j
      exact hc' (Polynomial.leadingCoeff_eq_zero.1 this)
    refine ⟨fun h0 => hm (by rw [h0, Polynomial.coeff_zero]), ?_⟩
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ Ck).injective]
    exact Polynomial.le_natDegree_of_ne_zero hm
  have hBne : ∃ k, B k ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hZ0
    rw [hφZ]
    exact Finset.sum_eq_zero fun k _ => by rw [hno k, map_zero, zero_mul]
  intro j
  by_cases haj : a j = 0
  · show Place.val inp.C (.inr w) (a j) ≤ _
    rw [haj]; simp only [Place.val, map_zero]; exact zero_le
  have hcmp := orderTop_cmp_inf hn hcop hs hY B (fun k => mC (c j k)) hBne (hBw j)
  rw [← hφZ, ← hφa j] at hcmp
  have hφaj : q.φ (embR R (a j)) ≠ 0 := (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 haj)
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hZ0, ← HahnSeries.order_eq_orderTop_of_ne_zero hφaj,
    WithTop.coe_le_coe] at hcmp
  have hle := h q e hD
  have hvne : Place.val inp.C (.inr w) (a j) ≠ 0 := by
    simp only [Place.val]; exact (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 haj)
  have hord := hD.2 (a j) (-WithZero.log (Place.val inp.C (.inr w) (a j))) haj
    (by rw [neg_neg, WithZero.exp_log hvne])
  show Place.val inp.C (.inr w) (a j) ≤ _
  rw [← WithZero.exp_log hvne, WithZero.exp_le_exp]
  have he1 : (1 : ℤ) ≤ e := by exact_mod_cast hD.1
  have : (e : ℤ) * κ ≤ (e : ℤ) * (-WithZero.log (Place.val inp.C (.inr w) (a j))) := by
    rw [← hord]; exact le_trans hle hcmp
  have := le_of_mul_le_mul_left this (by omega)
  linarith
end Inf
end Risch.AlgC.M1
