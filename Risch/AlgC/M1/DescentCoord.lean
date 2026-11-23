import Risch.AlgC.M1.DescentFin

/-!
# ADR 0054 stage M1g-b: M1-S25c and M1-S25d (polynomial coordinates)

* `coord_poly` (M1-S25-1): an element of `L` with order `≥ 0` at every place where `x` has order
  `≥ 0` is `Σ bₖ(x)·yᵏ` with `bₖ ∈ Ck[x]`. At an unramified `x = α` the `n` places through `(α, ζʲη)`
  (`PtData.rot`) isolate each coordinate (`coord_noPole_unram`, the rotation sum); at a ramified
  `x = α` the terms have orders `n·o + k`, distinct mod `n` (`coord_noPole_ram`); a rational function
  without finite poles is a polynomial (`ratFunc_poly`).
* **M1-S25c `powB_integral_Ck`**: integral over `Ck[x]` gives order `≥ 0` wherever `x` has
  (`order_nonneg_of_integral`, the leading term of a monic equation), then `coord_poly`.
* **M1-S25d `integral_of_orders`**: `coord_poly`, and `y` is integral (`yⁿ = T(x)`).
-/

open Polynomial CompPoly Risch Risch.Hyp Risch.GC Risch.GCInt Risch.G5 Laurent
open scoped Differential

namespace Risch.AlgC.M1

section Poly
variable {C : Type} [Field C] [IsAlgClosed C] [CharZero C]

/-- A rational function without finite poles is a polynomial (the first half of `ratFunc_const`). -/
lemma ratFunc_poly (a : RatFunc C)
    (hfin : ∀ α : C, a ≠ 0 → 0 ≤ (expand _ (isTransc_shift α) a).order) :
    ∃ p : C[X], a = algebraMap C[X] (RatFunc C) p := by
  by_cases ha : a = 0
  · exact ⟨0, by rw [ha, map_zero]⟩
  set n := a.num
  set d := a.denom
  have hd0 : d ≠ 0 := RatFunc.denom_ne_zero a
  have hn0 : n ≠ 0 := RatFunc.num_ne_zero ha
  have hcop : IsCoprime n d := RatFunc.isCoprime_num_denom a
  have hae : a = algebraMap C[X] (RatFunc C) n / algebraMap C[X] (RatFunc C) d :=
    (RatFunc.num_div_denom a).symm
  have hd : d.natDegree = 0 := by
    by_contra hdeg
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root d (by
      rw [Polynomial.degree_eq_natDegree hd0]; exact_mod_cast hdeg)
    have hnα : n.eval α ≠ 0 := by
      intro h0
      have h1 : X - Polynomial.C α ∣ n := dvd_iff_isRoot.mpr h0
      have h2 : X - Polynomial.C α ∣ d := dvd_iff_isRoot.mpr hα
      exact not_isUnit_X_sub_C α (hcop.isUnit_of_dvd' h1 h2)
    have h := hfin α ha
    rw [hae, map_div₀, expand_shift_poly, expand_shift_poly] at h
    have htd : taylor α d ≠ 0 := fun h0 => hd0 (taylor_injective α (by rw [h0, map_zero]))
    have hkn := order_kap_eq_zero (q := taylor α n) (by rwa [taylor_coeff_zero])
    have hkd := order_kap_pos htd (by rw [taylor_coeff_zero]; exact hα)
    rw [order_div (kap_ne_zero fun h0 => hn0 (taylor_injective α (by rw [h0, map_zero])))
      (kap_ne_zero htd), hkn] at h
    omega
  have hd1 : d = 1 := (RatFunc.monic_denom a).natDegree_eq_zero.mp hd
  exact ⟨n, by rw [hae, hd1, map_one, div_one]⟩
end Poly

section Pts
variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

local notation "ι" => algebraMap Ck[X] (RatFunc Ck)

/-- The `DPlace` of given point data. -/
lemma dplace_of_pt (hS : superM1 inp.C = true) (R : AlgReal inp Ck L) {T : PQ}
    (hT : superF inp.C = some T) {α β : Ck} (D : PtData inp.C.n (tCk T) α β) :
    ∃ q : DPlace Ck L, (∀ W, q.φ (R.ψ W) = expand D.s D.hs W) ∧ q.φ R.y = D.Y := by
  obtain ⟨φ, hφ, hφy⟩ := exists_lift hS R hT D.s D.hs D.Y D.hY
  exact ⟨dplaceOf φ D.s (fun k => by rw [← R.ψ_C, hφ, Hyp.expand_C, Risch.GCInt.C_eq_algebraMap'])
    (ld_ne_zero_of_order D.he D.hse) (lift_deriv hS R hT D.s D.hs D.Y D.hY φ hφ hφy), hφ, hφy⟩

/-- Point data rotated by an `n`-th root of unity. -/
noncomputable def PtData.rot {n : ℕ} {Tc : Ck[X]} {α β : Ck} (D : PtData n Tc α β) (ω : Ck)
    (hω : ω ^ n = 1) : PtData n Tc α (ω * β) where
  s := D.s
  hs := D.hs
  Y := HahnSeries.C ω * D.Y
  hY := by rw [mul_pow, ← map_pow, hω, map_one, one_mul, D.hY]
  e := D.e
  he := D.he
  hse := D.hse
  hY0 := by
    rw [HahnSeries.orderTop_mul]
    simpa using add_le_add (orderTop_C ω) D.hY0
  hYc := by rw [coeff_zero_mul (orderTop_C ω) D.hY0, (nn_C ω).2, D.hYc]


lemma NN_C' (c : Ck) : NN (HahnSeries.C c : LaurentSeries Ck) := by
  by_cases hc : c = 0
  · left; rw [hc, map_zero]
  · right; rw [HahnSeries.order_C]

lemma NN_sum' {I : Type*} (t : Finset I) (g : I → LaurentSeries Ck) (hg : ∀ i ∈ t, NN (g i)) :
    NN (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => left; rfl
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact NN_add (hg a (Finset.mem_insert_self a t)) (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

lemma NN_of_order {f : LaurentSeries Ck} (h : 0 ≤ f.order) : NN f := Or.inr h

lemma geom_root_sum {n : ℕ} (hn : 0 < n) {ζ : Ck} (hζ : IsPrimitiveRoot ζ n) (m : ℕ) :
    ∑ j ∈ Finset.range n, (ζ ^ m) ^ j = if n ∣ m then (n : Ck) else 0 := by
  split_ifs with hm
  · obtain ⟨c, rfl⟩ := hm
    rw [pow_mul, hζ.pow_eq_one, one_pow]; simp
  · have h1 : ζ ^ m ≠ 1 := fun h => hm ((hζ.pow_eq_one_iff_dvd m).1 h)
    rw [geom_sum_eq h1, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self, zero_div]

/-- **Coordinates without poles at an unramified `x = α`** (the rotation sum). -/
lemma coord_noPole_unram (hS : superM1 inp.C = true) (R : AlgReal inp Ck L) {T : PQ}
    (hT : superF inp.C = some T) (W : ℕ → RatFunc Ck) (z : L)
    (hzW : z = ∑ k ∈ Finset.range inp.C.n, R.ψ (W k) * R.y ^ k)
    (hz : ∀ q : DPlace Ck L, 0 ≤ (q.φ R.x).order → 0 ≤ (q.φ z).order)
    (α : Ck) (hα : (tCk (Ck := Ck) T).eval α ≠ 0) :
    ∀ k0 < inp.C.n, W k0 ≠ 0 → 0 ≤ (expand _ (isTransc_shift α) (W k0)).order := by
  classical
  obtain ⟨T', hTT, hn2, -⟩ := infData_facts hS
  have hn : 0 < inp.C.n := by omega
  obtain ⟨η0, hη0⟩ := IsAlgClosed.exists_pow_nat_eq ((tCk (Ck := Ck) T).eval α) hn
  have hη00 : η0 ≠ 0 := by rintro rfl; rw [zero_pow hn.ne'] at hη0; exact hα hη0.symm
  obtain ⟨ζ, hζ⟩ := Risch.Super.exists_zeta (C := Ck) hn
  set D0 := ptUnram hn (tCk (Ck := Ck) T) α η0 hα hη0 with hD0
  have hωj : ∀ j : ℕ, (ζ ^ j) ^ inp.C.n = 1 := fun j => by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hq : ∀ j : ℕ, ∃ q : DPlace Ck L, (∀ W, q.φ (R.ψ W) = expand D0.s D0.hs W) ∧
      q.φ R.y = HahnSeries.C (ζ ^ j) * D0.Y := fun j => dplace_of_pt hS R hT (D0.rot (ζ ^ j) (hωj j))
  choose q hqψ hqy using hq
  set E : ℕ → LaurentSeries Ck := fun k => expand D0.s D0.hs (W k) with hE
  have hs : D0.s = algebraMap Ck _ α + Hyp.T := rfl
  -- `x` has order `≥ 0` at every `q j`
  have hsx : ∀ j, 0 ≤ ((q j).φ R.x).order := fun j => by
    rw [← R.ψ_X, hqψ, Hyp.expand_X, hs]
    have hne : algebraMap Ck (LaurentSeries Ck) α + Hyp.T ≠ 0 := by
      intro h0
      have := congrArg (fun f : LaurentSeries Ck => f.coeff 1) h0
      simp only [HahnSeries.coeff_add, HahnSeries.coeff_zero] at this
      rw [← Risch.GCInt.C_eq_algebraMap', HahnSeries.C_apply, HahnSeries.coeff_single,
        if_neg (by norm_num)] at this
      simp [Hyp.T] at this
    have h1 : (0 : WithTop ℤ) ≤ (algebraMap Ck (LaurentSeries Ck) α + Hyp.T).orderTop := by
      refine le_trans (le_min ?_ ?_) HahnSeries.min_orderTop_le_orderTop_add
      · rw [← Risch.GCInt.C_eq_algebraMap']; exact orderTop_C α
      · simp [Hyp.T]
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne] at h1
    exact_mod_cast h1
  have hφz : ∀ j, (q j).φ z = ∑ k ∈ Finset.range inp.C.n,
      E k * HahnSeries.C ((ζ ^ j) ^ k) * D0.Y ^ k := fun j => by
    rw [hzW, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, hqψ, hqy, mul_pow, ← map_pow]; ring
  intro k0 hk0 hW0
  -- the rotation sum
  have hrot : ∑ j ∈ Finset.range inp.C.n, HahnSeries.C ((ζ ^ (inp.C.n - k0)) ^ j) * (q j).φ z =
      HahnSeries.C (inp.C.n : Ck) * (E k0 * D0.Y ^ k0) := by
    simp_rw [hφz, Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single k0]
    · have : ∑ j ∈ Finset.range inp.C.n, HahnSeries.C ((ζ ^ (inp.C.n - k0)) ^ j) *
          (E k0 * HahnSeries.C ((ζ ^ j) ^ k0) * D0.Y ^ k0) =
          HahnSeries.C (∑ j ∈ Finset.range inp.C.n, (ζ ^ (inp.C.n - k0 + k0)) ^ j) * (E k0 * D0.Y ^ k0) := by
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show (ζ ^ (inp.C.n - k0 + k0)) ^ j = (ζ ^ (inp.C.n - k0)) ^ j * (ζ ^ j) ^ k0 by ring, map_mul]
        ring
      rw [this, geom_root_sum hn hζ, if_pos ⟨1, by omega⟩]
    · intro k hk hkk0
      have hk' := Finset.mem_range.1 hk
      have : ∑ j ∈ Finset.range inp.C.n, HahnSeries.C ((ζ ^ (inp.C.n - k0)) ^ j) *
          (E k * HahnSeries.C ((ζ ^ j) ^ k) * D0.Y ^ k) =
          HahnSeries.C (∑ j ∈ Finset.range inp.C.n, (ζ ^ (inp.C.n - k0 + k)) ^ j) * (E k * D0.Y ^ k) := by
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show (ζ ^ (inp.C.n - k0 + k)) ^ j = (ζ ^ (inp.C.n - k0)) ^ j * (ζ ^ j) ^ k by ring, map_mul]
        ring
      rw [this, geom_root_sum hn hζ, if_neg, map_zero, zero_mul]
      rintro ⟨c, hc⟩
      rcases c with _ | _ | c
      · omega
      · omega
      · have h2 : inp.C.n * (c + 1 + 1) ≥ inp.C.n * 2 := Nat.mul_le_mul_left _ (by omega)
        omega
    · intro h; exact absurd (Finset.mem_range.2 hk0) h
  have hNN : NN (HahnSeries.C (inp.C.n : Ck) * (E k0 * D0.Y ^ k0)) := by
    rw [← hrot]
    exact NN_sum' _ _ fun j _ => NN_mul (NN_C' _) (NN_of_order (hz _ (hsx j)))
  -- `D0.Y` has order `0`, so `E k0` has order `≥ 0`
  have hY0 : D0.Y ≠ 0 := fun h0 => hη00 (by rw [← D0.hYc, h0]; rfl)
  have hYo : D0.Y.order = 0 := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rw [D0.hYc]; exact hη00)) ?_
    have := D0.hY0
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hY0] at this
    exact_mod_cast this
  have hE0 : E k0 ≠ 0 := (_root_.map_ne_zero _).2 hW0
  have hn0 : (inp.C.n : Ck) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hCn : (HahnSeries.C (inp.C.n : Ck) : LaurentSeries Ck) ≠ 0 := fun h =>
    hn0 (HahnSeries.C_injective (h.trans (map_zero _).symm))
  rcases hNN with h0 | h0
  · exfalso
    exact mul_ne_zero hCn (mul_ne_zero hE0 (pow_ne_zero _ hY0)) h0
  · rw [HahnSeries.order_mul hCn (mul_ne_zero hE0 (pow_ne_zero _ hY0)),
      HahnSeries.order_mul hE0 (pow_ne_zero _ hY0), HahnSeries.order_C, Risch.Super.order_pow_laurent hY0, hYo] at h0
    simp only [zero_add, mul_zero, add_zero] at h0
    exact h0

lemma order_shift_nonneg (α : Ck) : 0 ≤ (algebraMap Ck (LaurentSeries Ck) α + Hyp.T).order ∧
    algebraMap Ck (LaurentSeries Ck) α + Hyp.T ≠ 0 := by
  have hne : algebraMap Ck (LaurentSeries Ck) α + Hyp.T ≠ 0 := by
    intro h0
    have := congrArg (fun f : LaurentSeries Ck => f.coeff 1) h0
    simp only [HahnSeries.coeff_add, HahnSeries.coeff_zero] at this
    rw [← Risch.GCInt.C_eq_algebraMap', HahnSeries.C_apply, HahnSeries.coeff_single,
      if_neg (by norm_num)] at this
    simp [Hyp.T] at this
  have h1 : (0 : WithTop ℤ) ≤ (algebraMap Ck (LaurentSeries Ck) α + Hyp.T).orderTop := by
    refine le_trans (le_min ?_ ?_) HahnSeries.min_orderTop_le_orderTop_add
    · rw [← Risch.GCInt.C_eq_algebraMap']; exact orderTop_C α
    · simp [Hyp.T]
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne] at h1
  exact ⟨by exact_mod_cast h1, hne⟩

/-- **Coordinates without poles at a ramified `x = α`** (orders `n·o + k`, distinct mod `n`). -/
lemma coord_noPole_ram (hS : superM1 inp.C = true) (R : AlgReal inp Ck L) {T : PQ}
    (hT : superF inp.C = some T) (W : ℕ → RatFunc Ck) (z : L)
    (hzW : z = ∑ k ∈ Finset.range inp.C.n, R.ψ (W k) * R.y ^ k)
    (hz : ∀ q : DPlace Ck L, 0 ≤ (q.φ R.x).order → 0 ≤ (q.φ z).order)
    (α : Ck) (hα : (tCk (Ck := Ck) T).eval α = 0) :
    ∀ k0 < inp.C.n, W k0 ≠ 0 → 0 ≤ (expand _ (isTransc_shift α) (W k0)).order := by
  classical
  obtain ⟨T', hTT, hn2, -⟩ := infData_facts hS
  have hn : 0 < inp.C.n := by omega
  obtain ⟨T'', hT'', hsq⟩ := squarefree_of_superM1 hS
  have hTe' : T'' = T := Option.some.inj (hT''.symm.trans hT)
  rw [hTe'] at hsq
  have hTs : Squarefree (tCk (Ck := Ck) T) :=
    squarefree_map_of_separable ((PerfectField.separable_iff_squarefree).2 hsq)
  set D := Risch.AlgC.M1.ptRam hn (tCk (Ck := Ck) T) hTs α hα with hD
  obtain ⟨q, hqψ, hqy⟩ := dplace_of_pt hS R hT D
  set E : ℕ → LaurentSeries Ck := fun k => expand _ (isTransc_shift α) (W k) with hE
  have hs : D.s = Risch.Super.powN hn (algebraMap Ck _ α + Hyp.T) := rfl
  have hψ : ∀ W', q.φ (R.ψ W') = Risch.Super.powN hn (expand _ (isTransc_shift α) W') := fun W' => by
    rw [hqψ]
    exact Risch.Super.expand_powN hn (isTransc_shift α) W'
  -- `x` has order `≥ 0`, `y` has order `1`
  have hsx : 0 ≤ (q.φ R.x).order := by
    rw [← R.ψ_X, hψ, Hyp.expand_X, Risch.Super.order_powN hn (order_shift_nonneg α).2]
    exact mul_nonneg (by positivity) (order_shift_nonneg α).1
  have hY0 : D.Y ≠ 0 ∧ D.Y.order = 1 := by
    have hTc0 : tCk (Ck := Ck) T ≠ 0 := hTs.ne_zero
    have hex : expand D.s D.hs (algebraMap Ck[X] (RatFunc Ck) (tCk T)) =
        Risch.Super.powN hn (expand _ (isTransc_shift α) (algebraMap Ck[X] (RatFunc Ck) (tCk T))) :=
      Risch.Super.expand_powN hn (isTransc_shift α) _
    have hk1 : (expand _ (isTransc_shift α) (algebraMap Ck[X] (RatFunc Ck) (tCk (Ck := Ck) T))).order = 1 := by
      refine le_antisymm (order_expand_shift_le_one α hTc0 hTs) ?_
      rw [expand_shift_poly]
      exact order_kap_pos (fun h0 => hTc0 (taylor_injective α (by rw [h0, map_zero])))
        (by rw [taylor_coeff_zero]; exact hα)
    have hK0 : expand _ (isTransc_shift α) (algebraMap Ck[X] (RatFunc Ck) (tCk (Ck := Ck) T)) ≠ 0 :=
      (_root_.map_ne_zero _).2 (RatFunc.algebraMap_ne_zero hTc0)
    have hYn := D.hY
    rw [hex] at hYn
    have hY0 : D.Y ≠ 0 := by
      intro h0
      rw [h0, zero_pow hn.ne'] at hYn
      exact (_root_.map_ne_zero _).2 hK0 hYn.symm
    refine ⟨hY0, ?_⟩
    have := congrArg HahnSeries.order hYn
    rw [Risch.Super.order_pow_laurent hY0, Risch.Super.order_powN hn hK0, hk1, mul_one] at this
    have hn' : (0 : ℤ) < inp.C.n := by exact_mod_cast hn
    nlinarith
  have hφz : q.φ z = ∑ k ∈ Finset.range inp.C.n, Risch.Super.powN hn (E k) * D.Y ^ k := by
    rw [hzW, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, hψ, hqy]
  have hterm : ∀ k, W k ≠ 0 → Risch.Super.powN hn (E k) * D.Y ^ k ≠ 0 ∧
      (Risch.Super.powN hn (E k) * D.Y ^ k).order = inp.C.n * (E k).order + k := fun k hk => by
    have hE0 : E k ≠ 0 := (_root_.map_ne_zero _).2 hk
    have hP0 : Risch.Super.powN hn (E k) ≠ 0 := (_root_.map_ne_zero _).2 hE0
    refine ⟨mul_ne_zero hP0 (pow_ne_zero _ hY0.1), ?_⟩
    rw [HahnSeries.order_mul hP0 (pow_ne_zero _ hY0.1), Risch.Super.order_powN hn hE0,
      Risch.Super.order_pow_laurent hY0.1, hY0.2, mul_one]
  intro k0 hk0 hW0
  by_contra hneg
  push Not at hneg
  -- the term of least order
  set S := (Finset.range inp.C.n).filter (fun k => W k ≠ 0) with hSdef
  have hk0S : k0 ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 hk0, hW0⟩
  obtain ⟨k1, hk1S, hk1min⟩ := S.exists_min_image (fun k => (inp.C.n : ℤ) * (E k).order + k) ⟨k0, hk0S⟩
  have hk1 := Finset.mem_filter.1 hk1S
  have hk1n := Finset.mem_range.1 hk1.1
  set o := (inp.C.n : ℤ) * (E k1).order + k1 with ho
  have honeg : o < 0 := by
    have := hk1min k0 hk0S
    have h2 : (inp.C.n : ℤ) * (E k0).order + k0 < 0 := by
      have : (inp.C.n : ℤ) * (E k0).order ≤ -(inp.C.n : ℤ) := by nlinarith
      omega
    omega
  have hcoeff : (q.φ z).coeff o ≠ 0 := by
    rw [hφz, HahnSeries.coeff_sum, Finset.sum_eq_single k1]
    · have := (hterm k1 hk1.2)
      rw [ho, ← this.2]
      exact HahnSeries.coeff_order_eq_zero.not.2 this.1
    · intro k hk hkk1
      by_cases hWk : W k = 0
      · have : E k = 0 := by rw [hE]; simp only; rw [hWk, map_zero]
        rw [this, map_zero, zero_mul, HahnSeries.coeff_zero]
      · have hkS : k ∈ S := Finset.mem_filter.2 ⟨hk, hWk⟩
        have hle := hk1min k hkS
        have hkn := Finset.mem_range.1 hk
        have hne : (inp.C.n : ℤ) * (E k).order + k ≠ o := by
          intro heq
          have : ((k : ℤ) - k1) = (inp.C.n : ℤ) * ((E k1).order - (E k).order) := by rw [ho] at heq; linarith
          have hdvd : (inp.C.n : ℤ) ∣ ((k : ℤ) - k1) := ⟨_, this⟩
          have : (k : ℤ) - k1 = 0 := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.mpr ⟨by omega, by omega⟩)
          omega
        refine HahnSeries.coeff_eq_zero_of_lt_order ?_
        rw [(hterm k hWk).2]
        exact lt_of_le_of_ne hle hne.symm
    · intro h; exact absurd hk1.1 h
  have hφne : q.φ z ≠ 0 := fun h0 => hcoeff (by rw [h0, HahnSeries.coeff_zero])
  have := HahnSeries.order_le_of_coeff_ne_zero hcoeff
  have := hz q hsx
  omega

/-- **M1-S25-1. Polynomial coordinates from finite orders.** -/
theorem coord_poly (hS : superM1 inp.C = true) (R : AlgReal inp Ck L) (z : L)
    (hz : ∀ q : DPlace Ck L, 0 ≤ (q.φ R.x).order → 0 ≤ (q.φ z).order) :
    ∃ b : Fin inp.C.n → Ck[X], z = ∑ k : Fin inp.C.n, aeval R.x (b k) * R.y ^ (k : ℕ) := by
  classical
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  haveI : Fact (Irreducible inp.C.toPolyK) := ‹_›
  obtain ⟨T, hT, -⟩ := infData_facts hS
  have hmax : BasisFacts inp.C (powB inp.C.n) (mcPow inp.C) := checkC01_basis (checkC01_mcPow inp.C hS)
  obtain ⟨W, hW⟩ := (R.toG hS).decomp hmax z
  have hzW : z = ∑ k ∈ Finset.range inp.C.n, R.ψ (W k) * R.y ^ k := hW
  have hpoly : ∀ k, ∃ p : Ck[X], k < inp.C.n → W k = algebraMap Ck[X] (RatFunc Ck) p := by
    intro k
    by_cases hk : k < inp.C.n
    · obtain ⟨p, hp⟩ := ratFunc_poly (W k) fun α hW0 => by
        by_cases hα : (tCk (Ck := Ck) T).eval α = 0
        · exact coord_noPole_ram hS R hT W z hzW hz α hα k hk hW0
        · exact coord_noPole_unram hS R hT W z hzW hz α hα k hk hW0
      exact ⟨p, fun _ => hp⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose p hp using hpoly
  refine ⟨fun k => p k, ?_⟩
  rw [hzW, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hp k k.2, R.ψ_algebraMap]

lemma NN_pow {s : LaurentSeries Ck} (hs : NN s) (k : ℕ) : NN (s ^ k) := by
  induction k with
  | zero => right; rw [pow_zero, HahnSeries.order_one]
  | succ k ih => rw [pow_succ]; exact NN_mul ih hs

lemma NN_aeval {s : LaurentSeries Ck} (hs : NN s) (f : Ck[X]) : NN (aeval s f) := by
  induction f using Polynomial.induction_on with
  | C a => rw [aeval_C, ← Risch.GCInt.C_eq_algebraMap']; exact NN_C' a
  | add f g hf hg => rw [map_add]; exact NN_add hf hg
  | monomial k a _ =>
    rw [map_mul, map_pow, aeval_C, aeval_X, ← Risch.GCInt.C_eq_algebraMap']
    exact NN_mul (NN_C' a) (NN_pow hs (k + 1))

/-- An element integral over `Ck[x]` has order `≥ 0` wherever `x` does. -/
lemma order_nonneg_of_integral (R : AlgReal inp Ck L) (z : L)
    (hz : IsIntegral (Algebra.adjoin Ck {R.x}) z) (q : DPlace Ck L) (hx : 0 ≤ (q.φ R.x).order) :
    0 ≤ (q.φ z).order := by
  classical
  obtain ⟨P, hPm, hPz⟩ := hz
  set c : ℕ → LaurentSeries Ck := fun i => q.φ (algebraMap (Algebra.adjoin Ck {R.x}) L (P.coeff i)) with hc
  have hcoef : ∀ i, NN (c i) := by
    intro i
    obtain ⟨f, hf⟩ := (SetLike.ext_iff.1 (Algebra.adjoin_singleton_eq_range_aeval Ck R.x)
      (P.coeff i : L)).1 (P.coeff i).2
    show NN (q.φ (P.coeff i : L))
    rw [← hf, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, DPlace.φ_aeval]
    exact NN_aeval (Or.inr hx) f
  set w := q.φ z with hw
  by_contra hneg
  push Not at hneg
  have hw0 : w ≠ 0 := fun h0 => by rw [h0, HahnSeries.order_zero] at hneg; exact lt_irrefl _ hneg
  set d := P.natDegree with hd
  have hsum : ∑ i ∈ Finset.range (d + 1), c i * w ^ i = 0 := by
    have := congrArg q.φ hPz
    rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_eq_sum_range] at this
    exact this
  have hcd : c d = 1 := by
    rw [hc]; simp only; rw [← Polynomial.leadingCoeff, hPm.leadingCoeff, map_one, map_one]
  set o := w.order with ho
  have hcoeff : (∑ i ∈ Finset.range (d + 1), c i * w ^ i).coeff (d * o) ≠ 0 := by
    rw [HahnSeries.coeff_sum, Finset.sum_eq_single d]
    · rw [hcd, one_mul]
      have : (w ^ d).order = d * o := by rw [Risch.Super.order_pow_laurent hw0]
      rw [← this]
      exact HahnSeries.coeff_order_eq_zero.not.2 (pow_ne_zero _ hw0)
    · intro i hi hid
      have hi' : i < d := by have := Finset.mem_range.1 hi; omega
      rcases hcoef i with h0 | h0
      · rw [h0, zero_mul, HahnSeries.coeff_zero]
      · by_cases hci : c i = 0
        · rw [hci, zero_mul, HahnSeries.coeff_zero]
        refine HahnSeries.coeff_eq_zero_of_lt_order ?_
        rw [HahnSeries.order_mul hci (pow_ne_zero _ hw0), Risch.Super.order_pow_laurent hw0]
        have : (d : ℤ) * o < i * o := by
          have hio : (i : ℤ) < d := by exact_mod_cast hi'
          nlinarith
        linarith
    · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self d)) h
  rw [hsum, HahnSeries.coeff_zero] at hcoeff
  exact hcoeff rfl


end Pts

open Risch.GCInt in
/-- **M1-S25c (`powB` is integral over `Ck[x]`; review M-1 item 1).** An element of `L` integral over
`Ck[x]` is `Σ bₖ(x) yᵏ` with `bₖ ∈ Ck[x]` (`yⁿ = T`, `T` squarefree, char 0). -/
theorem powB_integral_Ck {inp : AlgInput} (hS : superM1 inp.C = true)
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (z : L)
    (hz : IsIntegral (Algebra.adjoin Ck {R.x}) z) :
    ∃ b : Fin inp.C.n → Polynomial Ck, z = ∑ k : Fin inp.C.n, Polynomial.aeval R.x (b k) * R.y ^ (k : ℕ) :=
  coord_poly hS R z fun q hx => order_nonneg_of_integral R z hz q hx

open Risch.GCInt in
/-- **M1-S25d (completeness of the `DPlace` family for the finite places of `L/Ck(x)`; confirmation
review M-1).** An element of `L` with order `≥ 0` at every place of `L` where `x` has order `≥ 0` is
integral over `Ck[x]`. With M1-S25c this gives its power-basis coordinates in `Ck[x]`. -/
theorem integral_of_orders {inp : AlgInput} (hS : superM1 inp.C = true) [Fact (Irreducible inp.C.toPolyK)]
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (z : L)
    (hz : ∀ q : DPlace Ck L, 0 ≤ (q.φ R.x).order → 0 ≤ (q.φ z).order) :
    IsIntegral (Algebra.adjoin Ck {R.x}) z := by
  classical
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  obtain ⟨T, hT, hn2, -⟩ := infData_facts hS
  obtain ⟨b, hb⟩ := coord_poly hS R z hz
  set A := Algebra.adjoin Ck {R.x}
  have hpoly : ∀ f : Ck[X], IsIntegral A (aeval R.x f) := fun f =>
    isIntegral_algebraMap (x := (⟨aeval R.x f, Polynomial.aeval_mem_adjoin_singleton Ck R.x⟩ : A))
  have hy : IsIntegral A R.y := by
    have hyn : R.y ^ inp.C.n = aeval R.x (tCk (Ck := Ck) T) := by
      have := (R.toG hS).y_pow hT
      rw [← R.ψ_algebraMap]; exact this
    refine ⟨X ^ inp.C.n - Polynomial.C ⟨aeval R.x (tCk (Ck := Ck) T), Polynomial.aeval_mem_adjoin_singleton Ck R.x⟩,
      monic_X_pow_sub_C _ (by omega), ?_⟩
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, hyn, sub_eq_zero]
    rfl
  rw [hb]
  refine Finset.sum_induction _ (IsIntegral A) (fun _ _ h1 h2 => h1.add h2) isIntegral_zero ?_
  intro k _
  exact (hpoly (b k)).mul (hy.pow _)

end Risch.AlgC.M1
