import Risch.AlgC.M1.Red

/-!
# ADR 0054 stage P5 (M1⁰): no residue at infinity off `y⁰` (for M1-S13⁰)

`reduce_inf`: for `1 ≤ k < n` with `n ∤ k·deg T`, every `a ∈ Ck(x)` is `D_k b + r` with
`D_k b = b′ + (k/n)(T′/T) b` and `r` of order `≥ B` at `x = t⁻¹`, for any bound `B`: the leading
term `f·tᵒ` of `a` is `D_k` of `c·x^{1−o}` up to higher order, since
`D_k(x^m) = (m + k·deg T/n)·x^{m−1} + …` and `m + k·deg T/n ≠ 0`. With it, `a(x)·yᵏ dx` has no
residue at any place over `∞` (`res_inf_eq_zero`, by order counting after subtracting a derivative).
-/

namespace Risch.AlgC.M1

open Risch Risch.Hyp Polynomial Laurent HahnSeries
open scoped Differential

section Reduce

variable {C : Type} [Field C] [IsAlgClosed C] [CharZero C]

local notation "ι" => algebraMap C[X] (RatFunc C)
local notation "Ei" => expand (T⁻¹ : LaurentSeries C) isTransc_inv

/-- The twisted derivative `D_k b = b′ + (k/n)·(T′/T)·b`. -/
noncomputable def twD (n k : ℕ) (Tp : C[X]) (b : RatFunc C) : RatFunc C :=
  ratDeriv b + (k : RatFunc C) * ratDeriv (ι Tp) / ((n : RatFunc C) * ι Tp) * b

lemma Ei_ratDeriv (r : RatFunc C) : Ei (ratDeriv r) = -(T ^ 2) * ld (Ei r) := by
  have h := ld_expand (T⁻¹ : LaurentSeries C) isTransc_inv r
  rw [ld_T_inv] at h
  rw [h]
  have hT : (T : LaurentSeries C) ≠ 0 := T_ne_zero
  field_simp

lemma Ei_X_zpow (m : ℤ) : Ei (RatFunc.X ^ m) = single (-m) (1 : C) := by
  rw [map_zpow₀, Hyp.expand_X, RatFunc.single_zpow, show (single (1 : ℤ) (1 : C)) = T from rfl, inv_zpow']

lemma ld_single (j : ℤ) (c : C) : ld (single j c) = single (j - 1) ((j : C) * c) := by
  ext m
  rw [show ld (single j c) = LaurentSeries.derivative C (single j c) from rfl, Laurent.coeff_derivative,
    coeff_single, coeff_single]
  by_cases h : m = j - 1
  · subst h; simp
  · rw [if_neg (by omega), if_neg h, mul_zero]

lemma ld_T_zpow (j : ℤ) : ld ((T : LaurentSeries C) ^ j) = (j : LaurentSeries C) * T ^ (j - 1) := by
  unfold T
  rw [← RatFunc.single_zpow, ← RatFunc.single_zpow, ld_single, mul_one,
    show ((j : ℤ) : LaurentSeries C) = HahnSeries.C ((j : ℤ) : C) from
      (map_intCast (HahnSeries.C : C →+* LaurentSeries C) j).symm, HahnSeries.C_mul_eq_smul]
  ext i
  rw [HahnSeries.coeff_smul, coeff_single, coeff_single]
  split_ifs <;> simp

lemma Ei_X_zpow' (m : ℤ) : Ei (RatFunc.X ^ m) = (T : LaurentSeries C) ^ (-m) := by
  rw [Ei_X_zpow, RatFunc.single_zpow]; rfl

/-- The leading behaviour of `D_k(c·xᵐ)` at `x = t⁻¹`: `c·(m + k·deg T/n)·t^{1−m}` plus terms of order
`≥ 2 − m`. -/
lemma Ei_twD_mono (n k : ℕ) (hn : 0 < n) {Tp : C[X]} (hT0 : Tp ≠ 0) (m : ℤ) (c : C) :
    ((2 - m : ℤ) : WithTop ℤ) ≤ (Ei (twD n k Tp (RatFunc.C c * RatFunc.X ^ m)) -
      algebraMap C (LaurentSeries C) (c * (m + k * Tp.natDegree / n)) * T ^ (1 - m)).orderTop := by
  set U : LaurentSeries C := kap (reverse Tp)
  have hU0 : U ≠ 0 := kap_ne_zero (fun h => hT0 (by
    have := coeff_zero_reverse Tp
    rw [h, Polynomial.coeff_zero, eq_comm, Polynomial.leadingCoeff_eq_zero] at this; exact this))
  have hT : (T : LaurentSeries C) ≠ 0 := T_ne_zero
  have hET : Ei (ι Tp) = U * T ^ (-(Tp.natDegree : ℤ)) := by
    rw [expand_algebraMap, aeval_inv, inv_pow, ← zpow_natCast, ← zpow_neg]
  have hEb : Ei (RatFunc.C c * RatFunc.X ^ m) = algebraMap C (LaurentSeries C) c * T ^ (-m) := by
    rw [map_mul, Hyp.expand_C, Ei_X_zpow, RatFunc.single_zpow, show (single (1 : ℤ) (1 : C)) = T from rfl]
  have hn' : (n : LaurentSeries C) ≠ 0 := by
    rw [← map_natCast (algebraMap C (LaurentSeries C))]
    exact (_root_.map_ne_zero _).2 (Nat.cast_ne_zero.2 (by omega))
  -- the difference is `−(k/n)·c·t^{2−m}·U′/U`
  have hdiff : Ei (twD n k Tp (RatFunc.C c * RatFunc.X ^ m)) -
      algebraMap C (LaurentSeries C) (c * (m + k * Tp.natDegree / n)) * T ^ (1 - m) =
      -((k : LaurentSeries C) / (n : LaurentSeries C) * algebraMap C (LaurentSeries C) c * T ^ (2 - m)) * (ld U / U) := by
    simp only [twD, map_add, map_mul, map_div₀, map_natCast, Ei_ratDeriv, Hyp.expand_C, Ei_X_zpow', hET,
      ld_mul, ld_C, ld_T_zpow, mul_zero, add_zero, map_intCast]
    have e1 : (T : LaurentSeries C) ^ (1 - m) = T ^ (2 - m) * T⁻¹ := by
      rw [show (2 - m) = (1 - m) + 1 by ring, zpow_add₀ hT, zpow_one, mul_assoc, mul_inv_cancel₀ hT, mul_one]
    have e2 : (T : LaurentSeries C) ^ (-m - 1) = T ^ (2 - m) * T⁻¹ ^ 3 := by
      rw [show (-m - 1) = (2 - m) + (-3 : ℤ) by ring, zpow_add₀ hT, zpow_neg, zpow_ofNat, inv_pow]
    have e3 : (T : LaurentSeries C) ^ (-m) = T ^ (2 - m) * T⁻¹ ^ 2 := by
      rw [show (-m) = (2 - m) + (-2 : ℤ) by ring, zpow_add₀ hT, zpow_neg, zpow_ofNat, inv_pow]
    have e4 : (T : LaurentSeries C) ^ (-(Tp.natDegree : ℤ) - 1) = T ^ (-(Tp.natDegree : ℤ)) * T⁻¹ := by
      rw [zpow_sub₀ hT, zpow_one, div_eq_mul_inv]
    rw [e1, e2, e3, e4]
    have hTD : (T : LaurentSeries C) ^ (-(Tp.natDegree : ℤ)) ≠ 0 := zpow_ne_zero _ hT
    field_simp
    push_cast
    ring
  rw [hdiff]
  have hps : ∀ F : PowerSeries C, (0 : WithTop ℤ) ≤ (HahnSeries.ofPowerSeries ℤ C F).orderTop := fun F =>
    (Risch.GC.le_orderTop_iff_coeff _ 0).2 fun i hi => Risch.GC.coeff_ofPS_neg F hi
  have hUo : U.orderTop = ((0 : ℤ) : WithTop ℤ) := by
    rw [show U = HahnSeries.ofPowerSeries ℤ C ((reverse Tp : C[X]) : PowerSeries C) from kap_eq _]
    refine Risch.GC.orderTop_ofPS (PowerSeries.order_eq_nat.2 ⟨?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩)
    rw [Polynomial.coeff_coe, coeff_zero_reverse]
    exact Polynomial.leadingCoeff_ne_zero.2 hT0
  have hld : (0 : WithTop ℤ) ≤ (ld U).orderTop := by
    rw [show U = HahnSeries.ofPowerSeries ℤ C ((reverse Tp : C[X]) : PowerSeries C) from kap_eq _,
      show ld (HahnSeries.ofPowerSeries ℤ C ((reverse Tp : C[X]) : PowerSeries C)) = _ from derivative_coe _]
    exact hps _
  have hUinv : (U⁻¹).orderTop = ((0 : ℤ) : WithTop ℤ) := by
    have h1 := congrArg HahnSeries.orderTop (mul_inv_cancel₀ hU0)
    rw [HahnSeries.orderTop_mul, hUo, HahnSeries.orderTop_one] at h1
    cases h : (U⁻¹).orderTop with
    | top => rw [h] at h1; simp at h1
    | coe a => rw [h] at h1; rw [← WithTop.coe_add] at h1; congr 1; have := WithTop.coe_injective h1; omega
  have hB : (0 : WithTop ℤ) ≤ (ld U / U).orderTop := by
    rw [div_eq_mul_inv, HahnSeries.orderTop_mul, hUinv]
    simpa using hld
  have hconst : ∀ x : LaurentSeries C, x = HahnSeries.C (x.coeff 0) → (0 : WithTop ℤ) ≤ x.orderTop := by
    intro x hx; rw [hx]; exact HahnSeries.orderTop_single_le
  have hA : ((2 - m : ℤ) : WithTop ℤ) ≤ (-((k : LaurentSeries C) / (n : LaurentSeries C) *
      algebraMap C (LaurentSeries C) c * T ^ (2 - m))).orderTop := by
    rw [HahnSeries.orderTop_neg, HahnSeries.orderTop_mul]
    have hT2 : ((T : LaurentSeries C) ^ (2 - m)).orderTop = ((2 - m : ℤ) : WithTop ℤ) := by
      unfold T; rw [← RatFunc.single_zpow]; exact HahnSeries.orderTop_single one_ne_zero
    rw [hT2]
    have h0 : (0 : WithTop ℤ) ≤ ((k : LaurentSeries C) / (n : LaurentSeries C) *
        algebraMap C (LaurentSeries C) c).orderTop := by
      rw [show (k : LaurentSeries C) / (n : LaurentSeries C) * algebraMap C (LaurentSeries C) c =
        HahnSeries.C ((k : C) / n * c) by
        rw [HahnSeries.algebraMap_apply', ← map_natCast (HahnSeries.C : C →+* LaurentSeries C) k,
          ← map_natCast (HahnSeries.C : C →+* LaurentSeries C) n, ← map_div₀, map_mul]
        congr 1
        simp [HahnSeries.ofPowerSeries_C]]
      exact HahnSeries.orderTop_single_le
    calc ((2 - m : ℤ) : WithTop ℤ) = 0 + ((2 - m : ℤ) : WithTop ℤ) := (zero_add _).symm
      _ ≤ _ := add_le_add_left h0 _
  rw [HahnSeries.orderTop_mul]
  calc ((2 - m : ℤ) : WithTop ℤ) = ((2 - m : ℤ) : WithTop ℤ) + 0 := (add_zero _).symm
    _ ≤ _ := add_le_add hA hB

lemma twD_add (n k : ℕ) (Tp : C[X]) (b₁ b₂ : RatFunc C) :
    twD n k Tp (b₁ + b₂) = twD n k Tp b₁ + twD n k Tp b₂ := by
  simp only [twD, ratDeriv_add]; ring

/-- **The reduction at infinity.** For `n ∤ k·deg T`, every `a` is `D_k b + r` with `r` of order
`≥ B` at `x = t⁻¹`. -/
lemma reduce_inf (n k : ℕ) (hn : 0 < n) {Tp : C[X]} (hT0 : Tp ≠ 0)
    (hk : ¬ (n : ℤ) ∣ k * Tp.natDegree) (B : ℤ) (a : RatFunc C) :
    ∃ b r : RatFunc C, a = twD n k Tp b + r ∧ (B : WithTop ℤ) ≤ (Ei r).orderTop := by
  -- by induction on the gap below `B`
  have key : ∀ N : ℕ, ∀ a : RatFunc C, (((B - N : ℤ)) : WithTop ℤ) ≤ (Ei a).orderTop →
      ∃ b r : RatFunc C, a = twD n k Tp b + r ∧ (B : WithTop ℤ) ≤ (Ei r).orderTop := by
    intro N
    induction N with
    | zero => intro a ha; exact ⟨0, a, by simp [twD, ratDeriv_zero], by simpa using ha⟩
    | succ N ih =>
      intro a ha
      by_cases hge : (((B - N : ℤ)) : WithTop ℤ) ≤ (Ei a).orderTop
      · exact ih a hge
      -- the order is exactly `o = B − N − 1`
      set o : ℤ := B - N - 1 with hodef
      have hord : (Ei a).orderTop = (o : WithTop ℤ) := by
        push_cast at ha
        cases h : (Ei a).orderTop with
        | top => rw [h] at hge; exact absurd le_top hge
        | coe x =>
          rw [h] at ha hge
          have h1 : B - (N + 1 : ℕ) ≤ x := by exact_mod_cast ha
          have h2 : ¬ B - N ≤ x := fun h => hge (by exact_mod_cast h)
          congr 1; push_cast at h1; omega
      set f := (Ei a).coeff o
      set m : ℤ := 1 - o
      have hden : ((m : C) + k * Tp.natDegree / n) ≠ 0 := by
        intro h0
        have hn0 : (n : C) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        have : ((n * m + k * Tp.natDegree : ℤ) : C) = 0 := by
          push_cast; field_simp at h0; linear_combination h0
        have h3 : (n : ℤ) * m + k * Tp.natDegree = 0 := by exact_mod_cast this
        exact hk ⟨-m, by linarith⟩
      set c : C := f / ((m : C) + k * Tp.natDegree / n)
      set b₁ : RatFunc C := RatFunc.C c * RatFunc.X ^ m
      have hstep := Ei_twD_mono n k hn hT0 m c
      have hcoef : c * ((m : C) + k * Tp.natDegree / n) = f := div_mul_cancel₀ f hden
      rw [hcoef, show 1 - m = o by ring, show 2 - m = o + 1 by ring] at hstep
      have hlead : ((o + 1 : ℤ) : WithTop ℤ) ≤ (Ei a - algebraMap C (LaurentSeries C) f * T ^ o).orderTop := by
        rw [Risch.GC.le_orderTop_iff_coeff]
        intro i hi
        have hT : (algebraMap C (LaurentSeries C) f * T ^ o) = single o f := by
          unfold T; rw [← RatFunc.single_zpow, HahnSeries.algebraMap_apply']
          rw [show HahnSeries.ofPowerSeries ℤ C (algebraMap C (PowerSeries C) f) = HahnSeries.C f by
            simp [HahnSeries.ofPowerSeries_C], HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
        rw [hT, HahnSeries.coeff_sub, coeff_single]
        by_cases hio : i = o
        · subst hio; simp [f]
        · rw [if_neg hio, sub_zero]
          exact HahnSeries.coeff_eq_zero_of_lt_orderTop (by rw [hord, WithTop.coe_lt_coe]; omega)
      have ha₁ : ((B - N : ℤ) : WithTop ℤ) ≤ (Ei (a - twD n k Tp b₁)).orderTop := by
        rw [map_sub, show Ei a - Ei (twD n k Tp b₁) = (Ei a - algebraMap C (LaurentSeries C) f * T ^ o) -
          (Ei (twD n k Tp b₁) - algebraMap C (LaurentSeries C) f * T ^ o) by ring]
        refine le_trans ?_ HahnSeries.min_orderTop_le_orderTop_sub
        rw [show B - N = o + 1 by omega]
        exact le_min hlead hstep
      obtain ⟨b₂, r, hb, hr⟩ := ih _ ha₁
      exact ⟨b₁ + b₂, r, by rw [twD_add, add_assoc, ← hb]; ring, hr⟩
  cases h : (Ei a).orderTop with
  | top => exact ⟨0, a, by simp [twD, ratDeriv_zero], by rw [h]; exact le_top⟩
  | coe o =>
    refine key (B - o).toNat a ?_
    rw [h, WithTop.coe_le_coe]; omega

end Reduce

/-! ### At a place over `∞` -/

section AtInf

open Risch.GC Risch.GCInt Risch.G5 CompPoly

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

local notation "ι" => algebraMap Ck[X] (RatFunc Ck)

lemma DPlace.φ_aeval (p : DPlace Ck L) (z : L) (q : Ck[X]) : p.φ (aeval z q) = aeval (p.φ z) q := by
  induction q using Polynomial.induction_on with
  | C c => rw [aeval_C, aeval_C, p.φ_C, Risch.GCInt.C_eq_algebraMap']
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  | monomial k c _ => rw [map_mul, map_pow, aeval_C, aeval_X, map_mul, map_pow, p.φ_C, map_mul, map_pow,
      aeval_C, aeval_X, Risch.GCInt.C_eq_algebraMap']

/-- The order of `q(s)` for `ord s = −e < 0`: `−e·deg q`. -/
lemma orderTop_aeval_neg {s : LaurentSeries Ck} {e : ℤ} (he : 0 < e) (hs : s.orderTop = ((-e : ℤ) : WithTop ℤ))
    {q : Ck[X]} (hq : q ≠ 0) : (aeval s q).orderTop = ((-e * q.natDegree : ℤ) : WithTop ℤ) := by
  classical
  have hs0 : s ≠ 0 := by intro h; rw [h, HahnSeries.orderTop_zero] at hs; exact WithTop.top_ne_coe hs
  rw [aeval_eq_sum_range]
  simp only [Algebra.smul_def]
  have hterm : ∀ i, q.coeff i ≠ 0 → (algebraMap Ck (LaurentSeries Ck) (q.coeff i) * s ^ i).orderTop =
      ((-e * i : ℤ) : WithTop ℤ) := by
    intro i hi
    rw [← Risch.GCInt.C_eq_algebraMap', HahnSeries.orderTop_mul, ← zpow_natCast, Risch.GC.orderTop_zpow hs,
      HahnSeries.C_apply, HahnSeries.orderTop_single hi, ← WithTop.coe_add]
    congr 1; ring
  refine orderTop_sum_eq _ _ (Finset.mem_range.2 (Nat.lt_succ_self _))
    (hterm _ (by rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.2 hq)) fun i hi hne => ?_
  by_cases hc : q.coeff i = 0
  · rw [hc, map_zero, zero_mul, HahnSeries.orderTop_zero]; exact WithTop.coe_lt_top _
  · rw [hterm i hc, WithTop.coe_lt_coe]
    have : i < q.natDegree := lt_of_le_of_ne (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hne
    nlinarith

lemma orderTop_ld {f : LaurentSeries Ck} {o : ℤ} (hf : f.orderTop = (o : WithTop ℤ)) (ho : o ≠ 0) :
    (ld f).orderTop = ((o - 1 : ℤ) : WithTop ℤ) := by
  have hf0 : f.coeff o ≠ 0 := HahnSeries.coeff_orderTop_ne hf
  apply le_antisymm
  · refine HahnSeries.orderTop_le_of_coeff_ne_zero ?_
    rw [show ld f = LaurentSeries.derivative Ck f from rfl, Laurent.coeff_derivative, sub_add_cancel]
    exact mul_ne_zero (by exact_mod_cast ho) hf0
  · rw [Risch.GC.le_orderTop_iff_coeff]
    intro i hi
    rw [show ld f = LaurentSeries.derivative Ck f from rfl, Laurent.coeff_derivative,
      HahnSeries.coeff_eq_zero_of_lt_orderTop (by rw [hf, WithTop.coe_lt_coe]; omega), mul_zero]

/-- **No residue at infinity off `y⁰`, from its inputs** (ADR 0060 S3: `res_inf_y` generalized in
place): on `yⁿ = T` with `[L : Ck⟮x⟯] = n`, at a place with `ord x = −e < 0`, `a(x)·yᵏ dx` (`1 ≤ k < n`,
`n ∤ k·deg T`) has residue `0`. -/
theorem res_inf_y_of {inp : AlgInput} {Tq : PQ} (hT : superF inp.C = some Tq) (hd1 : 1 ≤ Tq.natDegree)
    [Fact (Irreducible (gin inp).C.toPolyK)] (R : AlgReal inp Ck L)
    (hdeg : Module.finrank (IntermediateField.adjoin Ck {R.x}) L = inp.C.n) (p : DPlace Ck L)
    {e : ℤ} (he : 0 < e) (hx : (p.φ R.x).orderTop = ((-e : ℤ) : WithTop ℤ)) {k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k < inp.C.n) (hkd : ¬ inp.C.n ∣ k * Tq.natDegree) (a : RatFunc Ck) :
    p.res ((R.toGd hdeg).ψ a * R.y ^ k) = 0 := by
  have hn2 : 2 ≤ inp.C.n := two_le_n_of_superF hT
  set G := R.toGd hdeg
  have hT0 : CPolynomial.toPoly Tq ≠ 0 := by
    intro h0; rw [CPolynomial.natDegree_toPoly, h0, Polynomial.natDegree_zero] at hd1; omega
  have hT' : superF (gin inp).C = some Tq := hT
  have hTC := tCk_ne_zero (Ck := Ck) hT' hT0
  have hdegT : (tCk (Ck := Ck) Tq).natDegree = Tq.natDegree := by
    rw [tCk, natDegree_map_eq_of_injective (algebraMap ℚ Ck).injective, ← CPolynomial.natDegree_toPoly]
  have hk : ¬ (inp.C.n : ℤ) ∣ k * (tCk (Ck := Ck) Tq).natDegree := by
    rw [hdegT]; intro hdvd; exact hkd (by exact_mod_cast hdvd)
  obtain ⟨b, r, hab, hr⟩ := reduce_inf inp.C.n k (by omega) hTC hk (Tq.natDegree + 2) a
  -- `a·yᵏ = (b·yᵏ)′ + r·yᵏ`
  have hsplit : G.ψ a * R.y ^ k = (G.ψ b * G.y ^ k)′ + G.ψ r * G.y ^ k := by
    rw [G.deriv_mono hT' hT0 (show 1 ≤ (gin inp).C.n from show 1 ≤ inp.C.n by omega) b k, hab, map_add, add_mul]
    rfl
  rw [hsplit, DPlace.res_add, DPlace.res_deriv, zero_add]
  -- order counting
  by_cases hr0 : r = 0
  · rw [hr0, map_zero, zero_mul, DPlace.res, map_zero, zero_mul]; rfl
  set s := p.φ R.x with hsdef
  have hs0 : s ≠ 0 := by intro h; rw [h, HahnSeries.orderTop_zero] at hx; exact WithTop.top_ne_coe hx
  have hinvo : ∀ {z : LaurentSeries Ck} {o : ℤ}, z.orderTop = (o : WithTop ℤ) →
      (z⁻¹).orderTop = ((-o : ℤ) : WithTop ℤ) := by
    intro z o hz
    have hz0 : z ≠ 0 := by intro h; rw [h, HahnSeries.orderTop_zero] at hz; exact WithTop.top_ne_coe hz
    have h1 := congrArg HahnSeries.orderTop (mul_inv_cancel₀ hz0)
    rw [HahnSeries.orderTop_mul, hz, HahnSeries.orderTop_one] at h1
    cases h : (z⁻¹).orderTop with
    | top => rw [h] at h1; simp at h1
    | coe a => rw [h, ← WithTop.coe_add] at h1; congr 1; have := WithTop.coe_injective h1; omega
  have hφψ : ∀ q : Ck[X], p.φ (G.ψ (ι q)) = aeval s q := fun q => by
    rw [G.ψ_algebraMap, DPlace.φ_aeval p _ _]; rfl
  -- the order of `φ(ψ r)` and of `r` at `x = t⁻¹`
  have hP0 : r.num ≠ 0 := RatFunc.num_ne_zero hr0
  have hQ0 : r.denom ≠ 0 := RatFunc.denom_ne_zero r
  have hreq : r = ι r.num / ι r.denom := (RatFunc.num_div_denom r).symm
  have hφr : (p.φ (G.ψ r)).orderTop = ((-e * r.num.natDegree + e * r.denom.natDegree : ℤ) : WithTop ℤ) := by
    have h1 : p.φ (G.ψ r) = aeval s r.num / aeval s r.denom := by
      conv_lhs => rw [hreq]
      rw [map_div₀, map_div₀, hφψ, hφψ]
    rw [h1, div_eq_mul_inv, HahnSeries.orderTop_mul,
      orderTop_aeval_neg he hx hP0, hinvo (orderTop_aeval_neg he hx hQ0), ← WithTop.coe_add]
    congr 1; ring
  have hEi : ((Tq.natDegree + 2 : ℤ) : WithTop ℤ) ≤ ((-(r.num.natDegree : ℤ) + r.denom.natDegree : ℤ) : WithTop ℤ) := by
    have hEP := order_expand_inv_poly (C := Ck) hP0
    have hEQ := order_expand_inv_poly (C := Ck) hQ0
    have hP' : expand (T⁻¹ : LaurentSeries Ck) isTransc_inv (ι r.num) ≠ 0 :=
      (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (RatFunc.algebraMap_injective Ck)).2 hP0)
    have hQ' : expand (T⁻¹ : LaurentSeries Ck) isTransc_inv (ι r.denom) ≠ 0 :=
      (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (RatFunc.algebraMap_injective Ck)).2 hQ0)
    have hEP' : (expand (T⁻¹ : LaurentSeries Ck) isTransc_inv (ι r.num)).orderTop =
        ((-(r.num.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hP', hEP]
    have hEQ' : (expand (T⁻¹ : LaurentSeries Ck) isTransc_inv (ι r.denom)).orderTop =
        ((-(r.denom.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hQ', hEQ]
    have h1 : expand (T⁻¹ : LaurentSeries Ck) isTransc_inv r = expand (T⁻¹ : LaurentSeries Ck) isTransc_inv (ι r.num) /
        expand (T⁻¹ : LaurentSeries Ck) isTransc_inv (ι r.denom) := by
      conv_lhs => rw [hreq]
      rw [map_div₀]
    rw [h1, div_eq_mul_inv, HahnSeries.orderTop_mul, hEP', hinvo hEQ', ← WithTop.coe_add] at hr
    convert hr using 2; ring
  rw [WithTop.coe_le_coe] at hEi
  -- the order of `φ(y)`
  have hyn : (p.φ R.y) ^ inp.C.n = aeval s (tCk (Ck := Ck) Tq) := by
    rw [← map_pow, show R.y ^ inp.C.n = G.y ^ (gin inp).C.n from rfl, G.y_pow hT', hφψ]
  have hy0 : p.φ R.y ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at hyn
    have := orderTop_aeval_neg he hx hTC; rw [← hyn, HahnSeries.orderTop_zero] at this
    exact WithTop.top_ne_coe this
  set oy := HahnSeries.order (p.φ R.y)
  have hoy : (p.φ R.y).orderTop = (oy : WithTop ℤ) := (HahnSeries.order_eq_orderTop_of_ne_zero hy0).symm
  have hnoy : (inp.C.n : ℤ) * oy = -e * Tq.natDegree := by
    have h1 := congrArg HahnSeries.orderTop hyn
    rw [← zpow_natCast, Risch.GC.orderTop_zpow hoy, orderTop_aeval_neg he hx hTC, hdegT,
      WithTop.coe_inj] at h1
    linarith
  -- the order of `w = ld s`
  have hw : p.w = ld s := by
    have := p.deriv R.x; rw [R.x_deriv, map_one, one_mul] at this; exact this.symm
  have hwo : p.w.orderTop = ((-e - 1 : ℤ) : WithTop ℤ) := by rw [hw]; exact orderTop_ld hx (by omega)
  -- total
  have htot : (0 : WithTop ℤ) ≤ (p.φ (G.ψ r * G.y ^ k) * p.w).orderTop := by
    rw [map_mul, map_pow, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, show G.y = R.y from rfl,
      ← zpow_natCast, Risch.GC.orderTop_zpow hoy, hφr, hwo, ← WithTop.coe_add, ← WithTop.coe_add,
      show (0 : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) from rfl, WithTop.coe_le_coe]
    have hn0 : (0 : ℤ) < inp.C.n := by omega
    have hkn' : (k : ℤ) < inp.C.n := by exact_mod_cast hkn
    have : (inp.C.n : ℤ) * (-e * r.num.natDegree + e * r.denom.natDegree + oy * k + (-e - 1)) ≥ 0 := by
      have h1 : (inp.C.n : ℤ) * (oy * k) = -e * Tq.natDegree * k := by rw [← mul_assoc, hnoy]
      have heq : (inp.C.n : ℤ) * (-e * r.num.natDegree + e * r.denom.natDegree + oy * k + (-e - 1)) =
          (inp.C.n : ℤ) * e * (-(r.num.natDegree : ℤ) + r.denom.natDegree) - e * Tq.natDegree * k
            - inp.C.n * e - inp.C.n := by
        linear_combination h1
      have h2 : (inp.C.n : ℤ) * e * ((Tq.natDegree : ℤ) + 2) ≤
          (inp.C.n : ℤ) * e * (-(r.num.natDegree : ℤ) + r.denom.natDegree) :=
        mul_le_mul_of_nonneg_left hEi (by positivity)
      have h3 : 0 ≤ e * Tq.natDegree * ((inp.C.n : ℤ) - k) :=
        mul_nonneg (mul_nonneg he.le (Nat.cast_nonneg _)) (by linarith)
      have h4 : 0 ≤ (inp.C.n : ℤ) * (e - 1) := mul_nonneg hn0.le (by linarith)
      rw [heq]
      nlinarith [h2, h3, h4]
    nlinarith
  rw [DPlace.res, Laurent.res]
  exact HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast (show (-1 : ℤ) < 0 by norm_num)) htot)

/-- **No residue at infinity off `y⁰`:** at a place with `ord x = −e < 0`, `a(x)·yᵏ dx` (`1 ≤ k < n`)
has residue `0`, for every `a ∈ Ck(x)`. -/
theorem res_inf_y {inp : AlgInput} (hS : superM1 inp.C = true) (R : AlgReal inp Ck L) (p : DPlace Ck L)
    {e : ℤ} (he : 0 < e) (hx : (p.φ R.x).orderTop = ((-e : ℤ) : WithTop ℤ)) {k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k < inp.C.n) (a : RatFunc Ck) : p.res ((R.toG hS).ψ a * R.y ^ k) = 0 := by
  obtain ⟨Tq, hT, hn2, hd2, hgcd, hdk, -⟩ := infData_facts hS
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  refine res_inf_y_of hT (by omega) R (R.deg hS) p he hx hk1 hkn (fun hdvd => ?_) a
  have h2 : inp.C.n ∣ k := (Nat.Coprime.dvd_of_dvd_mul_right hgcd hdvd)
  have := Nat.le_of_dvd (by omega) h2
  omega

end AtInf

end Risch.AlgC.M1
