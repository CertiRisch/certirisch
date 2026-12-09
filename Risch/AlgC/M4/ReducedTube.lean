import Risch.AlgC.M4.LocalDVR
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.AdjoinRoot
import Risch.AlgC.M4.TopDefs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# ADR 0062: Lemma 6 (the reduced tube), by the local-DVR route (any characteristic)

`A = k⟦t⟧`, `R̄ ∈ A[y]` monic with `R̄ ≡ qᵉ (mod t)`, `q` irreducible, and `Ā = A[y]/(R̄)`.
1. `mk g` is a unit of `Ā` iff `q ∤ ḡ` (through the resultant), so `Ā` is local.
2. At a smooth point its maximal ideal is principal; with `LocalDVR.lean`, `Ā` is a DVR.
3. `Res(R̄, ·)` is multiplicative mod `R̄`, units have unit resultants, and `Res(R̄, t) = t^{deg R̄}`: so
   `ord_t Res(R̄, ψ) = M·deg R̄` forces `v(ψ) = M·v(t)`, and `t^M ∣ ψ` in `Ā`.

Stage 1: the unit criterion.
-/

open Polynomial

namespace Risch.AlgC.M4

variable {k : Type*} [Field k]

local notation "A" => PowerSeries k

theorem isUnit_mk_iff_isCoprime (R g : A[X]) : IsUnit (AdjoinRoot.mk R g) ↔ IsCoprime R g := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨h, hh⟩ := AdjoinRoot.mk_surjective (u⁻¹ : (AdjoinRoot R)ˣ).val
    have : AdjoinRoot.mk R (g * h - 1) = 0 := by
      rw [map_sub, map_mul, map_one, hh, ← hu, Units.mul_inv, sub_self]
    obtain ⟨c, hc⟩ := AdjoinRoot.mk_eq_zero.1 this
    exact ⟨-c, h, by linear_combination hc⟩
  · rintro ⟨a, b, hab⟩
    have := congrArg (AdjoinRoot.mk R) hab
    rw [map_add, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add, map_one] at this
    exact isUnit_iff_exists_inv.2 ⟨AdjoinRoot.mk R b, by rw [mul_comm]; exact this⟩

/-- **The unit criterion.** For `R̄` monic with `R̄ ≡ qᵉ (mod t)`, `e ≥ 1`, `q` irreducible: `mk g` is a unit iff
`q ∤ ḡ`. -/
theorem isUnit_mk_iff (R : A[X]) (hR : R.Monic) (q : k[X]) (hq : Irreducible q) (e : ℕ) (he : 1 ≤ e)
    (hRq : R.map PowerSeries.constantCoeff = q ^ e) (g : A[X]) :
    IsUnit (AdjoinRoot.mk R g) ↔ ¬ q ∣ g.map PowerSeries.constantCoeff := by
  rw [isUnit_mk_iff_isCoprime, ← isUnit_resultant_iff_isCoprime hR, PowerSeries.isUnit_iff_constantCoeff,
    isUnit_iff_ne_zero]
  have hRm : (R.map PowerSeries.constantCoeff).Monic := hR.map _
  have hdeg := natDegree_map_le (f := PowerSeries.constantCoeff (R := k)) (p := g)
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hdeg
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← resultant_map_map, hj, resultant_add_right_deg _ _ _ _ j le_rfl, coeff_map, hR.coeff_natDegree, map_one,
    one_pow, one_mul, ← hR.natDegree_map PowerSeries.constantCoeff, ← isUnit_iff_ne_zero,
    isUnit_resultant_iff_isCoprime hRm, hRq]
  rw [IsCoprime.pow_left_iff (by omega), Irreducible.coprime_iff_not_dvd hq]

/-! ### Stage 2: local, with a principal maximal ideal -/

theorem exists_C_X_mul (g : A[X]) (hg : g.map PowerSeries.constantCoeff = 0) :
    ∃ r : A[X], g = Polynomial.C PowerSeries.X * r := by
  have : Polynomial.C (PowerSeries.X : A) ∣ g := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    rw [PowerSeries.X_dvd_iff]
    have := congrArg (fun f => f.coeff i) hg
    simpa [coeff_map] using this
  obtain ⟨r, hr⟩ := this
  exact ⟨r, hr⟩

/-- Every `g` is `q̃·h̃ + t·r` when `q ∣ ḡ` (`q̃`, `h̃` the constant lifts). -/
theorem exists_decomp (q : k[X]) (g : A[X]) (hq : q ∣ g.map PowerSeries.constantCoeff) :
    ∃ h r : A[X], g = q.map PowerSeries.C * h + Polynomial.C PowerSeries.X * r := by
  obtain ⟨h, hh⟩ := hq
  have hcc : (PowerSeries.constantCoeff : A →+* k).comp PowerSeries.C = RingHom.id k :=
    RingHom.ext fun a => by simp
  obtain ⟨r, hr⟩ := exists_C_X_mul (g - q.map PowerSeries.C * h.map PowerSeries.C) (by
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_map, Polynomial.map_map, hcc, Polynomial.map_id,
      Polynomial.map_id, hh, sub_self])
  exact ⟨h.map PowerSeries.C, r, by rw [← hr]; ring⟩

variable (R : (PowerSeries k)[X]) (hR : R.Monic) (q : k[X]) (hq : Irreducible q) (e : ℕ) (he : 1 ≤ e)
  (hRq : R.map PowerSeries.constantCoeff = q ^ e)
include hR hq he hRq

theorem natDegree_R_pos : 0 < R.natDegree := by
  have h1 := congrArg natDegree hRq
  rw [hR.natDegree_map, natDegree_pow] at h1
  have hq1 : 0 < q.natDegree := natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hq)
  rw [h1]; positivity

omit he in
theorem nontrivial_adjoinRoot (he : 1 ≤ e) : Nontrivial (AdjoinRoot R) :=
  AdjoinRoot.nontrivial R (by
    rw [degree_eq_natDegree hR.ne_zero]
    exact_mod_cast (natDegree_R_pos R hR q hq e he hRq).ne')

theorem isLocalRing_adjoinRoot : IsLocalRing (AdjoinRoot R) := by
  haveI := nontrivial_adjoinRoot R hR q hq e hRq he
  refine IsLocalRing.of_nonunits_add fun a b ha hb => ?_
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective a
  obtain ⟨h, rfl⟩ := AdjoinRoot.mk_surjective b
  have hg := not_not.1 (mt (isUnit_mk_iff R hR q hq e he hRq g).2 ha)
  have hh := not_not.1 (mt (isUnit_mk_iff R hR q hq e he hRq h).2 hb)
  rw [mem_nonunits_iff, ← map_add, isUnit_mk_iff R hR q hq e he hRq, not_not, Polynomial.map_add]
  exact dvd_add hg hh

/-! ### Stage 3: the resultant counts the valuation -/

omit hq he hRq in
theorem res_pad (g : (PowerSeries k)[X]) (n : ℕ) (hn : g.natDegree ≤ n) :
    resultant R g R.natDegree n = resultant R g := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [resultant_add_right_deg _ _ _ _ j le_rfl, hR.coeff_natDegree, one_pow, one_mul]

omit hq he hRq in
theorem res_add_mul (g w : (PowerSeries k)[X]) : resultant R (g + R * w) = resultant R g := by
  set N := w.natDegree + R.natDegree + g.natDegree
  have h1 : (g + R * w).natDegree ≤ N := by
    refine (natDegree_add_le _ _).trans (max_le (by omega) ?_)
    exact natDegree_mul_le.trans (by omega)
  rw [← res_pad R hR _ N h1, resultant_add_mul_right _ _ _ _ _ (by omega) le_rfl, res_pad R hR _ N (by omega)]

omit hq he hRq in
theorem res_mk_eq (g g' : (PowerSeries k)[X]) (h : AdjoinRoot.mk R g = AdjoinRoot.mk R g') :
    resultant R g = resultant R g' := by
  obtain ⟨w, hw⟩ := AdjoinRoot.mk_eq_mk.1 h
  rw [show g = g' + R * w by linear_combination hw, res_add_mul R hR]

omit hq he hRq in
theorem res_mul (g h : (PowerSeries k)[X]) : resultant R (g * h) = resultant R g * resultant R h := by
  rw [← resultant_mul_right R g h R.natDegree le_rfl, res_pad R hR _ _ natDegree_mul_le]

omit hq he hRq in
theorem res_C (a : PowerSeries k) : resultant R (Polynomial.C a) = a ^ R.natDegree := by
  rw [show resultant R (Polynomial.C a) = resultant R (Polynomial.C a) R.natDegree 0 by
    rw [natDegree_C]]
  exact resultant_C_zero_right _ _ _

omit hq he hRq in
theorem res_pow (g : (PowerSeries k)[X]) (m : ℕ) : resultant R (g ^ m) = resultant R g ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero, ← C_1, res_C R hR, one_pow]
  | succ m ih => rw [pow_succ, res_mul R hR, ih, pow_succ]

omit hq he hRq in
theorem order_res_unit (g : (PowerSeries k)[X]) (hg : IsUnit (AdjoinRoot.mk R g)) :
    (resultant R g).order = 0 := by
  rw [isUnit_mk_iff_isCoprime, ← isUnit_resultant_iff_isCoprime hR, PowerSeries.isUnit_iff_constantCoeff,
    isUnit_iff_ne_zero] at hg
  by_contra h
  exact hg (PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.1 h)

omit hq he hRq in
theorem res_zero_of_dvd (hdeg : 0 < R.natDegree) (g : (PowerSeries k)[X]) (hg : AdjoinRoot.mk R g = 0) :
    resultant R g = 0 := by
  rw [res_mk_eq R hR g 0 (by rw [hg, map_zero]), resultant, ← resultant, resultant_zero_right,
    zero_pow hdeg.ne', zero_mul]

omit hR hq he hRq in
theorem order_pow_PS (f : PowerSeries k) (m : ℕ) : (f ^ m).order = m * f.order := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, PowerSeries.order_mul, ih]; push_cast; ring

/-- **The count.** If the maximal ideal of `Ā` is `(mk P)` and `ord_t Res(R̄, ψ) = M·deg R̄`, then `ψ ≡ t^M·s`. -/
theorem tube_div [IsNoetherianRing (AdjoinRoot R)] (P : (PowerSeries k)[X])
    (hmax : @IsLocalRing.maximalIdeal (AdjoinRoot R) _ (isLocalRing_adjoinRoot R hR q hq e he hRq) =
      Ideal.span {AdjoinRoot.mk R P})
    (ψ : (PowerSeries k)[X]) (M : ℕ) (hN : (resultant R ψ).order = (M * R.natDegree : ℕ)) :
    ∃ s : (PowerSeries k)[X], R ∣ ψ - Polynomial.C (PowerSeries.X ^ M) * s := by
  letI := isLocalRing_adjoinRoot R hR q hq e he hRq
  have hdeg := natDegree_R_pos R hR q hq e he hRq
  have hψ0 : AdjoinRoot.mk R ψ ≠ 0 := fun h => by
    rw [res_zero_of_dvd R hR hdeg ψ h, PowerSeries.order_zero] at hN; exact ENat.top_ne_coe _ hN
  have hX0 : AdjoinRoot.mk R (Polynomial.C PowerSeries.X) ≠ 0 := fun h => by
    have := res_zero_of_dvd R hR hdeg _ h
    rw [res_C R hR] at this
    exact pow_ne_zero _ PowerSeries.X_ne_zero this
  obtain ⟨v, u, hu, hv⟩ := exists_pow_mul_unit _ hmax _ hψ0
  obtain ⟨a, w, hw, ha⟩ := exists_pow_mul_unit _ hmax _ hX0
  obtain ⟨u', rfl⟩ := AdjoinRoot.mk_surjective u
  obtain ⟨w', rfl⟩ := AdjoinRoot.mk_surjective w
  have hψ : resultant R ψ = resultant R P ^ v * resultant R u' := by
    rw [res_mk_eq R hR ψ (P ^ v * u') (by rw [hv, map_mul, map_pow]), res_mul R hR, res_pow R hR]
  have hXr : PowerSeries.X ^ R.natDegree = resultant R P ^ a * resultant R w' := by
    rw [← res_C R hR, res_mk_eq R hR _ (P ^ a * w') (by rw [ha, map_mul, map_pow]), res_mul R hR, res_pow R hR]
  have hu0 := order_res_unit R hR u' hu
  have hw0 := order_res_unit R hR w' hw
  have h1 := congrArg PowerSeries.order hXr
  rw [PowerSeries.order_X_pow, PowerSeries.order_mul, order_pow_PS, hw0, add_zero] at h1
  have h2 := congrArg PowerSeries.order hψ
  rw [PowerSeries.order_mul, order_pow_PS, hu0, add_zero, hN] at h2
  -- `o` is a positive natural number
  obtain ⟨o', ho'⟩ := ENat.ne_top_iff_exists.1 (show (resultant R P).order ≠ ⊤ from fun ho => by
    rw [ho] at h1
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · rw [h0, Nat.cast_zero, zero_mul] at h1; norm_cast at h1; omega
    · rw [ENat.mul_top (by exact_mod_cast h0.ne')] at h1; exact ENat.coe_ne_top _ h1)
  rw [← ho'] at h1 h2
  norm_cast at h1 h2
  have ho0 : o' ≠ 0 := by rintro rfl; rw [mul_zero] at h1; omega
  have hv' : v = M * a := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero ho0)
    rw [← h2, h1]; ring
  -- `mk ψ = t^M·(w⁻¹)^M·u`
  have hwu : IsUnit (AdjoinRoot.mk R w') := hw
  obtain ⟨s, hs⟩ := AdjoinRoot.mk_surjective ((hwu.unit⁻¹ : (AdjoinRoot R)ˣ).val ^ M * AdjoinRoot.mk R u')
  refine ⟨s, AdjoinRoot.mk_eq_zero.1 ?_⟩
  rw [map_sub, map_mul, hs, map_pow, hv, hv', pow_mul']
  have hπa : AdjoinRoot.mk R P ^ a = AdjoinRoot.mk R (Polynomial.C PowerSeries.X) * (hwu.unit⁻¹ : (AdjoinRoot R)ˣ).val := by
    rw [ha, mul_assoc, IsUnit.mul_val_inv, mul_one]
  rw [hπa, map_pow]
  ring

/-! ### The two principal cases -/

theorem mk_CX_nonunit : ¬ IsUnit (AdjoinRoot.mk R (Polynomial.C (PowerSeries.X : PowerSeries k))) := by
  rw [isUnit_mk_iff R hR q hq e he hRq, not_not, Polynomial.map_C, PowerSeries.constantCoeff_X, map_zero]
  exact dvd_zero q

theorem mk_q_nonunit : ¬ IsUnit (AdjoinRoot.mk R (q.map (PowerSeries.C : k →+* PowerSeries k))) := by
  rw [isUnit_mk_iff R hR q hq e he hRq, not_not, Polynomial.map_map,
    show (PowerSeries.constantCoeff : PowerSeries k →+* k).comp PowerSeries.C = RingHom.id k from
      RingHom.ext fun a => by simp, Polynomial.map_id]

/-- Case `e = 1`: the maximal ideal is `(t)`. -/
theorem maximalIdeal_eq_t (h1 : e = 1) :
    @IsLocalRing.maximalIdeal (AdjoinRoot R) _ (isLocalRing_adjoinRoot R hR q hq e he hRq) =
      Ideal.span {AdjoinRoot.mk R (Polynomial.C PowerSeries.X)} := by
  letI := isLocalRing_adjoinRoot R hR q hq e he hRq
  ext z
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro hz
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective z
    have hg := not_not.1 (mt (isUnit_mk_iff R hR q hq e he hRq g).2 hz)
    obtain ⟨h, r, rfl⟩ := exists_decomp q g hg
    obtain ⟨s, hs⟩ := exists_C_X_mul (q.map PowerSeries.C - R) (by
      rw [Polynomial.map_sub, hRq, h1, pow_one, Polynomial.map_map,
        show (PowerSeries.constantCoeff : PowerSeries k →+* k).comp PowerSeries.C = RingHom.id k from
          RingHom.ext fun a => by simp, Polynomial.map_id, sub_self])
    have hq' : q.map PowerSeries.C = R + Polynomial.C PowerSeries.X * s := by rw [← hs]; ring
    rw [Ideal.mem_span_singleton']
    refine ⟨AdjoinRoot.mk R s * AdjoinRoot.mk R h + AdjoinRoot.mk R r, ?_⟩
    rw [map_add, map_mul, map_mul, hq', map_add, AdjoinRoot.mk_self, zero_add, map_mul]
    ring
  · intro hz
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    intro hu
    exact mk_CX_nonunit R hR q hq e he hRq (isUnit_of_mul_isUnit_right hu)

/-- Case `F̄_x ≠ 0`: if `t·U = −q̃ᵉ·T` in `Ā` with `U`, `T` units, the maximal ideal is `(q̃)`. -/
theorem maximalIdeal_eq_q (U T : (PowerSeries k)[X]) (hU : IsUnit (AdjoinRoot.mk R U))
    (hT : IsUnit (AdjoinRoot.mk R T))
    (hrel : AdjoinRoot.mk R (Polynomial.C PowerSeries.X) * AdjoinRoot.mk R U =
      -(AdjoinRoot.mk R (q.map PowerSeries.C)) ^ e * AdjoinRoot.mk R T) :
    @IsLocalRing.maximalIdeal (AdjoinRoot R) _ (isLocalRing_adjoinRoot R hR q hq e he hRq) =
      Ideal.span {AdjoinRoot.mk R (q.map PowerSeries.C)} := by
  letI := isLocalRing_adjoinRoot R hR q hq e he hRq
  have ht : AdjoinRoot.mk R (Polynomial.C PowerSeries.X) =
      AdjoinRoot.mk R (q.map PowerSeries.C) * (-(AdjoinRoot.mk R (q.map PowerSeries.C)) ^ (e - 1) *
        AdjoinRoot.mk R T * (hU.unit⁻¹ : (AdjoinRoot R)ˣ).val) := by
    have := congrArg (· * (hU.unit⁻¹ : (AdjoinRoot R)ˣ).val) hrel
    simp only [mul_assoc, IsUnit.mul_val_inv, mul_one] at this
    rw [this]
    obtain ⟨e', rfl⟩ := Nat.exists_eq_add_of_le he
    rw [Nat.add_sub_cancel_left, add_comm, pow_succ]
    ring
  ext z
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro hz
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective z
    have hg := not_not.1 (mt (isUnit_mk_iff R hR q hq e he hRq g).2 hz)
    obtain ⟨h, r, rfl⟩ := exists_decomp q g hg
    rw [Ideal.mem_span_singleton']
    refine ⟨AdjoinRoot.mk R h + -(AdjoinRoot.mk R (q.map PowerSeries.C)) ^ (e - 1) * AdjoinRoot.mk R T *
      (hU.unit⁻¹ : (AdjoinRoot R)ˣ).val * AdjoinRoot.mk R r, ?_⟩
    rw [map_add, map_mul, map_mul, ht]
    ring
  · intro hz
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    intro hu
    exact mk_q_nonunit R hR q hq e he hRq (isUnit_of_mul_isUnit_right hu)

end Risch.AlgC.M4

/-! ### Assembly: Lemma 6 over any field -/

namespace Risch.AlgC.M4

open Polynomial

variable {k : Type} [Field k]

/-- The coefficients of `c(x + t)` from `t¹` on: `c(x + t) = c(x) + t·dq`. -/
noncomputable def dq (x : k) (c : k[X]) : PowerSeries k := PowerSeries.mk fun n => (c.comp (X + C x)).coeff (n + 1)

theorem coe_comp_eq (x : k) (c : k[X]) :
    ((c.comp (X + C x) : k[X]) : PowerSeries k) = PowerSeries.C (c.eval x) + PowerSeries.X * dq x c := by
  ext n
  cases n with
  | zero => simp [Polynomial.coeff_coe, coeff_zero_eq_eval_zero, eval_comp]
  | succ n => simp [Polynomial.coeff_coe, dq, PowerSeries.coeff_succ_X_mul]

theorem cc_dq (x : k) (c : k[X]) : PowerSeries.constantCoeff (dq x c) = (derivative c).eval x := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, dq, PowerSeries.coeff_mk, zero_add, ← taylor_apply,
    taylor_coeff_one]

theorem dq_zero (x : k) : dq x 0 = 0 := by ext n; simp [dq]

theorem coeff_sum_monomial' {S : Type*} [Semiring S] (s : Finset ℕ) (g : ℕ → S) (n : ℕ) :
    (∑ i ∈ s, monomial i (g i)).coeff n = if n ∈ s then g n else 0 := by
  classical
  simp only [finsetSum_coeff, coeff_monomial]; rw [Finset.sum_ite_eq']

theorem coeff_dXL' (F : k[X][X]) (i : ℕ) : (dXL F).coeff i = derivative (F.coeff i) := by
  classical
  rw [dXL, coeff_sum_monomial']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

/-- The shifted curve, its value at `t = 0`, and its `t`-derivative: `F(x + t, y) = F(x, y) + t·G`. -/
theorem taylor_t (F : k[X][X]) (x : k) :
    ∃ G : (PowerSeries k)[X], F.map (coeToPowerSeries.ringHom.comp (compRingHom (X + C x))) =
      (F.map (evalRingHom x)).map PowerSeries.C + Polynomial.C PowerSeries.X * G ∧
      G.map PowerSeries.constantCoeff = (dXL F).map (evalRingHom x) := by
  classical
  refine ⟨∑ i ∈ F.support, monomial i (dq x (F.coeff i)), ?_, ?_⟩
  · ext1 i
    rw [coeff_map, coeff_add, coeff_map, coeff_map, coeff_C_mul, coeff_sum_monomial']
    simp only [RingHom.coe_comp, Function.comp_apply, coe_compRingHom, coeToPowerSeries.ringHom_apply,
      coe_evalRingHom]
    rw [coe_comp_eq]
    split_ifs with h
    · rfl
    · rw [notMem_support_iff.mp h, dq_zero]
  · ext1 i
    rw [coeff_map, coeff_map, coeff_sum_monomial', coe_evalRingHom, coeff_dXL']
    split_ifs with h
    · rw [cc_dq]
    · rw [notMem_support_iff.mp h, derivative_zero, eval_zero, map_zero]

theorem shift_map_cc (F : k[X][X]) (x : k) :
    (F.map (coeToPowerSeries.ringHom.comp (compRingHom (X + C x)))).map PowerSeries.constantCoeff =
      F.map (evalRingHom x) := by
  rw [Polynomial.map_map]
  congr 1
  refine Polynomial.ringHom_ext (fun a => by simp) ?_
  simp

variable (ι : k →+* AlgebraicClosure k)

theorem evalAt_map_alg (F : k[X][X]) (x : k) (y : AlgebraicClosure k) :
    evalAt (F.map (mapRingHom ι)) (ι x) y = ((F.map (evalRingHom x)).map ι).eval y := by
  simp only [evalAt, Polynomial.map_map]
  congr 2
  refine Polynomial.ringHom_ext (fun a => by simp) (by simp)

theorem dXL_map_alg (F : k[X][X]) : dXL (F.map (mapRingHom ι)) = (dXL F).map (mapRingHom ι) := by
  ext1 i
  rw [coeff_dXL', coeff_map, coeff_map, coeff_dXL', coe_mapRingHom, derivative_map]

theorem eval_derivative_of_sq_dvd {S : Type*} [CommRing S] (P : S[X]) (a : S) (h : (X - C a) ^ 2 ∣ P) :
    (derivative P).eval a = 0 := by
  obtain ⟨r, rfl⟩ := h
  simp [derivative_mul, derivative_pow]

/-- **Lemma 6 over any field `k`.** -/
theorem reduced_tube (Fbar : k[X][X]) (n : ℕ)
    (hsm : SmoothProjP n (Fbar.map (mapRingHom (algebraMap k (AlgebraicClosure k)))))
    (xA : k) (Rbar T : (PowerSeries k)[X]) (hR : Rbar.Monic) (hT : T.Monic)
    (hfac : Fbar.map (coeToPowerSeries.ringHom.comp (compRingHom (X + C xA))) = Rbar * T)
    (hcop : IsCoprime (Rbar.map PowerSeries.constantCoeff) (T.map PowerSeries.constantCoeff))
    (q : k[X]) (hq : Irreducible q) (e : ℕ) (hRq : Rbar.map PowerSeries.constantCoeff = q ^ e)
    (ψ : (PowerSeries k)[X]) (M : ℕ) (hN : (resultant Rbar ψ).order = (M * Rbar.natDegree : ℕ)) :
    ∃ s : (PowerSeries k)[X], Rbar ∣ ψ - Polynomial.C (PowerSeries.X ^ M) * s := by
  rcases Nat.eq_zero_or_pos e with he0 | hepos
  · subst he0
    have hdeg : Rbar.natDegree = 0 := by
      have := congrArg natDegree hRq
      rwa [hR.natDegree_map, pow_zero, natDegree_one] at this
    exact ⟨0, by rw [eq_one_of_monic_natDegree_zero hR hdeg]; exact one_dvd _⟩
  have he : 1 ≤ e := hepos
  have hcc : (PowerSeries.constantCoeff : PowerSeries k →+* k).comp PowerSeries.C = RingHom.id k :=
    RingHom.ext fun a => by simp
  obtain ⟨G, hG, hGc⟩ := taylor_t Fbar xA
  have hF0 : Fbar.map (evalRingHom xA) = q ^ e * T.map PowerSeries.constantCoeff := by
    rw [← shift_map_cc, hfac, Polynomial.map_mul, hRq]
  -- `T̃`, the constant lift of `T mod t`, is a unit of `Ā`
  set Tt := (T.map PowerSeries.constantCoeff).map (PowerSeries.C : k →+* PowerSeries k)
  have hTt : IsUnit (AdjoinRoot.mk Rbar Tt) := by
    rw [isUnit_mk_iff Rbar hR q hq e he hRq, Polynomial.map_map, hcc, Polynomial.map_id]
    have hc : IsCoprime q (T.map PowerSeries.constantCoeff) :=
      IsCoprime.of_isCoprime_of_dvd_left (by rw [← hRq]; exact hcop) (dvd_pow_self q (by omega))
    exact (hq.coprime_iff_not_dvd).1 hc
  -- the relation `t·G = −q̃ᵉ·T̃` in `Ā`
  have hrel : AdjoinRoot.mk Rbar (Polynomial.C PowerSeries.X) * AdjoinRoot.mk Rbar G =
      -(AdjoinRoot.mk Rbar (q.map PowerSeries.C)) ^ e * AdjoinRoot.mk Rbar Tt := by
    have h0 := congrArg (AdjoinRoot.mk Rbar) hfac
    rw [map_mul, AdjoinRoot.mk_self, zero_mul, hG, hF0, Polynomial.map_mul, Polynomial.map_pow, map_add, map_mul,
      map_mul, map_pow] at h0
    have hneg : (-(AdjoinRoot.mk Rbar (q.map PowerSeries.C)) ^ e) = -(AdjoinRoot.mk Rbar (q.map PowerSeries.C) ^ e) := by
      ring
    rw [hneg]
    linear_combination h0
  -- a root `η ∈ k̄` of `q`, and smoothness there
  set ι := algebraMap k (AlgebraicClosure k)
  have hqdeg : (q.map ι).degree ≠ 0 := by
    rw [degree_map]; exact (degree_pos_of_irreducible hq).ne'
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_root (q.map ι) hqdeg
  have hqη : (q.map ι).eval η = 0 := hη
  have hF0η : evalAt (Fbar.map (mapRingHom ι)) (ι xA) η = 0 := by
    rw [evalAt_map_alg, hF0, Polynomial.map_mul, eval_mul, Polynomial.map_pow, eval_pow, hqη,
      zero_pow (by omega), zero_mul]
  haveI : IsNoetherianRing (AdjoinRoot Rbar) := inferInstance
  rcases hsm.1 (ι xA) η hF0η with hx | hy
  · -- `F̄_x ≠ 0`: the maximal ideal is `(q̃)`
    rw [dXL_map_alg, evalAt_map_alg] at hx
    have hGu : IsUnit (AdjoinRoot.mk Rbar G) := by
      rw [isUnit_mk_iff Rbar hR q hq e he hRq, hGc]
      rintro ⟨r, hr⟩
      apply hx
      rw [hr, Polynomial.map_mul, eval_mul, hqη, zero_mul]
    exact tube_div Rbar hR q hq e he hRq _
      (maximalIdeal_eq_q Rbar hR q hq e he hRq G Tt hGu hTt hrel) ψ M hN
  · -- `F̄_y ≠ 0`: `e = 1`, and the maximal ideal is `(t)`
    have h1 : e = 1 := by
      by_contra hne
      have h2 : 2 ≤ e := by omega
      apply hy
      rw [derivative_map, evalAt_map_alg, ← derivative_map, ← derivative_map]
      refine eval_derivative_of_sq_dvd _ η ?_
      rw [hF0, Polynomial.map_mul, Polynomial.map_pow]
      refine Dvd.dvd.mul_right (dvd_trans (pow_dvd_pow_of_dvd (dvd_iff_isRoot.2 hη) 2) ?_) _
      exact pow_dvd_pow _ h2
    exact tube_div Rbar hR q hq e he hRq _ (maximalIdeal_eq_t Rbar hR q hq e he hRq h1) ψ M hN

end Risch.AlgC.M4
