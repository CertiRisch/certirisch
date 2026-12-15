import Risch.GC.C3.Chain
import Risch.AlgC.M4.P3.H3

/-!
# ADR 0065 C3: Trager's Lemma [2] along an expansion (pp. 46–47)

For an expansion `ε : FF C → L((t))` (`ε(x) = Xs`, `ε(y) = Ys`, `ℚ`-linear) with `Xs′` of order `e − 1`:
* `exists_biv`: every `z ∈ FF C` is `Q(x, y)/q(x)`;
* `ord_ofPS`: the order of a power series is its Laurent order;
* **`order_eps_deriv`** (Lemma [2]): if `ord ε(z) ≠ 0` then `ord ε(z′) = ord ε(z) − e`;
* **`order_eps_deriv_ge`** (the inequality behind Lemma [1]): `ε(z′) = 0` or `ord ε(z′) ≥ ord ε(z) − e`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C3

open Polynomial Risch.GC CompPoly Risch.AlgC.M4
open scoped Differential Risch

local notation "ofPS" => HahnSeries.ofPowerSeries ℤ

section Ord

variable {L : Type} [Field L]

lemma ord_ofPS_nonneg (F : PowerSeries L) : 0 ≤ (ofPS L F).order := by
  by_cases hf : ofPS L F = 0
  · rw [hf, HahnSeries.order_zero]
  by_contra hlt
  refine HahnSeries.coeff_order_eq_zero.not.mpr hf ?_
  rw [PowerSeries.coeff_coe, if_pos (not_le.mp hlt)]

lemma ord_ofPS_unit {F : PowerSeries L} (hF : PowerSeries.constantCoeff F ≠ 0) : (ofPS L F).order = 0 := by
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero ?_) (ord_ofPS_nonneg F)
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, LaurentSeries.coeff_coe_powerSeries,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact hF

/-- The Laurent order of a nonzero power series is its order. -/
lemma ord_ofPS {F : PowerSeries L} (hF : F ≠ 0) : (ofPS L F).order = (F.order.toNat : ℤ) := by
  have hFu : F = PowerSeries.X ^ F.order.toNat * F.divXPowOrder := PowerSeries.X_pow_order_mul_divXPowOrder.symm
  have hu : PowerSeries.constantCoeff F.divXPowOrder ≠ 0 := by
    rw [Ne, PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff]; exact hF
  have hu0 : ofPS L F.divXPowOrder ≠ 0 := fun h => hu (by
    rw [show F.divXPowOrder = 0 from HahnSeries.ofPowerSeries_injective (by rw [h, map_zero]), map_zero])
  conv_lhs => rw [hFu]
  rw [map_mul, HahnSeries.ofPowerSeries_X_pow, HahnSeries.order_mul (by simp) hu0,
    ord_ofPS_unit hu, add_zero, HahnSeries.order_single (one_ne_zero)]

/-- The derivative lowers the order by at most one. -/
lemma le_order_derivative (F : PowerSeries L) :
    F.order.toNat ≤ (PowerSeries.derivative (R := L) F).order.toNat + 1 ∨ PowerSeries.derivative (R := L) F = 0 := by
  by_cases h0 : PowerSeries.derivative (R := L) F = 0
  · exact Or.inr h0
  left
  have hc := PowerSeries.coeff_order h0
  rw [PowerSeries.coeff_derivative] at hc
  by_contra hlt
  push_neg at hlt
  apply hc
  have hFne : F ≠ 0 := by rintro rfl; exact h0 (by simp)
  have : (((PowerSeries.derivative (R := L) F).order.toNat + 1 : ℕ) : ℕ∞) < F.order := by
    rw [← ENat.coe_toNat (show F.order ≠ ⊤ by rwa [Ne, PowerSeries.order_eq_top])]; exact_mod_cast hlt
  rw [PowerSeries.coeff_of_lt_order _ this, zero_mul]

/-- `X^(ord N − 1)` divides `N′`. -/
lemma X_pow_dvd_derivative (N : PowerSeries L) :
    PowerSeries.X ^ (N.order.toNat - 1) ∣ PowerSeries.derivative (R := L) N := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hm
  rw [PowerSeries.coeff_derivative]
  by_cases hN : N = 0
  · simp [hN]
  have : ((m + 1 : ℕ) : ℕ∞) < N.order := by
    rw [← ENat.coe_toNat (show N.order ≠ ⊤ by rwa [Ne, PowerSeries.order_eq_top])]; exact_mod_cast (by omega)
  rw [PowerSeries.coeff_of_lt_order _ this, zero_mul]

lemma X_pow_order_dvd (N : PowerSeries L) : PowerSeries.X ^ N.order.toNat ∣ N :=
  ⟨N.divXPowOrder, PowerSeries.X_pow_order_mul_divXPowOrder.symm⟩

lemma ord_ne_top {N : PowerSeries L} (hN : N ≠ 0) : N.order = (N.order.toNat : ℕ∞) :=
  (ENat.coe_toNat (by rwa [Ne, PowerSeries.order_eq_top])).symm

/-- The Laurent orders in the cleared identity. -/
lemma ord_cleared {N D : PowerSeries L} (hN : N ≠ 0) (hD : D ≠ 0) {w : LaurentSeries L} (hw : w ≠ 0)
    (h : ofPS L D * w = ofPS L N) : w.order = (N.order.toNat : ℤ) - D.order.toNat := by
  have hD0 : ofPS L D ≠ 0 := fun h0 => hD (HahnSeries.ofPowerSeries_injective (by rw [h0, map_zero]))
  have := congrArg HahnSeries.order h
  rw [HahnSeries.order_mul hD0 hw, ord_ofPS hD, ord_ofPS hN] at this
  omega

end Ord

section FF

/-- GI-D6's local instance (ADR 0032). -/
local instance instFactMonicC3o (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

variable {C : Curve} [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)
local notation "alg" => algebraMap (Polynomial ℚ) (RatFunc ℚ)

/-- Every element of `FF C` is `Q(x, y)/q(x)`. -/
lemma exists_biv (z : FF C) : ∃ (Q : ℚ[X][X]) (q : ℚ[X]), q ≠ 0 ∧ ιA q * z = Polynomial.eval₂ ιA (yF C) Q := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
  obtain ⟨b, hb, hspec⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℚ[X]) p
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors ℚ[X]) p, b, nonZeroDivisors.ne_zero hb, ?_⟩
  have hmap : (IsLocalization.integerNormalization (nonZeroDivisors ℚ[X]) p).map alg =
      Polynomial.C (alg b) * p := by
    rw [hspec, Algebra.smul_def, Polynomial.algebraMap_apply]
  rw [eval₂_eq_aeval_map, hmap, map_mul, Polynomial.aeval_C, ← IsScalarTower.algebraMap_apply]
  congr 1
  exact (AdjoinRoot.aeval_eq p).symm

section Eps

variable {L : Type} [Field L] [Algebra ℚ L] [CharZero L]
variable (ε : FF C →+* LaurentSeries L) (Xs Ys : PowerSeries L)
  (hεx : ε (xF C) = ofPS L Xs) (hεK : ∀ a : ℚ, ε (algebraMap ℚ (FF C) a) = HahnSeries.C (algebraMap ℚ L a))
  (hεy : ε (yF C) = ofPS L Ys) (e : ℕ) (hXo : (PowerSeries.derivative (R := L) Xs).order = ((e - 1 : ℕ) : ℕ∞))
  (he : 1 ≤ e)
include hεx hεK hεy hXo he

local notation "dS" => PowerSeries.derivative (R := L)
local notation "mL" => mapRingHom (algebraMap ℚ L)

/-- The cleared form: `ψ(D)²·ε(z′)·ψ(Xs′) = ψ(N′D − ND′)` and `ψ(D)·ε(z) = ψ(N)`, with `N, D ≠ 0` when `z ≠ 0`. -/
lemma eps_deriv_cleared (z : FF C) (hz : z ≠ 0) :
    ∃ N D : PowerSeries L, N ≠ 0 ∧ D ≠ 0 ∧ ofPS L D * ε z = ofPS L N ∧
      ofPS L D ^ 2 * ε (z′) * ofPS L (dS Xs) = ofPS L (dS N * D - N * dS D) := by
  have hK' : ∀ a : ℚ, ε (algebraMap ℚ (FF C) a) = HahnSeries.C (algebraMap ℚ L a) :=
    fun a => by simpa only [eq_ratCast] using hεK a
  obtain ⟨Q, q, hq, hQ⟩ := exists_biv z
  set N := evalSerL (Q.map mL) Xs Ys
  set D := Polynomial.aeval Xs (q.map (algebraMap ℚ L))
  have hεq : ∀ r : ℚ[X], ε (ιA r) = ofPS L (Polynomial.aeval Xs (r.map (algebraMap ℚ L))) := by
    intro r
    rw [Risch.GC.C2.eps_poly ε Xs hεx (fun a => by simpa only [eq_ratCast] using hεK a), Polynomial.aeval_map_algebraMap]
  have hεN : ε (Polynomial.eval₂ ιA (yF C) Q) = ofPS L N :=
    Risch.GC.C2.eps_biv ε Xs Ys hεx (fun a => by simpa only [eq_ratCast] using hεK a) hεy Q
  have hιq : ιA q ≠ 0 := fun h => hq ((map_eq_zero_iff _ (algebraMap_injective C)).1 h)
  have hD0 : ofPS L D ≠ 0 := by rw [← hεq]; exact (map_ne_zero ε).2 hιq
  have hDne : D ≠ 0 := fun h => hD0 (by rw [h, map_zero])
  have hN0 : ofPS L N ≠ 0 := by
    rw [← hεN, ← hQ]; exact (map_ne_zero ε).2 (mul_ne_zero hιq hz)
  have hNne : N ≠ 0 := fun h => hN0 (by rw [h, map_zero])
  have h1 : ofPS L D * ε z = ofPS L N := by rw [← hεq, ← map_mul, hQ, hεN]
  refine ⟨N, D, hNne, hDne, h1, ?_⟩
  -- differentiate `ιA q · z = Q(x, y)`
  have hd := congrArg (fun w : FF C => w′) hQ
  simp only [Derivation.leibniz, smul_eq_mul, Risch.GCInt.deriv_ιA] at hd
  have he2 := congrArg (fun w => ε w * ofPS L (dS Xs)) hd
  rw [eps_deriv ε Xs Ys hεx hεK hεy Q, map_add, map_mul, map_mul, hεq, hεq] at he2
  -- `D′ = q′(Xs)·Xs′`
  have hD' : dS D = Polynomial.aeval Xs ((Polynomial.derivative q).map (algebraMap ℚ L)) * dS Xs := by
    rw [Derivation.map_aeval, Polynomial.derivative_map, smul_eq_mul]
  rw [map_sub, map_mul, map_mul, hD', map_mul, ← h1]
  linear_combination (ofPS L D) * he2

/-- **Trager's Lemma [2]** along `ε` (pp. 46–47): if `ord ε(z) ≠ 0`, then `ord ε(z′) = ord ε(z) − e`. -/
theorem order_eps_deriv (z : FF C) (hz : z ≠ 0) (h0 : (ε z).order ≠ 0) :
    ε (z′) ≠ 0 ∧ (ε (z′)).order = (ε z).order - e := by
  obtain ⟨N, D, hN, hD, h1, h2⟩ := eps_deriv_cleared ε Xs Ys hεx hεK hεy e hXo he z hz
  have hεz : ε z ≠ 0 := (map_ne_zero ε).2 hz
  have hoz := ord_cleared hN hD hεz h1
  set a := N.order.toNat
  set b := D.order.toNat
  have hab : a ≠ b := fun h => h0 (by rw [hoz, h, sub_self])
  have hw := Risch.AlgC.M4.P3.order_wronskian D N b a 1 (ord_ne_top hD) (ord_ne_top hN)
    (by rw [Nat.cast_one, one_mul]; exact_mod_cast hab)
  set W := dS N * D - N * dS D
  have hWeq : D * dS N - ((1 : ℕ) : PowerSeries L) * dS D * N = W := by
    simp only [W, Nat.cast_one, one_mul]; ring
  rw [hWeq] at hw
  have hW0 : W ≠ 0 := by
    rintro h; rw [h, mul_zero, PowerSeries.order_zero] at hw; exact ENat.top_ne_natCast _ hw
  have hWo : W.order.toNat + 1 = b + a := by
    rw [PowerSeries.order_mul, PowerSeries.order_X, ord_ne_top hW0] at hw
    have : ((1 + W.order.toNat : ℕ) : ℕ∞) = ((b + a : ℕ) : ℕ∞) := by exact_mod_cast hw
    have := ENat.coe_inj.1 this
    omega
  have hD0 : ofPS L D ≠ 0 := fun h0 => hD (HahnSeries.ofPowerSeries_injective (by rw [h0, map_zero]))
  have hX0 : dS Xs ≠ 0 := by rintro h; rw [h, PowerSeries.order_zero] at hXo; exact ENat.top_ne_natCast _ hXo
  have hXP0 : ofPS L (dS Xs) ≠ 0 := fun h0 => hX0 (HahnSeries.ofPowerSeries_injective (by rw [h0, map_zero]))
  have hz' : ε (z′) ≠ 0 := by
    intro hz0
    rw [hz0, mul_zero, zero_mul] at h2
    exact hW0 (HahnSeries.ofPowerSeries_injective (by rw [← h2, map_zero]))
  refine ⟨hz', ?_⟩
  have ho := congrArg HahnSeries.order h2
  rw [HahnSeries.order_mul (mul_ne_zero (pow_ne_zero 2 hD0) hz') hXP0,
    HahnSeries.order_mul (pow_ne_zero 2 hD0) hz', pow_two, HahnSeries.order_mul hD0 hD0, ord_ofPS hD,
    ord_ofPS hX0, ord_ofPS hW0] at ho
  have hXt : (dS Xs).order.toNat = e - 1 := by rw [hXo]; rfl
  rw [hXt] at ho
  rw [hoz]
  omega

/-- The inequality behind **Lemma [1]**: `ε(z′) = 0` or `ord ε(z′) ≥ ord ε(z) − e`. -/
theorem order_eps_deriv_ge (z : FF C) (hz : z ≠ 0) :
    ε (z′) = 0 ∨ (ε z).order - e ≤ (ε (z′)).order := by
  obtain ⟨N, D, hN, hD, h1, h2⟩ := eps_deriv_cleared ε Xs Ys hεx hεK hεy e hXo he z hz
  by_cases hz' : ε (z′) = 0
  · exact Or.inl hz'
  right
  have hεz : ε z ≠ 0 := (map_ne_zero ε).2 hz
  have hoz := ord_cleared hN hD hεz h1
  set a := N.order.toNat
  set b := D.order.toNat
  set W := dS N * D - N * dS D
  have hD0 : ofPS L D ≠ 0 := fun h0 => hD (HahnSeries.ofPowerSeries_injective (by rw [h0, map_zero]))
  have hX0 : dS Xs ≠ 0 := by rintro h; rw [h, PowerSeries.order_zero] at hXo; exact ENat.top_ne_natCast _ hXo
  have hXP0 : ofPS L (dS Xs) ≠ 0 := fun h0 => hX0 (HahnSeries.ofPowerSeries_injective (by rw [h0, map_zero]))
  have hW0 : W ≠ 0 := by
    intro h; rw [h, map_zero] at h2
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hD0) hz') hXP0 h2
  -- `X^(a + b − 1) ∣ W`
  have hdvd : PowerSeries.X ^ (a + b - 1) ∣ W := by
    refine dvd_sub ?_ ?_
    · obtain ⟨u, hu⟩ := X_pow_dvd_derivative N
      obtain ⟨v, hv⟩ := X_pow_order_dvd D
      obtain ⟨k, hk⟩ : ∃ k, a - 1 + b = (a + b - 1) + k := ⟨_, (Nat.add_sub_of_le (by omega)).symm⟩
      refine ⟨PowerSeries.X ^ k * u * v, ?_⟩
      rw [hu, hv]
      have : PowerSeries.X ^ (a - 1) * u * (PowerSeries.X ^ b * v) =
          PowerSeries.X ^ (a - 1 + b) * (u * v) := by ring
      rw [this, hk, pow_add]
      ring
    · obtain ⟨u, hu⟩ := X_pow_order_dvd N
      obtain ⟨v, hv⟩ := X_pow_dvd_derivative D
      obtain ⟨k, hk⟩ : ∃ k, a + (b - 1) = (a + b - 1) + k := ⟨_, (Nat.add_sub_of_le (by omega)).symm⟩
      refine ⟨PowerSeries.X ^ k * u * v, ?_⟩
      rw [hu, hv]
      have : PowerSeries.X ^ a * u * (PowerSeries.X ^ (b - 1) * v) =
          PowerSeries.X ^ (a + (b - 1)) * (u * v) := by ring
      rw [this, hk, pow_add]
      ring
  have hWo : a + b - 1 ≤ W.order.toNat := by
    have := PowerSeries.X_pow_dvd_iff.1 hdvd
    by_contra hlt; push_neg at hlt
    exact PowerSeries.coeff_order hW0 (this _ hlt)
  have ho := congrArg HahnSeries.order h2
  rw [HahnSeries.order_mul (mul_ne_zero (pow_ne_zero 2 hD0) hz') hXP0,
    HahnSeries.order_mul (pow_ne_zero 2 hD0) hz', pow_two, HahnSeries.order_mul hD0 hD0, ord_ofPS hD,
    ord_ofPS hX0, ord_ofPS hW0] at ho
  have hXt : (dS Xs).order.toNat = e - 1 := by rw [hXo]; rfl
  rw [hXt] at ho
  rw [hoz]
  omega

end Eps

end FF

end Risch.GC.C3
