import Risch.P11b.Spec.HOrder
import Risch.Exp.Stages

/-!
# P11b: `ordT` is the `t`-adic valuation

`ordT x = mult₀(num x) − mult₀(den x)` (P11a) is the order at the irreducible `t`:
`valuationAt irreducible_X x = exp(−ordT x)` for `x ≠ 0` (`val_X_eq_ordT`). Hence
`ordT (x + y) ≥ min (ordT x) (ordT y)` and the parametric form `ordT_sum_ge`.
-/

namespace Risch.P11b

open Polynomial WithZero Risch.Exp
open scoped Differential

variable {k : Type*} [Field k]

local notation "φ" => algebraMap k[X] (RatFunc k)
local notation "νt" => valuationAt (irreducible_X : Irreducible (X : k[X]))

theorem val_X_poly {p : k[X]} (hp : p ≠ 0) : νt (φ p) = exp (-(p.rootMultiplicity 0 : ℤ)) := by
  set m := p.rootMultiplicity 0
  have hdecomp := pow_mul_divByMonic_rootMultiplicity_eq p 0
  set w := p /ₘ (X - C 0) ^ m
  have hw : ¬ X ∣ w := by
    rintro ⟨u, hu⟩
    apply eval_divByMonic_pow_rootMultiplicity_ne_zero 0 hp
    show w.eval 0 = 0
    rw [hu]; simp
  rw [← hdecomp, C_0, sub_zero, map_mul, map_mul, map_pow, map_pow, valuation_algebraMap_self,
    (valuation_algebraMap_eq_one_iff _ _).mpr hw, mul_one, ← exp_nsmul]
  congr 1; simp; rfl

/-- **`ordT` is the order at `t`.** -/
theorem val_X_eq_ordT {x : RatFunc k} (hx : x ≠ 0) : νt x = exp (-ordT x) := by
  have hn : x.num ≠ 0 := RatFunc.num_ne_zero hx
  have hd : x.denom ≠ 0 := RatFunc.denom_ne_zero x
  conv_lhs => rw [← RatFunc.num_div_denom x]
  rw [map_div₀, val_X_poly hn, val_X_poly hd, ← exp_sub, ordT]
  congr 1; ring

theorem ordT_add_ge {x y : RatFunc k} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (ordT x) (ordT y) ≤ ordT (x + y) := by
  have := Valuation.map_add νt x y
  rw [val_X_eq_ordT hx, val_X_eq_ordT hy, val_X_eq_ordT hxy] at this
  rcases le_total (ordT x) (ordT y) with h | h
  · rw [max_eq_left (exp_le_exp.mpr (by omega)), exp_le_exp] at this; omega
  · rw [max_eq_right (exp_le_exp.mpr (by omega)), exp_le_exp] at this; omega

/-- **The parametric bound**: `ordT(Σ cᵢ·Gᵢ) ≥ μ` when every nonzero `Gᵢ` has `ordT Gᵢ ≥ μ`. -/
theorem ordT_sum_ge {m : ℕ} (c : Fin m → k) (G : Fin m → RatFunc k) (μ : ℤ)
    (hG : ∀ i, G i ≠ 0 → μ ≤ ordT (G i))
    (hs : ∑ i, algebraMap k (RatFunc k) (c i) * G i ≠ 0) :
    μ ≤ ordT (∑ i, algebraMap k (RatFunc k) (c i) * G i) := by
  have key : ∀ x : RatFunc k, x ≠ 0 → (μ ≤ ordT x ↔ νt x ≤ exp (-μ)) := fun x hx => by
    rw [val_X_eq_ordT hx, exp_le_exp]; omega
  rw [key _ hs]
  refine (Valuation.map_sum_le _ fun i _ => ?_)
  by_cases hci : algebraMap k (RatFunc k) (c i) * G i = 0
  · rw [hci, map_zero]; exact zero_le
  have hGi : G i ≠ 0 := fun h => hci (by rw [h, mul_zero])
  have hc : c i ≠ 0 := fun h => hci (by rw [h, map_zero, zero_mul])
  rw [map_mul, valuation_algebraMap_const _ hc, one_mul, ← key _ hGi]
  exact hG i hGi

end Risch.P11b
