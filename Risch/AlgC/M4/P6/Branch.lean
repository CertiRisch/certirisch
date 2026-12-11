import Risch.AlgC.M4.TopDefs
import Risch.GC.Places.Hensel

/-!
# ADR 0062 P6 (§2.27, signed off 2026-12-10): branches at smooth points of a plane curve, over any field

D-S1 on P. At a point `(ξ, η)` of `F = 0` (`F ∈ E[x][y]`, any field `E`, any characteristic):
- if `F_y(ξ, η) ≠ 0`, the **y-branch** `Y(s) ∈ E⟦s⟧` with `F(ξ + s, Y(s)) = 0`, `Y(0) = η`;
- if `F_x(ξ, η) ≠ 0`, the **x-branch** `X(s)` with `F(X(s), η + s) = 0`, `X(0) = ξ`.

Both by Hensel (`PowerSeries.exists_root_hensel`), and **unique** (`root_unique`, by `binomExpansion`), so a branch
over a subfield maps to the branch over a larger field (`brY_map`, `brX_map`).
-/

namespace Risch.AlgC.M4.P6

open Polynomial Risch.GC

section Unique

variable {E : Type*} [Field E]

local notation "cc" => (PowerSeries.constantCoeff (R := E))

lemma cc_eval (G : (PowerSeries E)[X]) (Z : PowerSeries E) :
    cc (G.eval Z) = (G.map cc).eval (cc Z) := by
  rw [Polynomial.eval_map, Polynomial.eval, Polynomial.hom_eval₂]
  rfl

/-- **Hensel roots are unique**: two roots in `E⟦s⟧` with the same constant term, where the derivative is nonzero
mod `s`, are equal. -/
theorem root_unique (G : (PowerSeries E)[X]) (z₀ : E) (h₂ : (G.map cc).derivative.eval z₀ ≠ 0)
    (Z Z' : PowerSeries E) (hZ : G.IsRoot Z) (hZ' : G.IsRoot Z') (h0 : cc Z = z₀) (h0' : cc Z' = z₀) :
    Z = Z' := by
  obtain ⟨k, hk⟩ := G.binomExpansion Z' (Z - Z')
  rw [add_sub_cancel, hZ.eq_zero, hZ'.eq_zero, zero_add] at hk
  by_contra hne
  have hd : Z - Z' ≠ 0 := sub_ne_zero.2 hne
  have h1 : G.derivative.eval Z' + k * (Z - Z') = 0 := by
    have : (Z - Z') * (G.derivative.eval Z' + k * (Z - Z')) = 0 := by linear_combination -hk
    exact (mul_eq_zero.1 this).resolve_left hd
  have h2 := congrArg cc h1
  rw [map_add, map_mul, map_sub, h0, h0', sub_self, mul_zero, add_zero, map_zero, cc_eval,
    ← Polynomial.derivative_map, h0'] at h2
  exact h₂ h2

end Unique

section Branch

variable {E : Type*} [Field E]

local notation "cc" => (PowerSeries.constantCoeff (R := E))

/-- `F(ξ + s, Z)` as a polynomial in `Z` over `E⟦s⟧`. -/
noncomputable def shiftX (F : E[X][X]) (ξ : E) : (PowerSeries E)[X] :=
  F.map (eval₂RingHom PowerSeries.C (PowerSeries.C ξ + PowerSeries.X))

/-- `F(Z, η + s)` as a polynomial in `Z` over `E⟦s⟧`. -/
noncomputable def shiftY (F : E[X][X]) (η : E) : (PowerSeries E)[X] :=
  (F.map (mapRingHom PowerSeries.C)).eval (Polynomial.C (PowerSeries.C η + PowerSeries.X))

lemma shiftX_cc (F : E[X][X]) (ξ : E) : (shiftX F ξ).map cc = F.map (evalRingHom ξ) := by
  rw [shiftX, Polynomial.map_map]
  congr 1
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp
  · simp

/-- **The y-branch** at `(ξ, η)`: the root of `F(ξ + s, ·)` with constant term `η` (if there is one; `η` otherwise). -/
noncomputable def brY (F : E[X][X]) (ξ η : E) : PowerSeries E :=
  open Classical in
  if h : ∃ Z, (shiftX F ξ).IsRoot Z ∧ cc Z = η then h.choose else PowerSeries.C η

theorem exists_brY (F : E[X][X]) (ξ η : E) (h0 : evalAt F ξ η = 0) (hy : evalAt (derivative F) ξ η ≠ 0) :
    ∃ Z, (shiftX F ξ).IsRoot Z ∧ cc Z = η :=
  PowerSeries.exists_root_hensel _ η (by rw [shiftX_cc]; exact h0)
    (by rw [shiftX_cc, Polynomial.derivative_map]; exact hy)

theorem brY_spec (F : E[X][X]) (ξ η : E) (h0 : evalAt F ξ η = 0) (hy : evalAt (derivative F) ξ η ≠ 0) :
    (shiftX F ξ).IsRoot (brY F ξ η) ∧ cc (brY F ξ η) = η := by
  have h := exists_brY F ξ η h0 hy
  rw [brY, dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

theorem brY_unique (F : E[X][X]) (ξ η : E) (hy : evalAt (derivative F) ξ η ≠ 0) (Z : PowerSeries E)
    (hZ : (shiftX F ξ).IsRoot Z) (hZ0 : cc Z = η) : brY F ξ η = Z := by
  have h : ∃ Z, (shiftX F ξ).IsRoot Z ∧ cc Z = η := ⟨Z, hZ, hZ0⟩
  have hs := h.choose_spec
  rw [brY, dite_eq_left_of_eq_true (eq_true h)]
  exact root_unique _ η (by rw [shiftX_cc, Polynomial.derivative_map]; exact hy) _ _ hs.1 hZ hs.2 hZ0

lemma shiftY_cc (F : E[X][X]) (η : E) : (shiftY F η).map cc = F.eval (Polynomial.C η) := by
  rw [shiftY, Polynomial.eval_map, ← Polynomial.coe_mapRingHom (f := cc), Polynomial.hom_eval₂]
  have h1 : (mapRingHom cc).comp (mapRingHom (PowerSeries.C (R := E))) = RingHom.id _ := by
    ext a i
    · simp
    · simp
  rw [h1, Polynomial.coe_mapRingHom, Polynomial.map_C, map_add, PowerSeries.constantCoeff_C,
    PowerSeries.constantCoeff_X, add_zero]
  rfl

/-- `F(ξ, η)` read as `F(x, η)` at `x = ξ`. -/
lemma eval_eval_C (F : E[X][X]) (ξ η : E) : (F.eval (Polynomial.C η)).eval ξ = evalAt F ξ η := by
  rw [evalAt, Polynomial.eval_map, ← Polynomial.coe_evalRingHom, Polynomial.eval, Polynomial.hom_eval₂]
  simp

/-- `∂F/∂x` at `y = η` is the derivative of `F(x, η)`. -/
lemma derivative_eval_C (F : E[X][X]) (η : E) :
    derivative (F.eval (Polynomial.C η)) = (dXL F).eval (Polynomial.C η) := by
  conv_lhs => rw [F.as_sum_support_C_mul_X_pow]
  rw [dXL, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum, derivative_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : derivative ((Polynomial.C η : E[X]) ^ i) = 0 := by
    rw [← Polynomial.C_pow, Polynomial.derivative_C]
  simp [Polynomial.eval_monomial, Polynomial.derivative_mul, hc]

/-- **The x-branch** at `(ξ, η)`: the root of `F(·, η + s)` with constant term `ξ` (if there is one). -/
noncomputable def brX (F : E[X][X]) (ξ η : E) : PowerSeries E :=
  open Classical in
  if h : ∃ Z, (shiftY F η).IsRoot Z ∧ cc Z = ξ then h.choose else PowerSeries.C ξ

theorem exists_brX (F : E[X][X]) (ξ η : E) (h0 : evalAt F ξ η = 0) (hx : evalAt (dXL F) ξ η ≠ 0) :
    ∃ Z, (shiftY F η).IsRoot Z ∧ cc Z = ξ :=
  PowerSeries.exists_root_hensel _ ξ (by rw [shiftY_cc, eval_eval_C]; exact h0)
    (by rw [shiftY_cc, derivative_eval_C, eval_eval_C]; exact hx)

theorem brX_spec (F : E[X][X]) (ξ η : E) (h0 : evalAt F ξ η = 0) (hx : evalAt (dXL F) ξ η ≠ 0) :
    (shiftY F η).IsRoot (brX F ξ η) ∧ cc (brX F ξ η) = ξ := by
  have h := exists_brX F ξ η h0 hx
  rw [brX, dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

theorem brX_unique (F : E[X][X]) (ξ η : E) (hx : evalAt (dXL F) ξ η ≠ 0) (Z : PowerSeries E)
    (hZ : (shiftY F η).IsRoot Z) (hZ0 : cc Z = ξ) : brX F ξ η = Z := by
  have h : ∃ Z, (shiftY F η).IsRoot Z ∧ cc Z = ξ := ⟨Z, hZ, hZ0⟩
  have hs := h.choose_spec
  rw [brX, dite_eq_left_of_eq_true (eq_true h)]
  exact root_unique _ ξ (by rw [shiftY_cc, derivative_eval_C, eval_eval_C]; exact hx) _ _ hs.1 hZ hs.2 hZ0

end Branch

end Risch.AlgC.M4.P6
