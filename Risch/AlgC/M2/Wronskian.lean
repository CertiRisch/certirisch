import Risch.AlgC.M2.Defs

/-!
# ADR 0058 part A, S3: step a1's Wronskian lemmas (A.3)

* **M2-S5′ `wronskianD_ne_zero`** (the Wronskian criterion): over a differential field whose
  constants are `k`, elements independent over `k` have a nonzero Wronskian. If the Wronskian
  vanished, a nonzero `v` with `Σ vᵢ hᵢ^{(j)} = 0` for `j < g` would exist; `wr_kernel_trivial` shows
  there is none, by induction on `g` (normalize the last entry and differentiate: the entries become
  constants, so a `k`-dependence).
* **M2-S5a `det_taylorPS`** (the Taylor shift): column `k` of the Taylor coefficients is `(k!)⁻¹`
  times the `k`-th derivatives.
-/

namespace Risch.AlgC.M2

section Wronskian

variable {L : Type} [Field L] [CharZero L] [Differential L]

open scoped Differential

/-- Derivative of a sum of products, in the form used below. -/
private theorem wr_deriv_sum {g : ℕ} (w a : Fin g → L) :
    (∑ i, w i * a i)′ = ∑ i, (w i)′ * a i + ∑ i, w i * (a i)′ := by
  rw [map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

/-- The kernel form of the Wronskian criterion. -/
theorem wr_kernel_trivial {k : Type} [Field k] [Algebra k L]
    (hk : ∀ c : L, c′ = 0 → c ∈ Set.range (algebraMap k L)) :
    ∀ {g : ℕ} (h : Fin g → L), LinearIndependent k h →
      ∀ v : Fin g → L, (∀ j : ℕ, j < g → ∑ i, v i * (fun z : L => z′)^[j] (h i) = 0) → v = 0 := by
  intro g
  induction g with
  | zero => intro h _ v _; funext i; exact i.elim0
  | succ g ih =>
    intro h hl v hv
    have hl' : LinearIndependent k (h ∘ Fin.castSucc) :=
      hl.comp _ (Fin.castSucc_injective g)
    by_cases hlast : v (Fin.last g) = 0
    · have h0 : (fun i => v (Fin.castSucc i)) = 0 := by
        refine ih _ hl' _ fun j hj => ?_
        have := hv j (by omega)
        rw [Fin.sum_univ_castSucc, hlast, zero_mul, add_zero] at this
        simpa using this
      funext i
      refine Fin.lastCases hlast (fun i => ?_) i
      exact congrFun h0 i
    · exfalso
      set w : Fin (g + 1) → L := fun i => v i / v (Fin.last g) with hw
      have hwl : w (Fin.last g) = 1 := div_self hlast
      have hwv : ∀ j : ℕ, j < g + 1 → ∑ i, w i * (fun z : L => z′)^[j] (h i) = 0 := by
        intro j hj
        have := hv j hj
        have e : ∑ i, w i * (fun z : L => z′)^[j] (h i)
            = (v (Fin.last g))⁻¹ * ∑ i, v i * (fun z : L => z′)^[j] (h i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [hw, div_eq_mul_inv]; ring
        rw [e, this, mul_zero]
      -- the derivatives of `w` vanish
      have hd : (fun i => (w (Fin.castSucc i))′) = 0 := by
        refine ih _ hl' _ fun j hj => ?_
        have h1 := congrArg (fun z : L => z′) (hwv j (by omega))
        have h2 := hwv (j + 1) (by omega)
        simp only [map_zero] at h1
        rw [wr_deriv_sum] at h1
        have h3 : ∑ i, w i * ((fun z : L => z′)^[j] (h i))′ = 0 := by
          rw [← h2]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Function.iterate_succ_apply']
        rw [h3, add_zero, Fin.sum_univ_castSucc, hwl] at h1
        simpa using h1
      have hconst : ∀ i, (w i)′ = 0 := by
        intro i
        refine Fin.lastCases ?_ (fun i => congrFun hd i) i
        rw [hwl]; exact Derivation.map_one_eq_zero _
      choose c hc using fun i => hk (w i) (hconst i)
      have hsum : ∑ i, c i • h i = 0 := by
        have := hwv 0 (by omega)
        simp only [Function.iterate_zero, id] at this
        rw [← this]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def, hc]
      have := (Fintype.linearIndependent_iff.mp hl) c hsum (Fin.last g)
      have h1 := hc (Fin.last g)
      rw [this, map_zero, hwl] at h1
      exact zero_ne_one h1

/-- **M2-S5′ (the Wronskian criterion).** Elements linearly independent over the constants `k` have a nonzero Wronskian. -/
theorem wronskianD_ne_zero {k : Type} [Field k] [Algebra k L]
    (hk : ∀ c : L, c′ = 0 → c ∈ Set.range (algebraMap k L)) (hkc : ∀ c : k, (algebraMap k L c)′ = 0)
    {g : ℕ} (h : Fin g → L) (hl : LinearIndependent k h) : wronskianD h ≠ 0 := by
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  refine hv0 (wr_kernel_trivial hk h hl v fun j hj => ?_)
  have := congrFun hv ⟨j, hj⟩
  simpa [Matrix.vecMul, dotProduct] using this

/-- **M2-S5a (the Taylor shift).** -/
theorem det_taylorPS {g : ℕ} (h : Fin g → L) :
    (Matrix.of fun i k : Fin g => PowerSeries.coeff (k : ℕ) (taylorPS (h i))).det =
      (∏ k : Fin g, (((k : ℕ).factorial : L))⁻¹) * wronskianD h := by
  rw [wronskianD, ← Matrix.det_mul_row]
  congr 1
  ext i k
  simp [taylorPS, PowerSeries.coeff_mk]

end Wronskian
end Risch.AlgC.M2
