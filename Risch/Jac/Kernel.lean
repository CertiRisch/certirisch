import Risch.Jac.Disc.Branch

/-!
# The kernel theorem in Mathlib terms (ADR 0023 V7, V21; stage J4)

ADR 0023 (signed off as v3 final, 2026-11-12), Appendix A: **V7** `kernel_padic`, the p-adic kernel
theorem stated with Mathlib's own objects only (no `branch`, no `Ip`, no `D0`), and **V21**
`kernel_padic_nonvacuous`, its non-vacuity witness. The statements are the signed-off text verbatim
(machine-checked by `Test/Adr23Statements.lean`); the proofs reduce V7 to
`Risch.Jac.Padic.kernel_multi'` (`Risch/Jac/Disc/`, ported from the spike `spike/jacobian`
`1791087`, `lean/TinyAbel/`):
* `y₀ᵢ := Yᵢ(0)`, and `branch_unique` identifies `Yᵢ` with `branch (f(xᵢ + t)) y₀ᵢ`;
* `toZMod τ = 0 ↔ τ ∈ (p)` (`toZMod_eq_zero_iff`);
* `IsUnit uᵢ` gives the inverse `vᵢ`; `D0 M = (X − 0)^M = X^M`.
-/

open Polynomial

namespace Risch.Jac

/-- **V7 (the kernel theorem, p-adic; J1–J4; proved in scratch as `TinyAbel.kernel_multi'`).**
Odd `p`, `y² = f` over `ℤ_p` with `f̄` of odd degree `2g + 1`, `d ≤ g` centres with distinct `x̄ᵢ`,
branches `Yᵢ` (`Yᵢ² = f(xᵢ + t)`, `Ȳᵢ(0) ≠ 0`), `τᵢ ∈ pℤ_p` not all `0`: no `A`, `B` over `ℤ_p` with
the divisor facts of `M(E − B)`. -/
theorem kernel_padic {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {g d M : ℕ} (hdg : d ≤ g) (hM : 1 ≤ M)
    {f A B : Polynomial ℤ_[p]} (hf : f.natDegree = 2 * g + 1)
    (hfo : Odd (f.map (PadicInt.toZMod (p := p))).natDegree)
    (x : Fin d → ℤ_[p]) (hx : Function.Injective fun i => PadicInt.toZMod (x i))
    (Y : Fin d → PowerSeries ℤ_[p])
    (hY : ∀ i, Y i ^ 2 = ((f.comp (Polynomial.X + Polynomial.C (x i)) : Polynomial ℤ_[p]) :
      PowerSeries ℤ_[p]))
    (hYu : ∀ i, PadicInt.toZMod (PowerSeries.constantCoeff (Y i)) ≠ 0)
    (τ : Fin d → ℤ_[p]) (hτ : ∀ i, PadicInt.toZMod (τ i) = 0) (hτ0 : τ ≠ 0)
    (u u' : Fin d → PowerSeries ℤ_[p]) (hu : ∀ i, IsUnit (u i))
    (hU : ∀ i, ((A.comp (Polynomial.X + Polynomial.C (x i)) : Polynomial ℤ_[p]) : PowerSeries ℤ_[p]) +
      ((B.comp (Polynomial.X + Polynomial.C (x i)) : Polynomial ℤ_[p]) : PowerSeries ℤ_[p]) * Y i =
        (((Polynomial.X - Polynomial.C (τ i)) ^ M : Polynomial ℤ_[p]) : PowerSeries ℤ_[p]) * u i)
    (hι : ∀ i, ((A.comp (Polynomial.X + Polynomial.C (x i)) : Polynomial ℤ_[p]) : PowerSeries ℤ_[p]) -
      ((B.comp (Polynomial.X + Polynomial.C (x i)) : Polynomial ℤ_[p]) : PowerSeries ℤ_[p]) * Y i =
        ((Polynomial.X ^ M : Polynomial ℤ_[p]) : PowerSeries ℤ_[p]) * u' i)
    (hinf : (A ^ 2 - B ^ 2 * f).natDegree ≤ 2 * (d * M)) : False := by
  set y₀ : Fin d → ℤ_[p] := fun i => PowerSeries.constantCoeff (Y i)
  have hyu : ∀ i, IsUnit (y₀ i) := fun i => Padic.isUnit_of_red_ne_zero (hYu i)
  have hF0 : ∀ i, PowerSeries.constantCoeff
      ((f.comp (Polynomial.X + Polynomial.C (x i)) : Polynomial ℤ_[p]) : PowerSeries ℤ_[p]) =
        y₀ i ^ 2 := fun i => by rw [← hY i, map_pow]
  have hbr : ∀ i, Padic.branch
      ((f.comp (Polynomial.X + Polynomial.C (x i)) : Polynomial ℤ_[p]) : PowerSeries ℤ_[p])
      (y₀ i) = Y i := fun i =>
    Padic.branch_unique hp2 (hyu i) (Padic.branch_spec hp2 _ (hyu i) (hF0 i)).1 (hY i)
      (Padic.branch_spec hp2 _ (hyu i) (hF0 i)).2 rfl
  have hy₀ : ∀ i, y₀ i ^ 2 = f.eval (x i) := fun i => by
    rw [← hF0 i, Padic.constantCoeff_coe_comp]
  exact Padic.kernel_multi' hp2 hdg hM hf hfo x hx y₀ hy₀ hYu τ
    (fun i => (Padic.toZMod_eq_zero_iff _).1 (hτ i)) hτ0 u (fun i => ((hu i).unit⁻¹ : _)) u'
    (fun i => by rw [hbr i]; exact hU i) (fun i => (hu i).mul_val_inv)
    (fun i => by rw [hbr i, Padic.D0]; simpa using hι i) hinf

/-- **V21 (V7's hypotheses are satisfiable, `τ = 0`; J4; v2, L-3).** The `E = B` instance on
`y² = x⁵ − x + 1` at `p = 3`, one centre `x₀ = 1`, `M = 1`: `A = x − 1`, `B = 0`, `τ = 0`,
`u = u′ = 1`. Every hypothesis of `kernel_padic` holds except `τ ≠ 0`, so V7's hypothesis set is not
vacuous. -/
theorem kernel_padic_nonvacuous [Fact (Nat.Prime 3)] :
    ∃ (x : Fin 1 → ℤ_[3]) (Y : Fin 1 → PowerSeries ℤ_[3]) (τ : Fin 1 → ℤ_[3])
      (u u' : Fin 1 → PowerSeries ℤ_[3]) (A B : Polynomial ℤ_[3]),
      let f : Polynomial ℤ_[3] := Polynomial.X ^ 5 - Polynomial.X + 1
      f.natDegree = 2 * 2 + 1 ∧ Odd (f.map (PadicInt.toZMod (p := 3))).natDegree ∧
      (Function.Injective fun i => PadicInt.toZMod (x i)) ∧
      (∀ i, Y i ^ 2 = ((f.comp (Polynomial.X + Polynomial.C (x i)) : Polynomial ℤ_[3]) :
        PowerSeries ℤ_[3])) ∧
      (∀ i, PadicInt.toZMod (PowerSeries.constantCoeff (Y i)) ≠ 0) ∧
      (∀ i, PadicInt.toZMod (τ i) = 0) ∧ τ = 0 ∧ (∀ i, IsUnit (u i)) ∧
      (∀ i, ((A.comp (Polynomial.X + Polynomial.C (x i)) : Polynomial ℤ_[3]) : PowerSeries ℤ_[3]) +
        ((B.comp (Polynomial.X + Polynomial.C (x i)) : Polynomial ℤ_[3]) : PowerSeries ℤ_[3]) * Y i =
          (((Polynomial.X - Polynomial.C (τ i)) ^ 1 : Polynomial ℤ_[3]) : PowerSeries ℤ_[3]) * u i) ∧
      (∀ i, ((A.comp (Polynomial.X + Polynomial.C (x i)) : Polynomial ℤ_[3]) : PowerSeries ℤ_[3]) -
        ((B.comp (Polynomial.X + Polynomial.C (x i)) : Polynomial ℤ_[3]) : PowerSeries ℤ_[3]) * Y i =
          ((Polynomial.X ^ 1 : Polynomial ℤ_[3]) : PowerSeries ℤ_[3]) * u' i) ∧
      (A ^ 2 - B ^ 2 * f).natDegree ≤ 2 * (1 * 1) := by
  set f : Polynomial ℤ_[3] := Polynomial.X ^ 5 - Polynomial.X + 1 with hfdef
  have hF0 : PowerSeries.constantCoeff
      ((f.comp (Polynomial.X + Polynomial.C 1) : Polynomial ℤ_[3]) : PowerSeries ℤ_[3]) =
        (1 : ℤ_[3]) ^ 2 := by
    rw [Padic.constantCoeff_coe_comp]; simp [hfdef]
  have hsp := Padic.branch_spec (p := 3) (by norm_num) _ isUnit_one hF0
  refine ⟨fun _ => 1, fun _ => Padic.branch
      ((f.comp (Polynomial.X + Polynomial.C 1) : Polynomial ℤ_[3]) : PowerSeries ℤ_[3]) 1,
    0, fun _ => 1, fun _ => 1, Polynomial.X - Polynomial.C 1, 0, ?_⟩
  have hdeg : f.natDegree = 5 := by rw [hfdef]; compute_degree!
  refine ⟨hdeg, ?_, fun i j _ => Subsingleton.elim i j, fun _ => hsp.1, fun _ => ?_,
    fun _ => by simp, rfl, fun _ => isUnit_one, fun _ => ?_, fun _ => ?_, ?_⟩
  · have : (f.map (PadicInt.toZMod (p := 3))).natDegree = 5 := by
      rw [hfdef]; simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_one]; compute_degree!
    rw [this]; decide
  · rw [hsp.2, map_one]; exact one_ne_zero
  · simp
  · simp
  · rw [show ((0 : Polynomial ℤ_[3]) ^ 2 * f) = 0 by simp, sub_zero,
      (Polynomial.monic_X_sub_C (1 : ℤ_[3])).natDegree_pow, Polynomial.natDegree_X_sub_C]

end Risch.Jac
