import Risch.P11b.Spec.ExpFront
import Risch.Run.PipeTotal
import Risch.Run.RemPolySpec
import Risch.Exp.PolyStages

/-!
# P11b: executable-to-model facts for the front ends

* `linCons_lcm`: LinearConstraints with the lcm of the denominators always passes (as P10's
  `pipeData_linCons`), for any family.
* `pm_divR`, `pm_derivative`, `pm_gcdU'`, `val_pm_monicP`: `pm` and the executable operations.
* `pm_split_X`: `p = t^{ordX p}·(p div t^{ordX p})`, the quotient prime to `t`.
* `val_hNDn`: the π-order of the normalized bound `h`, as `val_hND`.
-/

namespace Risch.P11b

open Polynomial WithZero Risch.Rde Risch.Run Risch.Exp
open CompPoly (CPolynomial)
open scoped Differential

set_option linter.unusedSectionVars false

section Exec

variable {K : Type} [Field K] [DecidableEq K]

/-- **LinearConstraints with the lcm passes, for any family** (`pipeData_linCons`). -/
theorem linCons_lcm {m : ℕ} (G : Fin m → RatFn K) :
    linConsCheckX (lcmL fun i => (G i).den) G
      (fun i => CPolynomial.divR (lcmL fun i => (G i).den) (G i).den)
      (fun i => CPolynomial.divR ((G i).num * CPolynomial.divR (lcmL fun i => (G i).den)
        (G i).den) (lcmL fun i => (G i).den))
      (fun i => (G i).num * CPolynomial.divR (lcmL fun i => (G i).den) (G i).den -
        (lcmL fun i => (G i).den) * CPolynomial.divR ((G i).num *
          CPolynomial.divR (lcmL fun i => (G i).den) (G i).den) (lcmL fun i => (G i).den)) =
      true := by
  obtain ⟨hd, hdvd⟩ := foldr_lcmX_spec G (List.finRange m)
  simp only [linConsCheckX, Bool.and_eq_true, bne_iff_ne, List.all_eq_true, List.mem_finRange,
    beq_iff_eq, Bool.or_eq_true, true_implies]
  refine ⟨hd, fun i => ⟨⟨eq_mul_divR_of_dvd (hdvd i (List.mem_finRange i)), ?_⟩, ?_⟩⟩
  · exact (add_sub_cancel _ _).symm
  · exact (sub_mul_divR_natDegree _ _ hd).imp id decide_eq_true

theorem lcmL_ne_zero {m : ℕ} (G : Fin m → RatFn K) : lcmL (fun i => (G i).den) ≠ 0 :=
  (foldr_lcmX_spec G (List.finRange m)).1

theorem den_dvd_lcmL {m : ℕ} (G : Fin m → RatFn K) (i : Fin m) :
    (G i).den.toPoly ∣ (lcmL fun i => (G i).den).toPoly :=
  (foldr_lcmX_spec G (List.finRange m)).2 i (List.mem_finRange i)

variable {k : Type*} [Field k] [DecidableEq k] (φ : K →+* k)

theorem pm_divR (p q : Poly K) : pm φ (CPolynomial.divR p q) = pm φ p / pm φ q := by
  rw [pm, toPoly_divR, Polynomial.map_div]; rfl

theorem pm_derivative (p : Poly K) : pm φ (CPolynomial.derivative p) = derivative (pm φ p) := by
  rw [pm, CPolynomial.derivative_toPoly, ← Polynomial.derivative_map]; rfl

theorem pm_monicP (p : Poly K) (hp : p ≠ 0) :
    pm φ (monicP p) = pm φ p * C (φ p.leadingCoeff)⁻¹ := by
  rw [monicP]; simp only [hp, ↓reduceIte, pm_mul, pm_C, map_inv₀]

/-- **The split at `t`**: `p = t^{ordX p}·p₁` with `t ∤ p₁`. -/
theorem pm_split_X [Differential K] (p : Poly K) (hp : p ≠ 0) :
    pm φ p = X ^ ordX p * pm φ (CPolynomial.divR p (CPolynomial.X ^ ordX p)) ∧
      ¬ X ∣ pm φ (CPolynomial.divR p (CPolynomial.X ^ ordX p)) := by
  have hP : CPolynomial.toPoly p ≠ 0 := (CPolynomial.toPoly_eq_zero_iff p).not.mpr hp
  set P := CPolynomial.toPoly p
  set n := P.natTrailingDegree
  have hn : ordX p = n := ordX_eq p
  have hdvd : (X : K[X]) ^ n ∣ P := by
    rw [X_pow_dvd_iff]; intro d hd; exact coeff_eq_zero_of_lt_natTrailingDegree hd
  have hX0 : ((X : K[X]) ^ n) ≠ 0 := pow_ne_zero _ X_ne_zero
  have hq : CPolynomial.toPoly (CPolynomial.divR p (CPolynomial.X ^ ordX p)) = P / X ^ n := by
    rw [toPoly_divR, CPolynomial.toPoly_pow, CPolynomial.X_toPoly, hn]
  have hPe : P = X ^ n * (P / X ^ n) := (EuclideanDomain.mul_div_cancel' hX0 hdvd).symm
  refine ⟨?_, ?_⟩
  · rw [pm, pm, hq, hn]
    change Polynomial.map φ P = _
    conv_lhs => rw [hPe]
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  · rw [pm, hq]
    intro ⟨u, hu⟩
    have hcoef : (P / X ^ n).coeff 0 = 0 := by
      have := congrArg (fun r => r.coeff 0) hu
      simp only [coeff_map, coeff_X_mul_zero] at this
      exact φ.injective (by rw [this, map_zero])
    have hlead : P.coeff n = (P / X ^ n).coeff 0 := by
      conv_lhs => rw [hPe]
      rw [coeff_X_pow_mul']; simp
    have : P.coeff n ≠ 0 := by
      rw [← trailingCoeff]; exact trailingCoeff_nonzero_iff_nonzero.mpr hP
    exact this (hlead.trans hcoef)

end Exec

section HNDn

variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]

local notation "φF" => algebraMap F[X] (RatFunc F)

/-- The bound `h` with normalized gcds (what the executable `gcdU` computes). -/
noncomputable def hNDn (D E : F[X]) : F[X] :=
  normalize (EuclideanDomain.gcd E (derivative E)) /
    normalize (EuclideanDomain.gcd (normalize (EuclideanDomain.gcd D E))
      (derivative (normalize (EuclideanDomain.gcd D E))))

theorem val_gcd_norm {D E : F[X]} {π : F[X]} (hπ : Irreducible π) {d e : ℤ}
    (hd : valuationAt hπ (φF D) = exp (-d)) (he : valuationAt hπ (φF E) = exp (-e)) :
    valuationAt hπ (φF (normalize (EuclideanDomain.gcd D E))) = exp (-(min d e)) := by
  rw [val_normalize hπ, val_gcd hπ, hd, he]
  rcases le_total d e with h | h
  · rw [min_eq_left h]; exact max_eq_left (exp_le_exp.mpr (by omega))
  · rw [min_eq_right h]; exact max_eq_right (exp_le_exp.mpr (by omega))

theorem normalize_gcd_ne_zero {D E : F[X]} (hD : D ≠ 0) : normalize (EuclideanDomain.gcd D E) ≠ 0 :=
  (normalize_eq_zero).not.mpr (gcd_ne_zero_left hD)

/-- **`ord_π h = (ε − 1)⁺ − (min(δ, ε) − 1)⁺`**, normalized version. -/
theorem val_hNDn {D E : F[X]} (hD : D ≠ 0) (hE : E ≠ 0) {π : F[X]} (hπ : Irreducible π) {d e : ℤ}
    (hd : valuationAt hπ (φF D) = exp (-d)) (he : valuationAt hπ (φF E) = exp (-e)) :
    valuationAt hπ (φF (hNDn D E)) = exp (-(max (e - 1) 0 - max (min d e - 1) 0)) ∧
      normalize (EuclideanDomain.gcd (normalize (EuclideanDomain.gcd D E))
        (derivative (normalize (EuclideanDomain.gcd D E)))) ∣
        normalize (EuclideanDomain.gcd E (derivative E)) := by
  set P := normalize (EuclideanDomain.gcd D E)
  have hP : P ≠ 0 := normalize_gcd_ne_zero hD
  have hG1 : ∀ (ρ : F[X]) (hρ : Irreducible ρ) (e' : ℤ), valuationAt hρ (φF E) = exp (-e') →
      valuationAt hρ (φF (normalize (EuclideanDomain.gcd E (derivative E)))) =
        exp (-(max (e' - 1) 0)) := fun ρ hρ e' he' => by
    rw [val_normalize hρ, val_gcd_derivative hρ hE he']
  have hG2 : ∀ (ρ : F[X]) (hρ : Irreducible ρ) (d' e' : ℤ), valuationAt hρ (φF D) = exp (-d') →
      valuationAt hρ (φF E) = exp (-e') →
      valuationAt hρ (φF (normalize (EuclideanDomain.gcd P (derivative P)))) =
        exp (-(max (min d' e' - 1) 0)) := fun ρ hρ d' e' hd' he' => by
    rw [val_normalize hρ, val_gcd_derivative hρ hP (val_gcd_norm hρ hd' he')]
  have hdvd : normalize (EuclideanDomain.gcd P (derivative P)) ∣
      normalize (EuclideanDomain.gcd E (derivative E)) := by
    refine dvd_of_val (normalize_gcd_ne_zero hP) fun ρ hρ => ?_
    obtain ⟨d', -, hd'⟩ := val_eq_exp_of_ne_zero hρ hD
    obtain ⟨e', -, he'⟩ := val_eq_exp_of_ne_zero hρ hE
    rw [hG1 ρ hρ e' he', hG2 ρ hρ d' e' hd' he', exp_le_exp]
    omega
  refine ⟨?_, hdvd⟩
  unfold hNDn
  rw [val_div_exact hπ (normalize_gcd_ne_zero hP) hdvd, hG1 π hπ e he, hG2 π hπ d e hd he,
    ← exp_sub]
  congr 1; ring

theorem hNDn_ne_zero {D E : F[X]} (hD : D ≠ 0) (hE : E ≠ 0) : hNDn D E ≠ 0 := by
  have hP : normalize (EuclideanDomain.gcd D E) ≠ 0 := normalize_gcd_ne_zero hD
  obtain ⟨π, hπ⟩ : ∃ π : F[X], Irreducible π := ⟨X, irreducible_X⟩
  obtain ⟨d, -, hd⟩ := val_eq_exp_of_ne_zero hπ hD
  obtain ⟨e, -, he⟩ := val_eq_exp_of_ne_zero hπ hE
  intro h0
  have h1 := EuclideanDomain.mul_div_cancel' (normalize_gcd_ne_zero hP) (val_hNDn hD hE hπ hd he).2
  unfold hNDn at h0
  rw [h0, mul_zero] at h1
  exact normalize_gcd_ne_zero hE h1.symm

end HNDn

end Risch.P11b
