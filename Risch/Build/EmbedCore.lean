import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Derivation.DifferentialRing
import Mathlib.FieldTheory.Differential.Basic
import Risch.Lint.DroppedHyp

/-!
# ADR 0008, S3: the minimal-polynomial core of the embedding lemma

If `y` is algebraic over a differential field `K` (inside a differential `K`-algebra `L`):
* `s3_log_core`: `y′ = η ∈ K` gives `η = v′` for some `v ∈ K` (characteristic 0);
* `s3_exp_core`: `y ≠ 0`, `y′ = β·y` gives `d ≥ 1` and `a ≠ 0` in `K` with `a′ = d·β·a`.

Both read the derivative of `y`'s minimal polynomial (`Differential.deriv_aeval_eq_implicitDeriv`):
a polynomial of smaller degree vanishing at `y` is `0`. **Author: the independent ADR 0008 review
session** (`notes/reviews/2026-11-08-adr8.md`, finding L-2; `~/scratch/review-adr8/d/S3Log.lean`,
`S3Exp.lean`), adopted in ADR 0008 (Appendix E) and moved here unchanged apart from this header,
the namespace and the shared `variable` line.
-/

namespace Risch.Build

open Polynomial Differential

variable {K L : Type*} [Field K] [Differential K] [Field L] [Differential L] [Algebra K L]
  [DifferentialAlgebra K L]



omit [Differential L] [DifferentialAlgebra K L] in
theorem coeff_implicitDeriv_C (η : K) (p : K[X]) (n : ℕ) :
    (implicitDeriv (C η) p).coeff n = (p.coeff n)′ + η * (p.coeff (n + 1) * (n + 1)) := by
  simp [implicitDeriv, Derivation.mapCoeffs_apply, coeff_derivative, coeff_C_mul]

theorem s3_log_core [CharZero K] (y : L) (hy : IsIntegral K y) (η : K) (h : y′ = algebraMap K L η) :
    ∃ v : K, v′ = η := by
  set p := minpoly K y with hp
  have hmon : p.Monic := minpoly.monic hy
  have hd : 0 < p.natDegree := minpoly.natDegree_pos hy
  have h1 : y′ = aeval y (C η) := by simp [h]
  have h0 := Differential.deriv_aeval_eq_implicitDeriv y (C η) h1 p
  rw [minpoly.aeval, Derivation.map_zero] at h0
  set q := implicitDeriv (C η) p
  have hq : q = 0 := by
    by_contra hne
    have hle := minpoly.degree_le_of_ne_zero K y hne h0.symm
    have hlt : q.degree < p.degree := by
      rw [degree_eq_natDegree hmon.ne_zero]
      rw [degree_lt_iff_coeff_zero]
      intro m hm
      rw [coeff_implicitDeriv_C]
      have hm' : p.natDegree ≤ m := by exact_mod_cast hm
      rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < m + 1)]
      rcases hm'.lt_or_eq with hlt | heq
      · rw [coeff_eq_zero_of_natDegree_lt hlt]; simp
      · rw [← heq, hmon.coeff_natDegree]; simp
    exact absurd hle (not_le.mpr hlt)
  have hc := congrArg (fun r => r.coeff (p.natDegree - 1)) hq
  simp only [q, coeff_implicitDeriv_C, coeff_zero] at hc
  rw [Nat.sub_add_cancel hd, hmon.coeff_natDegree, one_mul] at hc
  set c := p.coeff (p.natDegree - 1)
  have hdK : (p.natDegree : K) ≠ 0 := by exact_mod_cast hd.ne'
  have hcast : ((p.natDegree - 1 : ℕ) : K) + 1 = (p.natDegree : K) := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hcast] at hc
  refine ⟨-c / (p.natDegree : K), ?_⟩
  have hv : (p.natDegree : K) * (-c / (p.natDegree : K)) = -c := by field_simp
  have h2 := congrArg (fun z : K => z′) hv
  simp only [Derivation.leibniz, Derivation.map_natCast, smul_zero, add_zero, smul_eq_mul,
    Derivation.map_neg] at h2
  -- h2 : d * v′ = -c′ ; hc : c′ + η * d = 0
  have : (p.natDegree : K) * (-c / (p.natDegree : K))′ = (p.natDegree : K) * η := by
    have h3 : (p.natDegree : K) * (-c / (p.natDegree : K))′ = -c′ := by simpa using h2
    rw [h3]; linear_combination -hc
  exact mul_left_cancel₀ hdK this



omit [Differential L] [DifferentialAlgebra K L] in
theorem coeff_implicitDeriv_CX (β : K) (p : K[X]) (n : ℕ) :
    (implicitDeriv (C β * X) p).coeff n = (p.coeff n)′ + β * (p.coeff n * n) := by
  simp only [implicitDeriv, Derivation.add_apply, Derivation.coe_smul, Pi.smul_apply,
    smul_eq_mul, Derivation.mapCoeffs_apply, coeff_add]
  congr 1
  rw [mul_assoc, coeff_C_mul]
  rcases n with _ | n
  · simp
  · rw [coeff_X_mul]; simp only [Derivation.coe_restrictScalars, derivative'_apply, coeff_derivative]; push_cast; ring

theorem s3_exp_core (y : L) (hy : IsIntegral K y) (hy0 : y ≠ 0) (β : K)
    (h : y′ = algebraMap K L β * y) :
    ∃ (d : ℕ) (a : K), 0 < d ∧ a ≠ 0 ∧ a′ = (d : K) * β * a := by
  set p := minpoly K y with hp
  have hmon : p.Monic := minpoly.monic hy
  have hd : 0 < p.natDegree := minpoly.natDegree_pos hy
  have h1 : y′ = aeval y (C β * X) := by simp [h]
  have h0 := Differential.deriv_aeval_eq_implicitDeriv y (C β * X) h1 p
  rw [minpoly.aeval, Derivation.map_zero] at h0
  set q := implicitDeriv (C β * X) p - C ((p.natDegree : K) * β) * p
  have hq0 : aeval y q = 0 := by
    rw [show aeval y q = aeval y (implicitDeriv (C β * X) p) - aeval y (C ((p.natDegree : K) * β)) * aeval y p by simp [q]]
    rw [minpoly.aeval, mul_zero, sub_zero]; exact h0.symm
  have hq : q = 0 := by
    by_contra hne
    have hle := minpoly.degree_le_of_ne_zero K y hne hq0
    have hlt : q.degree < p.degree := by
      rw [degree_eq_natDegree hmon.ne_zero, degree_lt_iff_coeff_zero]
      intro m hm
      have hm' : p.natDegree ≤ m := by exact_mod_cast hm
      simp only [q, coeff_sub, coeff_C_mul, coeff_implicitDeriv_CX]
      rcases hm'.lt_or_eq with hlt | heq
      · rw [coeff_eq_zero_of_natDegree_lt hlt]; simp
      · rw [← heq, hmon.coeff_natDegree]; simp [Derivation.map_one_eq_zero]; ring
    exact absurd hle (not_le.mpr hlt)
  have hc := congrArg (fun r => r.coeff 0) hq
  simp only [q, coeff_sub, coeff_C_mul, coeff_implicitDeriv_CX, coeff_zero] at hc
  refine ⟨p.natDegree, p.coeff 0, hd, minpoly.coeff_zero_ne_zero hy hy0, ?_⟩
  simp only [Nat.cast_zero, mul_zero, add_zero] at hc
  linear_combination hc

end Risch.Build
