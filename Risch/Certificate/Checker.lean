import Mathlib.FieldTheory.Differential.Basic
import Risch.Rational.RatFn

/-!
# Certificates for rational integrals (task 7)

An `IntegralCert` claims `∫ f = v + Σ cᵢ log Gᵢ` in `K(x)`. `checkIntegral`
checks it by multiplication and comparison only, with no gcds (ADR 0003 §6),
so concrete certificates over `ℚ` are closed by `decide +kernel`.

**What a certificate claims.** Only the Liouville-form identity
`f = v′ + Σ cᵢ·Gᵢ′/Gᵢ` with every `Gᵢ ≠ 0` (`checkIntegral_sound`). It does not
claim that `f`, `v` or the `Gᵢ` are reduced, squarefree or nonconstant, and
says nothing about integrands without such a form.

`checkIntegral_complete`: conversely, every true identity of this form (with
all `Gᵢ ≠ 0`) is accepted. This uses that equality of `CPolynomial`s is
semantic (canonical, trimmed coefficient arrays; `CPolynomial.eq_iff_coeff`,
`CPolynomial.toPoly_injective`).

Certificates use `ℚ` coefficients (decision of 2026-10-29; measurement in
ADR 0003 §6).
-/

namespace Risch

open CompPoly CPolynomial

variable {K : Type*} [Field K] [DecidableEq K]

/-- A certificate that `∫ f = v + Σ cᵢ log Gᵢ` in `K(x)`. It claims only the
Liouville-form identity `f = v′ + Σ cᵢ·Gᵢ′/Gᵢ` with every `Gᵢ ≠ 0`. -/
structure IntegralCert (K : Type*) [Field K] [DecidableEq K] where
  /-- The rational part `v`. -/
  v : RatFn K
  /-- The logarithmic part: pairs `(cᵢ, Gᵢ)`. -/
  logs : List (K × Poly K)

/-- `(S, L)` with `S/L = Σ cᵢ Gᵢ′/Gᵢ` and `L = ∏ Gᵢ`, accumulated without division. -/
def logFold (logs : List (K × Poly K)) : Poly K × Poly K :=
  logs.foldl (fun SL cG => (SL.1 * cG.2 + C cG.1 * derivative cG.2 * SL.2, SL.2 * cG.2)) (0, 1)

/-- The checker: every `Gᵢ ≠ 0`, and `f = v′ + S/L` cross-multiplied,
`A·Vd²·L = D·((Vn′·Vd − Vn·Vd′)·L + Vd²·S)`. Only multiplications and
comparisons; no gcds (ADR 0003 §6). -/
def checkIntegral (f : RatFn K) (c : IntegralCert K) : Bool :=
  let SL := logFold c.logs
  (c.logs.all fun cG => cG.2 != 0) &&
    decide (f.num * c.v.den ^ 2 * SL.2 =
      f.den * ((derivative c.v.num * c.v.den - c.v.num * derivative c.v.den) * SL.2 +
        c.v.den ^ 2 * SL.1))

section Correctness

open scoped Differential Risch

variable [Differential K] [Fact (∀ c : K, c′ = 0)]

local notation "ι" => algebraMap (Polynomial K) (RatFunc K)

/-- The logarithmic part `Σ cᵢ·Gᵢ′/Gᵢ` in `K(x)`. -/
noncomputable def logPart (logs : List (K × Poly K)) : RatFunc K :=
  (logs.map fun aG => RatFunc.C aG.1 * Differential.logDeriv (ι aG.2.toPoly)).sum

omit [DecidableEq K] in
lemma deriv_algebraMap (p : Polynomial K) : (ι p)′ = ι (Polynomial.derivative p) :=
  ratDeriv_algebraMap p

/-- The invariant of `logFold`, for any starting accumulator. -/
lemma logFold_aux : ∀ (logs : List (K × Poly K)) (S₀ L₀ : Poly K), L₀ ≠ 0 →
    (∀ cG ∈ logs, cG.2 ≠ 0) →
    let r := logs.foldl
      (fun SL cG => (SL.1 * cG.2 + C cG.1 * derivative cG.2 * SL.2, SL.2 * cG.2)) (S₀, L₀)
    r.2 ≠ 0 ∧ ι r.1.toPoly / ι r.2.toPoly = ι S₀.toPoly / ι L₀.toPoly + logPart logs := by
  intro logs
  induction logs with
  | nil => intro S₀ L₀ hL _; simp [logPart, hL]
  | cons cG rest ih =>
    intro S₀ L₀ hL hG
    obtain ⟨c, G⟩ := cG
    have hG0 : G ≠ 0 := hG (c, G) List.mem_cons_self
    have hL' : L₀ * G ≠ 0 := Poly.mul_ne_zero hL hG0
    obtain ⟨hr, heq⟩ := ih (S₀ * G + C c * derivative G * L₀) (L₀ * G) hL'
      (fun x hx => hG x (List.mem_cons_of_mem _ hx))
    refine ⟨hr, ?_⟩
    simp only [List.foldl_cons] at heq ⊢
    rw [heq]
    have hLι := RatFn.ι_ne_zero hL
    have hGι := RatFn.ι_ne_zero hG0
    simp only [logPart, List.map_cons, List.sum_cons, Differential.logDeriv, deriv_algebraMap]
    simp only [logPart] at *
    rw [toPoly_add, toPoly_mul, toPoly_mul, toPoly_mul, C_toPoly, derivative_toPoly,
      toPoly_mul, ← RatFunc.algebraMap_C]
    simp only [map_add, map_mul]
    field_simp
    ring

lemma logFold_spec (logs : List (K × Poly K)) (hG : ∀ cG ∈ logs, cG.2 ≠ 0) :
    (logFold logs).2 ≠ 0 ∧
      ι (logFold logs).1.toPoly / ι (logFold logs).2.toPoly = logPart logs := by
  obtain ⟨h1, h2⟩ := logFold_aux logs 0 1 one_ne_zero hG
  refine ⟨h1, ?_⟩
  rw [logFold, h2, toPoly_zero, map_zero, zero_div, zero_add]

/-- The checked polynomial identity is equivalent to the Liouville-form identity. -/
lemma identity_iff (f : RatFn K) (c : IntegralCert K) (hG : ∀ cG ∈ c.logs, cG.2 ≠ 0) :
    (f.num * c.v.den ^ 2 * (logFold c.logs).2 =
      f.den * ((derivative c.v.num * c.v.den - c.v.num * derivative c.v.den) *
        (logFold c.logs).2 + c.v.den ^ 2 * (logFold c.logs).1)) ↔
    f.toRatFunc = c.v.toRatFunc′ + logPart c.logs := by
  obtain ⟨hL, hS⟩ := logFold_spec c.logs hG
  have hD := RatFn.ι_ne_zero f.den_ne_zero
  have hVd := RatFn.ι_ne_zero c.v.den_ne_zero
  have hLι := RatFn.ι_ne_zero hL
  rw [← hS, ← RatFn.toRatFunc_deriv, RatFn.toRatFunc_def, RatFn.toRatFunc_def]
  simp only [RatFn.deriv, toPoly_mul, toPoly_sub, derivative_toPoly, map_mul, map_sub]
  rw [div_add_div _ _ (mul_ne_zero hVd hVd) hLι, div_eq_div_iff hD (mul_ne_zero
    (mul_ne_zero hVd hVd) hLι)]
  constructor
  · intro h
    have h' := congrArg (fun p => ι (CPolynomial.toPoly p)) h
    simp only [toPoly_mul, toPoly_pow, toPoly_sub, toPoly_add, derivative_toPoly, map_mul,
      map_pow, map_sub, map_add] at h' ⊢
    linear_combination h'
  · intro h
    apply toPoly_injective
    apply RatFunc.algebraMap_injective K
    simp only [toPoly_mul, toPoly_pow, toPoly_sub, toPoly_add, derivative_toPoly, map_mul,
      map_pow, map_sub, map_add] at h ⊢
    linear_combination h

/-- **Soundness.** A passing certificate gives the Liouville-form identity
`f = v′ + Σ cᵢ·Gᵢ′/Gᵢ` in `K(x)`, with every `Gᵢ ≠ 0` (since
`logDeriv 0 = 0`, a zero `Gᵢ` would otherwise go unnoticed). The certificate
claims nothing more. -/
theorem checkIntegral_sound {f : RatFn K} {c : IntegralCert K}
    (h : checkIntegral f c = true) :
    f.toRatFunc = c.v.toRatFunc′ +
        (c.logs.map fun aG => RatFunc.C aG.1 *
          Differential.logDeriv (algebraMap (Polynomial K) (RatFunc K) aG.2.toPoly)).sum ∧
      ∀ cG ∈ c.logs, cG.2 ≠ 0 := by
  simp only [checkIntegral, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq,
    decide_eq_true_eq] at h
  obtain ⟨hG, hid⟩ := h
  exact ⟨(identity_iff f c hG).mp hid, hG⟩

/-- **Completeness.** Every true Liouville-form identity with all `Gᵢ ≠ 0` is
accepted. -/
theorem checkIntegral_complete {f : RatFn K} {c : IntegralCert K}
    (hG : ∀ cG ∈ c.logs, cG.2 ≠ 0)
    (h : f.toRatFunc = c.v.toRatFunc′ +
        (c.logs.map fun aG => RatFunc.C aG.1 *
          Differential.logDeriv (algebraMap (Polynomial K) (RatFunc K) aG.2.toPoly)).sum) :
    checkIntegral f c = true := by
  simp only [checkIntegral, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq,
    decide_eq_true_eq]
  exact ⟨hG, (identity_iff f c hG).mpr h⟩

end Correctness

end Risch
