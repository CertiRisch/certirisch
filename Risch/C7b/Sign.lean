import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# ADR 0065 C7b: the sign lemma (frozen v2, ADR 0065 §28.39; copied verbatim from
`~/scratch/adr65/c7b/d1/Draft.v2.lean`, namespace `C7bSign` → `Risch.C7b.Sign`)

`w = q(x)·∏ rᵢ^eᵢ` with `w^m = T` checked exactly; `Reads`/`bridge3` need no sign. The sign enters where a reading
names the branch as a chosen root `W` of `T`: then `w = ζ·W`, `ζ` a constant `m`-th root of unity per interval.
`ζ` is computed (`zetaP`, `zetaR`) from the signs at one point, so the printer and the statements share one
executable definition.
-/

open Complex

namespace Risch.C7b.Sign

/-! ## Definitions (computable: the printer uses them) -/

/-- The least `m ≥ 1` with `nᵢ ∣ m·eᵢ` for all `i` (the merged index). -/
def mergeM (n e : List ℕ) : ℕ :=
  (List.zipWith (fun ni ei => ni / Nat.gcd ni ei) n e).foldl Nat.lcm 1

/-- A root of unity `exp(iπ·ang)`, `ang ∈ [0, 2)`. -/
structure Zeta where
  ang : ℚ
deriving DecidableEq, Repr

/-- Reduce an angle (in units of `π`) to `[0, 2)`. -/
def Zeta.mk' (a : ℚ) : Zeta := ⟨a - 2 * ⌊a / 2⌋⟩

/-- `exp(iπ·ang)`. -/
noncomputable def Zeta.toC (z : Zeta) : ℂ := Complex.exp (Real.pi * I * (z.ang : ℂ))

/-- **C7b-DZP. `ζ` for principal roots**, from the signs at one point: `aneg i` (`aᵢ < 0`), `qneg`, `Tneg`.
`ζ = sign q · exp(iπ(Σ eᵢ[aᵢ<0]/nᵢ − [T<0]/m))`. -/
def zetaP (n e : List ℕ) (aneg : List Bool) (qneg Tneg : Bool) : Zeta :=
  let m := mergeM n e
  Zeta.mk' ((if qneg then 1 else 0) +
    ((List.zipWith₃ (fun ni ei b => if b then (ei : ℚ) / ni else 0) n e aneg).sum) -
    (if Tneg then (1 : ℚ) / m else 0))

/-- **C7b-DZR. `ζ` for real roots** (odd roots of any sign, even roots of positive radicands), against `|T|^(1/m)`:
`ζ = sign q · ∏ sign(aᵢ)^eᵢ`, as `0` (for `+1`) or `1` (for `−1`). -/
def zetaR (e : List ℕ) (aneg : List Bool) (qneg : Bool) : Zeta :=
  Zeta.mk' ((if qneg then 1 else 0) + ((List.zipWith (fun ei b => if b && ei % 2 == 1 then (1 : ℚ) else 0) e aneg).sum))

/-! ## The roots -/

/-- The principal `n`-th root `exp(Log z / n)` (the complex reading). -/
noncomputable def proot (n : ℕ) (z : ℂ) : ℂ := Complex.exp (Complex.log z / n)

/-- The real odd root `sign x · |x|^(1/n)` (the proposed `∛`). -/
noncomputable def oroot (n : ℕ) (x : ℝ) : ℝ := SignType.sign x * |x| ^ ((1 : ℝ) / n)

/-- The merged monomial `q ∏ rᵢ^eᵢ` for any choice of roots. -/
noncomputable def mono {k : ℕ} (e : Fin k → ℕ) (q : ℝ → ℝ) (r : Fin k → ℝ → ℂ) (t : ℝ) : ℂ :=
  (q t : ℂ) * ∏ i, r i t ^ e i

/-! ## Statements -/

/-- **C7b-SG (general; degenerate zeros allowed).** If `{t ∈ J | T t ≠ 0}` is preconnected, any continuous choice
of roots gives `mono = ζ·W` on all of `J` for any continuous branch `W` of `W^m = T`, `ζ^m = 1` (at a zero of `T`
both sides vanish: a radicand vanishing at an endpoint, `q = 0`, repeated factors). -/
theorem sign_general {J : Set ℝ} {k m : ℕ} (hm : 0 < m) (e : Fin k → ℕ) (q T : ℝ → ℝ) (r : Fin k → ℝ → ℂ)
    (W : ℝ → ℂ) (hJ : IsPreconnected {t | t ∈ J ∧ T t ≠ 0})
    (hmono : ∀ t ∈ J, mono e q r t ^ m = T t) (hW : ∀ t ∈ J, W t ^ m = T t)
    (hc : ContinuousOn (mono e q r) J) (hWc : ContinuousOn W J) :
    ∃ ζ : ℂ, ζ ^ m = 1 ∧ ∀ t ∈ J, mono e q r t = ζ * W t := by
  sorry

/-- **C7b-SP (principal roots).** `T = q^m ∏ aᵢ^(m eᵢ/nᵢ)`, `m = mergeM n e`; on a preconnected `J` where no
`aᵢ`, `q` vanishes, `mono = (zetaP …).toC · proot m T`, the signs read at any `t₀ ∈ J`. -/
theorem sign_principal {J : Set ℝ} (hJ : IsPreconnected J) {k : ℕ} (n e : Fin k → ℕ) (hn : ∀ i, 0 < n i)
    (a : Fin k → ℝ → ℝ) (q T : ℝ → ℝ)
    (hT : ∀ t, T t = q t ^ mergeM (List.ofFn n) (List.ofFn e) *
      ∏ i, a i t ^ (mergeM (List.ofFn n) (List.ofFn e) * e i / n i))
    (ha : ∀ i, ∀ t ∈ J, a i t ≠ 0) (hq : ∀ t ∈ J, q t ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ J) :
    ∀ t ∈ J, mono e q (fun i t => proot (n i) (a i t)) t =
      (zetaP (List.ofFn n) (List.ofFn e) (List.ofFn fun i => decide (a i t₀ < 0)) (decide (q t₀ < 0))
        (decide (T t₀ < 0))).toC * proot (mergeM (List.ofFn n) (List.ofFn e)) (T t) := by
  sorry

/-- **C7b-SP2 (the lead's case).** `√a·√b = −√(ab)` for principal roots of negative reals. -/
theorem sqrt_neg_neg {a b : ℝ} (ha : a < 0) (hb : b < 0) : proot 2 a * proot 2 b = - proot 2 (a * b) := by
  sorry

/-- **C7b-SR′ (real roots, positive radicands, on an interval; analytic's form).** On a preconnected `J` where every
`aᵢ > 0` and `q ≠ 0` (continuous), the real roots' monomial is `sign(q t₀)·|T|^(1/m)`, and that value `W` is a
branch: `W^m = T` (even `m`: `T > 0`; odd `m`: `T` has `q`'s sign). Stated on the open gap, so a radicand vanishing at
an endpoint is outside `J`. -/
theorem sign_real' {J : Set ℝ} (hJ : IsPreconnected J) {k : ℕ} (n e : Fin k → ℕ) (hn : ∀ i, 0 < n i)
    (a : Fin k → ℝ → ℝ) (q T : ℝ → ℝ)
    (hT : ∀ t, T t = q t ^ mergeM (List.ofFn n) (List.ofFn e) *
      ∏ i, a i t ^ (mergeM (List.ofFn n) (List.ofFn e) * e i / n i))
    (ha : ∀ i, ∀ t ∈ J, 0 < a i t) (hq : ∀ t ∈ J, q t ≠ 0) (hqc : ContinuousOn q J) {t₀ : ℝ} (ht₀ : t₀ ∈ J) :
    ∀ t ∈ J, q t * ∏ i, (a i t ^ ((1 : ℝ) / n i)) ^ e i =
        (SignType.sign (q t₀) : ℝ) * |T t| ^ ((1 : ℝ) / mergeM (List.ofFn n) (List.ofFn e)) ∧
      ((SignType.sign (q t₀) : ℝ) * |T t| ^ ((1 : ℝ) / mergeM (List.ofFn n) (List.ofFn e))) ^
        mergeM (List.ofFn n) (List.ofFn e) = T t := by
  sorry

/-- **C7b-SR (real roots, pointwise; mixed indices).** Odd `nᵢ`: `oroot`, any sign; even `nᵢ`: `Real.rpow`, `aᵢ > 0`. Then
`mono = ζ·|T|^(1/m)` with `ζ = (zetaR …)` (`±1`), at every `t` (no interval needed: signs read at `t`). -/
theorem sign_real {k : ℕ} (n e : Fin k → ℕ) (hn : ∀ i, 0 < n i) (a : Fin k → ℝ → ℝ) (q T : ℝ → ℝ)
    (hT : ∀ t, T t = q t ^ mergeM (List.ofFn n) (List.ofFn e) *
      ∏ i, a i t ^ (mergeM (List.ofFn n) (List.ofFn e) * e i / n i))
    (t : ℝ) (heven : ∀ i, n i % 2 = 0 → 0 < a i t) :
    q t * ∏ i, (if n i % 2 = 1 then oroot (n i) (a i t) else a i t ^ ((1 : ℝ) / n i)) ^ e i =
      ((zetaR (List.ofFn e) (List.ofFn fun i => decide (a i t < 0)) (decide (q t < 0))).toC).re *
        |T t| ^ ((1 : ℝ) / mergeM (List.ofFn n) (List.ofFn e)) := by
  sorry

/-- **C7b-SR-odd.** All `nᵢ` odd: `m` is odd and `mono` is exactly the real `m`-th root of `T` (`ζ = 1`). -/
theorem sign_real_odd {k : ℕ} (n e : Fin k → ℕ) (hodd : ∀ i, n i % 2 = 1) (a : Fin k → ℝ → ℝ) (q T : ℝ → ℝ)
    (hT : ∀ t, T t = q t ^ mergeM (List.ofFn n) (List.ofFn e) *
      ∏ i, a i t ^ (mergeM (List.ofFn n) (List.ofFn e) * e i / n i)) (t : ℝ) :
    q t * ∏ i, oroot (n i) (a i t) ^ e i = oroot (mergeM (List.ofFn n) (List.ofFn e)) (T t) := by
  sorry

end Risch.C7b.Sign
