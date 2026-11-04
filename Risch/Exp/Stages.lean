import Risch.Run.Question
import Risch.Run.FastResultant
import Risch.Rational.LogResultant

/-!
# P11a: the exp-level stages, model and executable (ADR 0005 P11.2, Appendix J; Bronstein pp.190, 200)

**Model** (generic differential field `k`, `k(t)` with `Dt = η₀·t`; draft v5's definitions):
* `ExpLogDerivAns` (S31's answers) and the stage's own check `yesOk`;
* `ordT` (the `t`-adic order) and `alphaSD`;
* `specialDenomExp` (RdeSpecialDenomExp, p.190) and `boundExp` (RdeBoundDegreeExp, p.200).

**Executable** (on `Poly K`, `Frac K`): `ordX`, `ordTX`, `alphaSDX`, `yesOkX`, `specialDenomExpX`,
`boundExpX`.

**Agreement** (the executable stages compute the model stages through `CPolynomial.toPoly` and
`Frac.toRF`): `ordX_eq`, `ordTX_eq`, `alphaSDX_eq`, `yesOkX_eq`, `specialDenomExpX_agree`,
`boundExpX_agree`.
-/

namespace Risch.Exp

set_option linter.unusedSectionVars false

open Polynomial Risch
open scoped Differential

/-! ## The model stages -/

section Model

open Classical

variable {k : Type*} [Field k] [Differential k]

local notation "φ" => algebraMap k[X] (RatFunc k)

/-- **S31.** An answer from the element-form oracle. -/
inductive ExpLogDerivAns (k : Type*) where
  | yes (m : ℤ) (z : k)
  | no
  | undecided

/-- **The stage's own check of a `yes`** (review 1 M-5). -/
noncomputable def ExpLogDerivAns.yesOk (η α : k) : ExpLogDerivAns k → Bool
  | .yes m z => decide (z ≠ 0 ∧ α = (m : k) * η + z′ / z)
  | _ => true

/-- The `t`-adic order of an element of `k(t)` (`ν_t`; `0` for `0`, handled by the callers). -/
noncomputable def ordT (f : RatFunc k) : ℤ :=
  (f.num.rootMultiplicity 0 : ℤ) - (f.denom.rootMultiplicity 0 : ℤ)

/-- `Remainder(−b/a, t)`, the value at `t = 0` of `−b/a`. -/
noncomputable def alphaSD (a : k[X]) (b : RatFunc k) : k :=
  -(b.num.eval 0 / b.denom.eval 0) / a.eval 0

/-- **RdeSpecialDenomExp (p.190)**: `n ≤ 0` (lowered by a checked "yes `m`"), `N ≥ 0`, output
`(a·tᴺ, (b + n·a·η₀)·tᴺ, c·t^(N−n), n)` with `h = t^(−n)`. `ν_t(0) = +∞` for `c`. A `yes` failing
its check gives `none`. -/
noncomputable def specialDenomExp (η₀ : k) (a : k[X]) (b c : RatFunc k) (ans : ExpLogDerivAns k) :
    Option (k[X] × RatFunc k × RatFunc k × ℤ) :=
  let nb := ordT b
  let n₀ : ℤ := if c = 0 then 0 else min 0 (ordT c - min 0 nb)
  let ask := b ≠ 0 ∧ nb = 0
  if ask ∧ ans.yesOk η₀ (alphaSD a b) = false then none else
  let n : ℤ := if ask then (match ans with | .yes m _ => min n₀ m | _ => n₀) else n₀
  let N : ℕ := if c = 0 then (max 0 (-nb)).toNat else (max (max 0 (-nb)) (n - ordT c)).toNat
  some (a * X ^ N, (b + (n : RatFunc k) * φ a * algebraMap k (RatFunc k) η₀) * φ (X ^ N),
    c * φ (X ^ (N + (-n).toNat)), n)

/-- **RdeBoundDegreeExp (p.200)**: `n = max(0, deg c − max(deg a, deg b))`, raised to `m` by a
checked "yes `m`" when `deg a = deg b`; `deg 0 = −∞` for `b` and `c`. A failing `yes` gives
`none`. -/
noncomputable def boundExp (η₀ : k) (a b c : k[X]) (ans : ExpLogDerivAns k) : Option ℤ :=
  let n : ℤ := if c = 0 then 0 else
    max 0 ((c.natDegree : ℤ) - max (a.natDegree : ℤ) (if b = 0 then 0 else (b.natDegree : ℤ)))
  if b ≠ 0 ∧ a.natDegree = b.natDegree then
    if ans.yesOk η₀ (-b.leadingCoeff / a.leadingCoeff) = false then none else
    match ans with | .yes m _ => some (max n m) | _ => some n
  else some n

end Model

/-! ## The executable stages -/

section Exec

variable {K : Type} [Field K] [DecidableEq K] [Differential K]

/-- The `t`-adic order of a polynomial (its trailing degree; `0` for `0`). -/
def ordX (p : Poly K) : ℕ :=
  ((List.range (p.natDegree + 1)).find? fun i => decide (p.coeff i ≠ 0)).getD 0

/-- The `t`-adic order of a reduced fraction. -/
def ordTX (f : Frac K) : ℤ := (ordX f.1.num : ℤ) - (ordX f.1.den : ℤ)

/-- `−b(0)/a(0)`. -/
def alphaSDX (a : Poly K) (b : Frac K) : K := -(b.1.num.eval 0 / b.1.den.eval 0) / a.eval 0

/-- The stage's check of a `yes`, executable. -/
def yesOkX (η α : K) : ExpLogDerivAns K → Bool
  | .yes m z => decide (z ≠ 0 ∧ α = (m : K) * η + z′ / z)
  | _ => true

/-- **RdeSpecialDenomExp (p.190), executable.** -/
def specialDenomExpX (η₀ : K) (a : Poly K) (b c : Frac K) (ans : ExpLogDerivAns K) :
    Option (Poly K × Frac K × Frac K × ℤ) :=
  let nb := ordTX b
  let n₀ : ℤ := if c = 0 then 0 else min 0 (ordTX c - min 0 nb)
  let ask := decide (b ≠ 0 ∧ nb = 0)
  if ask && !yesOkX η₀ (alphaSDX a b) ans then none else
  let n : ℤ := if ask then (match ans with | .yes m _ => min n₀ m | _ => n₀) else n₀
  let N : ℕ := if c = 0 then (max 0 (-nb)).toNat else (max (max 0 (-nb)) (n - ordTX c)).toNat
  some (a * CompPoly.CPolynomial.X ^ N,
    (b + (n : Frac K) * Run.ofP a * Frac.C η₀) * Run.ofP (CompPoly.CPolynomial.X ^ N),
    c * Run.ofP (CompPoly.CPolynomial.X ^ (N + (-n).toNat)), n)

/-- **RdeBoundDegreeExp (p.200), executable.** -/
def boundExpX (η₀ : K) (a b c : Poly K) (ans : ExpLogDerivAns K) : Option ℤ :=
  let n : ℤ := if c = 0 then 0 else
    max 0 ((c.natDegree : ℤ) - max (a.natDegree : ℤ) (if b = 0 then 0 else (b.natDegree : ℤ)))
  if b ≠ 0 ∧ a.natDegree = b.natDegree then
    if yesOkX η₀ (-b.leadingCoeff / a.leadingCoeff) ans = false then none else
    match ans with | .yes m _ => some (max n m) | _ => some n
  else some n

end Exec

/-! ## Agreement -/

section Agree

variable {K : Type} [Field K] [DecidableEq K] [Differential K]

local notation "ι" => algebraMap K[X] (RatFunc K)
local notation "τ" => CompPoly.CPolynomial.toPoly

theorem yesOkX_eq (η α : K) (ans : ExpLogDerivAns K) : yesOkX η α ans = ans.yesOk η α := by
  cases ans <;> simp [yesOkX, ExpLogDerivAns.yesOk]

/-- `ordX` is the trailing degree. -/
theorem ordX_eq (p : Poly K) : ordX p = (τ p).natTrailingDegree := by
  unfold ordX
  cases h : (List.range (p.natDegree + 1)).find? (fun i => decide (p.coeff i ≠ 0)) with
  | none =>
    rw [List.find?_eq_none] at h
    have hp : τ p = 0 := by
      ext i
      rw [coeff_zero, ← CompPoly.CPolynomial.coeff_toPoly]
      by_cases hi : i < p.natDegree + 1
      · simpa using h i (List.mem_range.mpr hi)
      · rw [CompPoly.CPolynomial.coeff_toPoly]
        exact coeff_eq_zero_of_natDegree_lt (by
          rw [← CompPoly.CPolynomial.natDegree_toPoly]; omega)
    simp [hp]
  | some i =>
    rw [List.find?_range_eq_some] at h
    obtain ⟨hi, -, hlt⟩ := h
    simp only [decide_eq_true_eq] at hi
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hlt
    rw [CompPoly.CPolynomial.coeff_toPoly] at hi
    have hp : τ p ≠ 0 := fun h0 => hi (by rw [h0, coeff_zero])
    refine le_antisymm (le_natTrailingDegree hp fun m hm => ?_) (natTrailingDegree_le_of_ne_zero hi)
    rw [← CompPoly.CPolynomial.coeff_toPoly]; exact hlt m hm

/-- A reduced fraction's `toRF` has its representative's numerator and denominator. -/
theorem toRF_num_denom (b : Frac K) :
    (Frac.toRF b).num = τ b.1.num ∧ (Frac.toRF b).denom = τ b.1.den := by
  have hcop := Risch.Poly.isCoprime_of_gcdMonic_eq_one b.2.2
  have hmon := (CompPoly.CPolynomial.monic_toPoly_iff b.1.den).mp b.2.1
  have := num_denom_div_of_isCoprime hcop hmon
  rwa [Frac.toRF, RatFn.toRatFunc_def]

theorem ordTX_eq (b : Frac K) : ordTX b = ordT (Frac.toRF b) := by
  rw [ordTX, ordT, (toRF_num_denom b).1, (toRF_num_denom b).2, ordX_eq, ordX_eq,
    rootMultiplicity_eq_natTrailingDegree', rootMultiplicity_eq_natTrailingDegree']

theorem alphaSDX_eq (a : Poly K) (b : Frac K) : alphaSDX a b = alphaSD (τ a) (Frac.toRF b) := by
  rw [alphaSDX, alphaSD, (toRF_num_denom b).1, (toRF_num_denom b).2,
    CompPoly.CPolynomial.eval_toPoly, CompPoly.CPolynomial.eval_toPoly,
    CompPoly.CPolynomial.eval_toPoly]

lemma toPoly_eq_zero_iff' (p : Poly K) : τ p = 0 ↔ p = 0 :=
  CompPoly.CPolynomial.toPoly_eq_zero_iff p

/-- **`boundExpX` computes `boundExp`.** -/
theorem boundExpX_agree (η₀ : K) (a b c : Poly K) (ans : ExpLogDerivAns K) :
    boundExpX η₀ a b c ans = boundExp η₀ (τ a) (τ b) (τ c) ans := by
  unfold boundExpX boundExp
  simp only [← CompPoly.CPolynomial.natDegree_toPoly, ← CompPoly.CPolynomial.leadingCoeff_toPoly,
    toPoly_eq_zero_iff', yesOkX_eq]
  have hb : (τ b = 0) ↔ b = 0 := toPoly_eq_zero_iff' b
  have hc : (τ c = 0) ↔ c = 0 := toPoly_eq_zero_iff' c
  split_ifs <;> cases ans <;> simp_all

lemma toRF_injective' : Function.Injective (Frac.toRF (K := K)) := Frac.toRF_injective

/-- **`specialDenomExpX` computes `specialDenomExp`** (outputs through `toPoly` and `toRF`). -/
theorem specialDenomExpX_agree (η₀ : K) (a : Poly K) (b c : Frac K) (ans : ExpLogDerivAns K) :
    (specialDenomExpX η₀ a b c ans).map (fun o => (τ o.1, Frac.toRF o.2.1, Frac.toRF o.2.2.1, o.2.2.2)) =
      specialDenomExp η₀ (τ a) (Frac.toRF b) (Frac.toRF c) ans := by
  have hb0 : (b = 0) ↔ Frac.toRF b = 0 := ⟨fun h => by rw [h, Frac.toRF_zero],
    fun h => toRF_injective' (h.trans Frac.toRF_zero.symm)⟩
  have hc0 : (c = 0) ↔ Frac.toRF c = 0 := ⟨fun h => by rw [h, Frac.toRF_zero],
    fun h => toRF_injective' (h.trans Frac.toRF_zero.symm)⟩
  have hP : ∀ p : Poly K, Frac.toRF (Run.ofP p) = ι (τ p) := Run.toRF_ofP
  unfold specialDenomExpX specialDenomExp
  simp only [ordTX_eq, alphaSDX_eq, yesOkX_eq, ← hc0]
  split_ifs <;> cases ans <;> simp_all

end Agree

end Risch.Exp
