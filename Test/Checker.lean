import Risch.Certificate.Checker

/-!
# Tests for the certificate checker (task 7)

Concrete certificates over `ℚ` are checked by `decide +kernel` (no
`native_decide`), then restated in `ℚ(x)` with `checkIntegral_sound`.
-/

namespace Risch.CheckerTest

open CompPoly CPolynomial
open scoped Differential Risch

local instance : Differential ℚ := ⟨0⟩

local instance : Fact (∀ c : ℚ, c′ = 0) := ⟨fun c => Derivation.zero_apply c⟩

/-! ## `∫ 2x/(x² − 2) = log(x² − 2)` (the ADR 0003 §6 toy) -/

def toyF : RatFn ℚ := ⟨C 2 * X, X ^ 2 - C 2, by decide +kernel⟩
def toyCert : IntegralCert ℚ := ⟨0, [(1, X ^ 2 - C 2)]⟩

theorem toy_check : checkIntegral toyF toyCert = true := by decide +kernel

/-- The restated result in `ℚ(x)` (constants written with `RatFunc.C`, ADR 0003 §4). -/
theorem toy_certificate :
    (RatFunc.C 2 * RatFunc.X / (RatFunc.X ^ 2 - RatFunc.C 2) : RatFunc ℚ) =
      Differential.logDeriv (RatFunc.X ^ 2 - RatFunc.C 2 : RatFunc ℚ) := by
  obtain ⟨h, -⟩ := checkIntegral_sound toy_check
  simp only [toyCert] at h
  rw [RatFn.toRatFunc_zero, map_zero, zero_add] at h
  simpa only [toyF, RatFn.toRatFunc_def, toPoly_mul, toPoly_sub, toPoly_pow, C_toPoly,
    X_toPoly, map_mul, map_sub, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, map_one, one_mul] using h

/-! ## Rejections -/

-- wrong constant: `∫ 2x/(x² − 2) ≠ 2·log(x² − 2)`
#guard !checkIntegral toyF ⟨0, [(2, X ^ 2 - C 2)]⟩
-- a zero `Gᵢ` is rejected even where the identity holds trivially (`L = 0`)
#guard !checkIntegral (0 : RatFn ℚ) ⟨0, [(1, 0)]⟩

/-! ## Broken certificates (task 11): each must be rejected

Mutations of the valid certificate for Bronstein Example 2.2.1 (SI-I pp.40–41):
`∫ f = g + log x`. Checked by the kernel. -/

def exF : RatFn ℚ := ⟨X ^ 7 - C 24 * X ^ 4 - C 4 * X ^ 2 + C 8 * X - C 8,
  X ^ 8 + C 6 * X ^ 6 + C 12 * X ^ 4 + C 8 * X ^ 2, by decide +kernel⟩
def exG : RatFn ℚ := ⟨C 3 * X ^ 3 + C 8 * X ^ 2 + C 6 * X + C 4,
  X ^ 5 + C 4 * X ^ 3 + C 4 * X, by decide +kernel⟩

/-- The valid certificate. -/
theorem ex_ok : checkIntegral exF ⟨exG, [(1, X)]⟩ = true := by decide +kernel
/-- Positive control: a constant added to `v` does not change `v′`. -/
theorem ex_ok_const : checkIntegral exF ⟨exG + 1, [(1, X)]⟩ = true := by decide +kernel

/-- 1. Wrong log coefficient. -/
theorem ex_bad_coeff : checkIntegral exF ⟨exG, [(2, X)]⟩ = false := by decide +kernel
/-- 2. Dropped log term. -/
theorem ex_bad_drop : checkIntegral exF ⟨exG, []⟩ = false := by decide +kernel
/-- 3. Sign flip of the log coefficient. -/
theorem ex_bad_sign : checkIntegral exF ⟨exG, [(-1, X)]⟩ = false := by decide +kernel
/-- 4. Wrong `v`: one numerator coefficient changed (`3x³ → 2x³`). -/
theorem ex_bad_v : checkIntegral exF
    ⟨⟨C 2 * X ^ 3 + C 8 * X ^ 2 + C 6 * X + C 4, X ^ 5 + C 4 * X ^ 3 + C 4 * X,
      by decide +kernel⟩, [(1, X)]⟩ = false := by decide +kernel
/-- 5. Sign flip of `v`. -/
theorem ex_bad_neg_v : checkIntegral exF ⟨-exG, [(1, X)]⟩ = false := by decide +kernel
/-- 6. Wrong log argument (`log(x + 1)` for `log x`). -/
theorem ex_bad_arg : checkIntegral exF ⟨exG, [(1, X + 1)]⟩ = false := by decide +kernel

/-! ## A realistic certificate (ADR 0003 §6 measurement)

`v = (x³ + 2x − 5)/(3x⁴ − x + 7)`, `3/7·log(x³ − 2x + 11/3)`,
`−2/5·log(x⁴ + x² − 5/2)`; the checked identity has degree 29. Kernel time
about 8 s. -/

def realA : Poly ℚ := ofArray #[(5:ℚ)/2, (-1931:ℚ)/135, (-24926:ℚ)/945, (-21689:ℚ)/270, (36677:ℚ)/378, (-2273:ℚ)/126, (-22489:ℚ)/630, (4147:ℚ)/945, (443:ℚ)/105, (71:ℚ)/70, (809:ℚ)/630, (-769:ℚ)/105, (99:ℚ)/35, (-1:ℚ)/3, (-11:ℚ)/35]
def realD : Poly ℚ := ofArray #[(-2695:ℚ)/54, (1120:ℚ)/27, (67:ℚ)/6, (-1601:ℚ)/54, (-416:ℚ)/27, (961:ℚ)/54, (425:ℚ)/27, (-163:ℚ)/9, (169:ℚ)/18, (-2:ℚ)/1, (13:ℚ)/3, (1:ℚ)/6, (3:ℚ)/1, (-1:ℚ)/1, (0:ℚ)/1, (1:ℚ)/1]
def realVn : Poly ℚ := ofArray #[(-5:ℚ)/1, (2:ℚ)/1, (0:ℚ)/1, (1:ℚ)/1]
def realVd : Poly ℚ := ofArray #[(7:ℚ)/1, (-1:ℚ)/1, (0:ℚ)/1, (0:ℚ)/1, (3:ℚ)/1]
def realG1 : Poly ℚ := ofArray #[(11:ℚ)/3, (-2:ℚ)/1, (0:ℚ)/1, (1:ℚ)/1]
def realG2 : Poly ℚ := ofArray #[(-5:ℚ)/2, (0:ℚ)/1, (1:ℚ)/1, (0:ℚ)/1, (1:ℚ)/1]

def realF : RatFn ℚ := ⟨realA, realD, by decide +kernel⟩
def realV : RatFn ℚ := ⟨realVn, realVd, by decide +kernel⟩
def realCert : IntegralCert ℚ := ⟨realV, [((3:ℚ)/7, realG1), ((-2:ℚ)/5, realG2)]⟩

theorem real_check : checkIntegral realF realCert = true := by decide +kernel

-- 7. Broken realistic certificate: `3/7 → 3/8` (compiled check)
#guard !checkIntegral realF ⟨realV, [((3:ℚ)/8, realG1), ((-2:ℚ)/5, realG2)]⟩
-- 8. Broken realistic certificate: second logarithm dropped
#guard !checkIntegral realF ⟨realV, [((3:ℚ)/7, realG1)]⟩

end Risch.CheckerTest
