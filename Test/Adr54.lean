import Risch.AlgC.M1.LP

/-!
# ADR 0054's tests

Amendment A item 3's counterexample (a permanent negative control, lead 2026-11-22): the witness at
infinity that `fibreInfOf` produced before its precision was raised (`N = 3` on `y² = x³ + 1`)
passes `checkSuppP`, and no `L(D)` certificate for `D = 0` passes `checkLP` there
(`fib3_no_cert`, from `checkLP_prec`). So M1-S14 with only `s.fins = []` was false; it is stated
on the run's support `⟨[], fibreInfOf C⟩`.
-/

namespace Risch.AlgC.M1.T54
open CompPoly Risch.GC Risch.GCInt Risch.G5 Risch.AlgC.M1

def q (cs : List ℚ) : PQ := ofList cs
/-- `yⁿ = T` as ADR 0029's `Curve`. -/
def sup (n : ℕ) (T : PQ) : Curve := ⟨n, -T :: List.replicate (n - 1) 0⟩

/-! ## Amendment A item 3: the precision-3 witness at infinity -/

abbrev C3 : Curve := sup 2 (q [1, 0, 0, 1])
/-- The witness at infinity `fibreInfOf` produced before 619ed7e7 (precision `n·Σaᵢ + r + 2`, i.e.
`E := 0` in the precision): `N = 3` on `y² = x³ + 1`. -/
def fib3 : FibreW := ⟨pX, [infWOf { infData C3 with E := 0 }], []⟩

-- amendment A item 3's counterexample (permanent negative control): the precision-3 witness passes
-- `checkSuppP` (and M1-S6's checks) ...
#guard checkSuppP C3 ⟨[], fib3⟩
-- ... but no certificate passes `checkLP` for `D = 0` (`checkLP_prec`: `e·E·(n−1) − m + e = 6 > 3`)
theorem fib3_no_cert (lc : LCert) : checkLP C3 ⟨[], fib3⟩ ⟨[], [0]⟩ lc = false := by
  by_contra h
  have hp := checkLP_prec C3 fib3 _ rfl 0 le_rfl lc (by simpa using h)
  have h1 : C3.infExp = 2 := by decide +kernel
  have h2 : (infWOf { infData C3 with E := 0 }).e = 2 := by decide +kernel
  have h3 : (infWOf { infData C3 with E := 0 }).ys.length = 3 := by decide +kernel
  have h4 : C3.n = 2 := rfl
  rw [h1, h2, h3, h4] at hp
  norm_num at hp
-- in particular the closed-form certificate fails there, and passes on the run's witness
#guard !checkLP C3 ⟨[], fib3⟩ ⟨[], [0]⟩ (lcOf C3 ⟨[], fib3⟩ ⟨[], [0]⟩)
#guard checkLP C3 ⟨[], fibreInfOf C3⟩ ⟨[], [0]⟩ (lcOf C3 ⟨[], fibreInfOf C3⟩ ⟨[], [0]⟩)

end Risch.AlgC.M1.T54
