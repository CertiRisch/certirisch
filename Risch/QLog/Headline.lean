import Risch.Run.Question
import Risch.Tower.Regular

/-!
# K1-B and K1-H (ADR 0007 open conjecture, restated on option 2; signed off 2026-11-10)

The headline `risch_ne_unknown` and its components, as they are proved. So far: the helper
`isRegularTower_prefix` (Appendix I's text).
-/

namespace Risch.QLog

/-- Helper: a prefix of a regular tower is regular (by `IsRegularTower.of_snoc`). -/
theorem isRegularTower_prefix {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (j : ℕ)
    (hj : j ≤ n) : IsRegularTower (T.prefix j hj) := by
  induction T with
  | base =>
    obtain rfl : j = 0 := by omega
    rwa [Tower.prefix_self]
  | snoc T s IH =>
    rename_i m
    by_cases hjm : j = m + 1
    · subst hjm
      rwa [Tower.prefix_self]
    · rw [Tower.prefix_snoc_of_le T s j (by omega)]
      exact IH hreg.of_snoc (by omega)

end Risch.QLog
