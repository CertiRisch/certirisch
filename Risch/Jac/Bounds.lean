import Risch.Jac.Defs

/-!
# The default search bounds (ADR 0023 J5i)

The lead's answer 1 (2026-11-12): the bounds are caller-supplied (V13, V14 cite them), and J5i
records a fixed default for reproducibility. The values are the ADR's proposal from the t8 data,
checked at J5i on the synthetic inputs (`Test/JacCorpus.lean`). Untrusted: every answer is sound
for every bound (V11), and `noCertificate b` cites `b` (V13, V19).
-/

namespace Risch.Jac

/-- The default bounds: primes `p ≤ 31`, base multiples `k ≤ 12`, torsion orders `n ≤ 60`. -/
def defaultJacBounds : SearchBounds := ⟨31, 12, 60⟩

end Risch.Jac
