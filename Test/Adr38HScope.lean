import Risch.G5.Defs

/-!
# ADR 0038 amendment H: `inScope5` (G5-D1) without the genus bound

Value-level guards on the scope alone (this file imports only `Risch.G5.Defs`, so the mutation
spec `notes/decisions/0038H-mutants.json` can list `Defs.lean` as its draft): genus 5, 6 and 21 are
in; genus 0, `gcd(n, deg f) ≠ 1` and a non-superelliptic curve are out.
-/

namespace Risch.G5.TestH
open CompPoly Risch.GC Risch.G5

/-- `yⁿ = f`. -/
def sup (n : ℕ) (f : List ℚ) : Curve := ⟨n, -ofList f :: List.replicate (n - 1) 0⟩

-- genus 5 (`y² = x¹¹ + 1`), genus 6 (`y³ = x⁷ + 1`), genus 21 (`y⁷ = x⁸ + 1`): in
#guard inScope5 (sup 2 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])
#guard inScope5 (sup 3 [1, 0, 0, 0, 0, 0, 0, 1])
#guard inScope5 (sup 7 [1, 0, 0, 0, 0, 0, 0, 0, 1]) && supGenus 7 8 == 21
-- genus 1 (`y² = x³ + 1`): in; genus 0 (`y² = x + 1`): out
#guard inScope5 (sup 2 [1, 0, 0, 1]) && !inScope5 (sup 2 [1, 1])
-- `gcd(n, deg f) ≠ 1` (`y² = x⁴ + 1`, genus 1 by the formula): out
#guard !inScope5 (sup 2 [1, 0, 0, 0, 1])
-- not superelliptic (a nonzero lower coefficient): out
#guard !inScope5 ⟨3, [ofList [-1, 0, 0, 0, -1], ofList [0, 1], 0]⟩

end Risch.G5.TestH
