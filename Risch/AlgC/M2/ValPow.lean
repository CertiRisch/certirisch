import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Risch.Lint.DroppedHyp
import Risch.Algebraic.Generic.AlgC.M2.ValPow

/-!
# ADR 0058 part A, S3: valuations dominating a height-one prime (for M2-S7a)

`valuation_eq_pow_of_le_one`: a `ℤ`-valued valuation `w` on the fraction field of a Dedekind domain
`A`, `≤ 1` on `A`, whose elements of `A` with `w < 1` are exactly the height-one prime `v`, is
`v`'s valuation to a power `e ≥ 1` (`e` read off a uniformizer; `w = 1` where `v`'s valuation is
`1`, by `exists_primeCompl_mul_eq_of_integer`).
-/

namespace Risch.AlgC.M2

open IsDedekindDomain WithZero


end Risch.AlgC.M2
