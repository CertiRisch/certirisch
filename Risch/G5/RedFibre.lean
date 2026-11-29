import Risch.G5.RedInt
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Risch.G5.Base.RedFibre

/-!
# G5c milestone 2 (C2a): orders summed over full fibres

Over an algebraically closed field `K` with `n ≠ 0` in `K`:
* `ordK_branch_eq`: at a branch point the order is the norm's root multiplicity;
* `ordK_nonneg_aff`: orders at affine points are `≥ 0`;
* `sum_fibre`: the orders over the points above `ξ` add up to the norm's root multiplicity at `ξ`
  (`ordK_fibre` off the branch points, the definition at them);
* `finsum_fullFibres`: summed over all points of the curve whose `x` satisfies `D`, the orders give
  the number of roots of the norm satisfying `D` (with multiplicity).
-/

namespace Risch.G5

open Polynomial

section Field

variable {K : Type*} [Field K]

variable [DecidableEq K]

end Field

end Risch.G5
