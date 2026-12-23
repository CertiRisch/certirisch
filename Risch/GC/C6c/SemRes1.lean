import Risch.GCInt.Family
import Risch.Algebraic.Generic.GC.C6c.SemRes1

/-!
# ADR 0065 C6c-6 (C6-4): residues at a `DPlace` through a uniformizer (generic)

The tool behind S1–S3 (`SemRes2.lean`, `SemRes3.lean`). For a field `F` embedded in `L` by `E` (with `E` turning
some function `D` into `L`'s derivation), a valuation `V` on `F` with a uniformizer `z`, and the `DPlace`s `p` of `L`
whose order on `E(F)` is `e·(−log V)` (`RelV`, M1's `DOver` shape):

* `res_red`: every `g ∈ F` has a `b ∈ F` with `V b ≤ 1` such that `res_p(E g) = e·(p.φ(E b))₀` at **every** such `p`
  (index `e`). Write `g dx = c dz`, `c = c₀ z^{-N}` with `V c₀ ≤ 1`; for `N ≥ 2`,
  `c dz = c₁ dz − d(c₀ z^{1−N}/(N−1))` with `c₁ = (dc₀/dz)·z^{1−N}/(N−1)` of pole order `< N` (the derivative of a
  regular element in a uniformizer is regular); `N = 1` is `res(c₀·dz/z) = e·c₀(0)`.
* `coeff0_match`: two such places agree on the constant terms of elements with `V ≤ 1` as soon as one of them
  does on a pair of elements.

So two places over the same place of `F` have proportional residues once their constant-term maps are matched: no
expansion of one place through the other (no substitution of series) is needed.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GC.C6c

open Risch.GCInt Risch.Hyp.Laurent HahnSeries
open scoped Differential

/-! ## Laurent series helpers -/

section Laurent

variable {K : Type*} [Field K]


variable [CharZero K]


end Laurent

/-! ## Places related to a valuation -/

section Rel

variable {Ck L : Type} [Field Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]
variable {F : Type} [Field F] (E : F →+* L) (V : Valuation F (WithZero (Multiplicative ℤ)))


variable {E V}


end Rel

/-! ## The reduction -/

section Red

variable {Ck L : Type} [Field Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]
variable {F : Type} [Field F] {E : F →+* L} {V : Valuation F (WithZero (Multiplicative ℤ))} {D : F → F}


end Red

end Risch.GC.C6c
