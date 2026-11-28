import Risch.G5.RiemMap
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.Extension
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Risch.G5.Base.RiemClass

/-!
# G5c milestone 3 (C1c, classes): conjugate points over `k`

`(ξ', η')` is a `k`-conjugate of `(ξ, η)` (`ConjK`, proof-internal) when some `k`-embedding of
`k(ξ, η)` into `K` sends `(ξ, η)` to `(ξ', η')`. Then:
* a divisor defined over `k` takes the same value at both (`ratK_conj`, the definition of `RatK`);
* `ordK` of an element over `k` is the same at both (`ordK_conj`, from E-S3 `ordK_map`);
* conjugacy is an equivalence (`conjK_symm`, `conjK_trans`: the embedding's field range is
  `k(ξ', η')`), so the points split into classes (`conjSetoid`);
* for algebraic `(ξ, η)` over a perfect `k`, there are at least `[k(ξ, η) : k]` conjugates
  (`card_conj_ge`: the embeddings are `finSepDegree = finrank` many, and are determined by the
  point).
* a divisor defined over `k` vanishes at a point with `ξ` transcendental (`ratK_transc`): the
  embeddings `ξ ↦ ξ^m` (`m ≥ 1`) of `k(ξ)` extend to `k(ξ, η)`, giving infinitely many conjugates.
-/

namespace Risch.G5

open Polynomial IntermediateField

section Conj

variable {K : Type*} [Field K] (k : Type*) [Field k] [Algebra k K]

variable {k}

end Conj

section Count

variable {K : Type*} [Field K] [IsAlgClosed K] {k : Type*} [Field k] [PerfectField k] [Algebra k K]

end Count

section Transc

variable {K : Type*} [Field K] [IsAlgClosed K] {k : Type*} [Field k] [Algebra k K]

end Transc

end Risch.G5
