import Risch.G5.RiemAux
import Risch.G5.RiemClass
import Risch.G5.Base.RiemCore

/-!
# G5c milestone 3 (C1c): E-S1, Riemann's inequality over `k`

ADR 0038 amendment E, E-S1 `riemann_core` (signed off 2026-11-19).

Proof (the ADR's sketch):
* `Z`: the affine curve points over a root of `q₀` or in `D`'s support; `c(P) = ord_P q₀ − D(P) ≥ 0`
  (`hpole`), and `Σ_Z c = n·deg q₀ − Σ_aff D` (the fibre identity, `sum_oqZ_fibre`).
* `S = {c > 0} ⊆ Z` is closed under conjugacy over `k`, its points are algebraic (`ratK_transc`), and
  `c` is constant on classes (`ratK_conj`, `ordK_conj`).
* One `k`-linear condition map per class (`exists_cond` over `k(t)` at a representative `t`), with
  `dim ≤ c(t)·[k(t):k] ≤ Σ_{class} c` (`card_conj_ge`).
* On the monomials of weight `≤ N = n·deg q₀ + D(∞)` (at least `N + 1 − g` of them, `card_idxW_ge`),
  the common kernel has dimension `≥ N + 1 − g − Σ_S c = deg D − g + 1` (`exists_indep_ker`); its
  elements lie in `LKq` (at `∞` by the weights, at `S` by the conditions and conjugacy, elsewhere since
  `c ≤ 0`).
-/

namespace Risch.G5

open Polynomial IntermediateField

section Transfer

variable {K : Type*} [Field K] {k : Type*} [Field k] [Algebra k K]

end Transfer

end Risch.G5
