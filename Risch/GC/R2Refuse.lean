import Risch.GC.Defs

/-!
# C1: the refusal check for absolute irreducibility (ADR 0065 §11.5, row "refuse, h ≥ 2")

Trust base (soundness, `¬ AbsIrr C`, to be proved): kept small. The certificate is `c ∈ E = K(x)[y]/(F)` and
`m ∈ K[T]` (the type enforces `m ∈ K[T]`, §11.10a finding 4).

**Representation of `c`:** a list of length `C.n + 1`: the first `C.n` entries are the numerators `u₀, …, u_{n−1}`
of `c`'s coordinates in `1, y, …, y^{n−1}` over `K(x)`, the last is their common denominator `d ≠ 0`:
`c = (Σ uᵢ yⁱ)/d`.

**Checked:** the shape (`C.Valid`, length, `d ≠ 0`); `m ≠ 0`; `m(c) = 0` in `E`, as
`Σ_k m_k u^k d^{N−k} ≡ 0 (mod F)` with `N = deg m` (Horner, `yreduce`); and `c ∉ K`: some `uᵢ` (`i ≥ 1`) is
nonzero, or `u₀/d` is not constant (`u₀·lc(d) ≠ lc(u₀)·d`).
-/

namespace Risch.GC

open CompPoly

variable {K : Type} [Field K] [DecidableEq K]

/-- `m(u/d)·d^N` reduced mod `F` (`N = deg m`), by Horner: `S_N = m_N`, `S_k = S_{k+1}·u + m_k·d^{N−k}`. -/
def evalAtCoords (C : Curve K) (u : List (Poly K)) (d m : Poly K) : List (Poly K) :=
  let N := m.natDegree
  (List.range N).foldr (fun k acc =>
      ladd (yreduce C.n C.low (lmul acc u)) [pCK (m.coeff k) * d ^ (N - k)])
    [pCK (m.coeff N)]

/-- **The refusal check** (§11.5): `c` is a nonconstant element of `E` annihilated by a nonzero `m ∈ K[T]`. -/
def checkConstants (C : Curve K) (c : List (Poly K)) (m : Poly K) : Bool :=
  let n := C.n
  let u := c.take n
  let d := lget c n
  C.Valid && c.length == n + 1 && d != 0 && m != 0 &&
  (evalAtCoords C u d m).all (· == 0) &&
  ((List.range n).any (fun i => i != 0 && lget u i != 0) ||
    lget u 0 * pCK d.leadingCoeff != pCK (lget u 0).leadingCoeff * d)

end Risch.GC
