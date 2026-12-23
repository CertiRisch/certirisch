import Risch.AlgC.M4.P8.RemBlocksP
import Risch.GK.M4.P7.RemP
import Risch.GK.M4.P4.ResFin
import Risch.GK.M2.RB.RemDefs
import Risch.GK.GCInt5.Defs
import Risch.GK.Defs

/-!
# ADR 0065 GK group 4 (over a field `K`): P8-D7 `remBlocksP`, the remainder over `K`

Ported from `Risch/AlgC/M4/P8/RemBlocksP.lean` (ADR 0065 §28.49, route R): `mulMatZ`, `ldyZ`, `derZ`, `pCoordsZ`,
`ldTrP`, `ldTermsP`, `remBlocksP` over `AlgInputK K`, with blocks `(μ, [(c, u)])`, `μ, c ∈ K[z]`, `u : AEltK K`
(D-K0's block shape). Same bodies (the simple body; no `@[csimp]`), with one substitution: `μ` is split into its
monic irreducible factors over `K` by the run's factorization service `ClassCBase.fs` (`Risch.GK.C4.Fk`, `factorQ`'s
role), read as `[]` at `μ = 0` as `factorQ 0 = []` is (the service's spec says nothing at `0`). Each term is a trace
over `K[z]/(μ_f)` (`Risch.GK.M2.trQ`). The ℚ file is unchanged.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.M4.P8

open CompPoly Risch.GC Risch.GK.GCInt Risch.AlgCK Risch.AlgC.M4.P6 Risch.GK.M4.P7 Risch.GK.M2

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- Multiplication by `X` on `powB` over `K[x][z]`: entry `(s, j)` is the `yˢ`-coordinate of `X·yʲ`. -/
def mulMatZ (C : Curve K) (X : Fin C.n → ZQ K) : Matrix (Fin C.n) (Fin C.n) (ZQ K) :=
  fun s j => ∑ i : Fin C.n, X i * CPolynomial.C (m3 (mcPowP C) i j s)

/-- `∂_y X` in coordinates: `(k + 1)·X_{k+1}`. -/
def ldyZ (n : ℕ) (X : Fin n → ZQ K) : Fin n → ZQ K :=
  fun k => if h : k.1 + 1 < n then CPolynomial.C (pCK ((k.1 + 1 : ℕ) : K)) * X ⟨k.1 + 1, h⟩ else 0

/-- `D_y·X′` in coordinates: `D_y·∂ₓX + ∂_yX·yDerNumP`. -/
def derZ (C : Curve K) (X : Fin C.n → ZQ K) : Fin C.n → ZQ K :=
  fun k => CPolynomial.C (invDenP C (fyP C)) * dxZ (X k) +
    (mulMatZ C (ldyZ C.n X)).mulVec (fun j => CPolynomial.C (lget (yDerNumP C) j)) k

/-- An `AEltK`'s numerator rows `0, …, n − 1` as coordinates over `K[x][z]`. -/
def pCoordsZ (n : ℕ) (rows : List (List (Poly K))) : Fin n → ZQ K := fun r => zqOf (rows.getD r.1 [])

/-- **One term's trace** `Σ_{μ(ρ)=0} c(ρ)·X(ρ)′/X(ρ)` over `K` (P7's `ldP` over `K[x][z]`, M2's `ldTr` structure). -/
def ldTrP (C : Curve K) (μ c : Poly K) (X : Fin C.n → ZQ K) : BElt K :=
  if hn : 0 < C.n then
    if hd : 0 < μ.natDegree then
      let M := mulMatZ C X
      let N := M.det
      let w : Fin C.n → ZQ K := fun i => M.adjugate i ⟨0, hn⟩
      let P := (mulMatZ C (derZ C X)).mulVec w
      let S := zInv μ N hd
      ⟨(List.range C.n).map (fun k => if h : k < C.n then trQ μ (zLift c * S * P ⟨k, h⟩) else 0),
        invDenP C (fyP C) * (zMat μ N).det⟩
    else bZero C.n
  else bZero C.n

/-- The terms of one `(c, u)` over one factor `μ`: `(A-term, 1)` and `(D-term, −1)`. -/
def ldTermsP (C : Curve K) (μ : Poly K) (cu : Poly K × AEltK K) : List (BElt K × K) :=
  [(ldTrP C μ cu.1 (pCoordsZ C.n cu.2.num), 1), (ldTrP C μ cu.1 (yConst C.n (zqOf cu.2.den)), -1)]

variable [ClassCBase K]

/-- The monic irreducible factors over `K` (the run's service `ClassCBase.fs`), `[]` at `0` (as `factorQ`). -/
def factorK (g : Poly K) : List (Poly K × ℕ) := if g = 0 then [] else (ClassCBase.fs (K₀ := K)).factor g

/-- **P8-D7 `remBlocksP` over `K`. The remainder** `g − Σ_b blockVal b` on `powB`. -/
def remBlocksP (inp : AlgInputK K) (blocks : List (Poly K × List (Poly K × AEltK K))) : BElt K :=
  blocks.foldl (fun g b =>
    ((factorK b.1).flatMap fun fe => b.2.flatMap fun cu => ldTermsP inp.C fe.1 cu).foldl
      (fun g ta => bsub inp.C.n g ta.1 ta.2) g) (Risch.GK.M4.P4.gP inp)

end Risch.GK.M4.P8
