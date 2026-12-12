import Risch.AlgC.M4.P7.RemP
import Risch.AlgC.M2.RB.RemDefs

/-!
# ADR 0062 P8-D7 `remBlocksP`: the remainder over ℚ on class P (body for sign-off)

`remBlocksP inp bs = g − Σ_b blockVal b` on `powB` (P4's `gP`), with M2's `remBlocks` structure verbatim but for the
log-derivative: a block `(μ, [(c, u)])` stands for `Σ_{μ(ρ)=0} c(ρ)·u(ρ)′/u(ρ)`; `μ` is split by `factorQ` into its
monic irreducible factors `μ_f`, and each term is a trace over `ℚ[z]/(μ_f)`:
* `u = (Σ_{k<n} A_k yᵏ)/D` with `A_k, D ∈ ℚ[x][z]` (`ZQ`; rows past `n` dropped, as P7's `truncP`), and
  `u′/u = A′/A − D′/D`; each `X ∈ {A, D}` by `ldTrP`;
* the `y`-norm (P7's `ldP` over `ℚ[x][z]`): `M = mulMatZ C X` (multiplication by `X` on `powB`, P6's structure constants
  `m3 (mcPowP C)`), `N = det M`, `X̃ = adj(M)e₀`, so `X·X̃ = N`;
* `D_y·X′ = D_y·∂ₓX + ∂_yX·yDerNumP` (`y′ = yDerNumP/D_y`, `D_y = det M_{F_y}`, P7's), and `(D_y·X′)·X̃` by `mulMatZ`;
* the `z`-norm (M2's `zMat`, `zInv`): `S·N ≡ Q (mod μ_f)`, `Q = det zMat`;
* `c(ρ)·X(ρ)′/X(ρ) = (c·S·(D_y·X′)·X̃)(ρ)/(D_y·Q)`, summed over the roots by `trQ`.

**Rational residues** are not blocks (as M2/M3): when some residue factor is nonlinear, `checkPsi` gives every linear
factor `ψ = 0` (M2-S12c), and `reconE` still recovers every residue, rational ones included, from the nonlinear factors
(M2-S12a); `logBlocksP` keeps the nonlinear factors only, so `remBlocksP` subtracts exactly those blocks.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P8

open CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P6
  Risch.AlgC.M4.P7

/-- Multiplication by `X` on `powB` over `ℚ[x][z]`: entry `(s, j)` is the `yˢ`-coordinate of `X·yʲ`. -/
def mulMatZ (C : Curve) (X : Fin C.n → ZQ) : Matrix (Fin C.n) (Fin C.n) ZQ :=
  fun s j => ∑ i : Fin C.n, X i * CPolynomial.C (m3 (mcPowP C) i j s)

/-- `∂_y X` in coordinates: `(k + 1)·X_{k+1}`. -/
def ldyZ (n : ℕ) (X : Fin n → ZQ) : Fin n → ZQ :=
  fun k => if h : k.1 + 1 < n then CPolynomial.C (pC ((k.1 + 1 : ℕ) : ℚ)) * X ⟨k.1 + 1, h⟩ else 0

/-- `D_y·X′` in coordinates: `D_y·∂ₓX + ∂_yX·yDerNumP`. -/
def derZ (C : Curve) (X : Fin C.n → ZQ) : Fin C.n → ZQ :=
  fun k => CPolynomial.C (invDenP C (fyP C)) * dxZ (X k) +
    (mulMatZ C (ldyZ C.n X)).mulVec (fun j => CPolynomial.C (lget (yDerNumP C) j)) k

/-- An `AElt`'s numerator rows `0, …, n − 1` as coordinates over `ℚ[x][z]`. -/
def pCoordsZ (n : ℕ) (rows : List (List PQ)) : Fin n → ZQ := fun r => zqOf (rows.getD r.1 [])

/-- **One term's trace** `Σ_{μ(ρ)=0} c(ρ)·X(ρ)′/X(ρ)` over `ℚ` (P7's `ldP` over `ℚ[x][z]`, M2's `ldTr` structure). -/
def ldTrP (C : Curve) (μ c : PQ) (X : Fin C.n → ZQ) : BElt :=
  if hn : 0 < C.n then
    if hd : 0 < μ.natDegree then
      let M := mulMatZ C X
      let N := M.det
      let w : Fin C.n → ZQ := fun i => M.adjugate i ⟨0, hn⟩
      let P := (mulMatZ C (derZ C X)).mulVec w
      let S := zInv μ N hd
      ⟨(List.range C.n).map (fun k => if h : k < C.n then trQ μ (zLift c * S * P ⟨k, h⟩) else 0),
        invDenP C (fyP C) * (zMat μ N).det⟩
    else bZero C.n
  else bZero C.n

/-- The terms of one `(c, u)` over one factor `μ`: `(A-term, 1)` and `(D-term, −1)`. -/
def ldTermsP (C : Curve) (μ : PQ) (cu : PQ × AElt) : List (BElt × ℚ) :=
  [(ldTrP C μ cu.1 (pCoordsZ C.n cu.2.num), 1), (ldTrP C μ cu.1 (yConst C.n (zqOf cu.2.den)), -1)]

/-- **P8-D7 `remBlocksP` (body for sign-off). The remainder over ℚ** `g − Σ_b blockVal b` on `powB`. -/
def remBlocksP (inp : AlgInput) (blocks : List (PQ × List (PQ × AElt))) : BElt :=
  blocks.foldl (fun g b =>
    ((factorQ b.1).flatMap fun fe => b.2.flatMap fun cu => ldTermsP inp.C fe.1 cu).foldl
      (fun g ta => bsub inp.C.n g ta.1 ta.2) g) (P4.gP inp)

end Risch.AlgC.M4.P8
