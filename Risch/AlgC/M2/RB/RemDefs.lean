import Risch.AlgC.M2.RB.RatPart
import Risch.G5.Base.RedNorm

/-!
# ADR 0058 part B, B4: M2-D18 `remBlocks` (the remainder over ℚ; body S5's, for sign-off)

`remBlocks J bs` is `g − Σ_b blockVal b − (g₀ − v₀′)` on `powB`, computed over `ℚ` (rule 9c: from `J`
and the blocks alone; no witness). A block `(μ, [(c, u)])` stands for `Σ_{μ(ρ)=0} Σ c(ρ)·u(ρ)′/u(ρ)`
over the **distinct** roots of `μ` (`rootsZ`), for any `μ` (M2-S18 has no hypothesis on it): `μ` is
split by F1's `factorQ` into monic irreducible, pairwise distinct factors `μ_f` (separable, with
disjoint roots), and each term is a trace over `ℚ[z]/(μ_f)` computed with no inverse witness:

* `u = (Σₖ Aₖ yᵏ)/D` with `Aₖ, D ∈ ℚ[x][z]` (`ZQ`; `y`-powers `≥ n` folded by `yⁿ = T`), and
  `u′/u = A′/A − D′/D`; each `X ∈ {A, D}` is handled by `ldTr`:
* the `y`-norm: `M = mulMatG n T X` (multiplication by `X`), `N = det M ∈ ℚ[x][z]`, and the first
  column `X̃` of `adj M`, so that `X·X̃ = N` (`yⁿ = T`);
* `(nT)·X′ = Σₖ (nT·∂ₓXₖ + k·T′·Xₖ) yᵏ` (`y′ = T′y/(nT)`), and `X′·X̃` by `mulMatG` again;
* the `z`-norm: `M_N` the matrix of multiplication by `N` on `ℚ[x][z]/(μ_f)` (basis `1, …, z^{d−1}`),
  `Q = det M_N ∈ ℚ[x]`, and `S` from the first column of `adj M_N`, so that `S·N ≡ Q (mod μ_f)`;
* then `c(ρ)·X(ρ)′/X(ρ) = (c·S·(nT·X′)·X̃)(ρ)/(nT·Q)` at every root `ρ`, and the sum over the roots
  is the trace, paired with `μ_f`'s power sums (`Risch.Run.powerSumsC`).

Mathlib's `Matrix.det` and `Matrix.adjugate` are computable (sums over permutations), and are what the
run evaluates; `n` and `deg μ_f` are small on the corpus (known debt if not).
-/

namespace Risch.AlgC.M2

open Risch Risch.GC Risch.GCInt Risch.G5 CompPoly Risch.AlgC.M1

/-- Polynomials in `z` with coefficients in `ℚ[x]`. -/
abbrev ZQ := CPolynomial PQ

/-- `ℚ → ℚ[x]`, the constants, as a ring map. -/
def pCHom : ℚ →+* PQ where
  toFun := pC
  map_one' := CPolynomial.toPoly_injective (by simp [pC, CPolynomial.C_toPoly, CPolynomial.toPoly_one])
  map_mul' a b := CPolynomial.toPoly_injective (by simp [pC, CPolynomial.C_toPoly, CPolynomial.toPoly_mul])
  map_zero' := CPolynomial.toPoly_injective (by simp [pC, CPolynomial.C_toPoly, CPolynomial.toPoly_zero])
  map_add' a b := CPolynomial.toPoly_injective (by simp [pC, CPolynomial.C_toPoly, CPolynomial.toPoly_add])

/-- `c ∈ ℚ[z]` as an element of `ℚ[x][z]` (constant in `x`). -/
def zLift (c : PQ) : ZQ := CPolynomial.mapRingHom pCHom c

/-- A polynomial in `x` with `ℚ[z]`-coefficients (an `AElt` row, index the power of `x`) in `ℚ[x][z]`. -/
def zqOf (a : List PQ) : ZQ :=
  ((List.range a.length).map fun j => zLift (a.getD j 0) * CPolynomial.C ((CPolynomial.X : PQ) ^ j)).sum

/-- The `x`-derivative, coefficientwise in `z`. -/
def dxZ (a : ZQ) : ZQ :=
  ((List.range (a.natDegree + 1)).map fun i =>
    CPolynomial.C (CPolynomial.derivative (a.coeff i)) * CPolynomial.X ^ i).sum

/-- An `AElt`'s numerator rows in the basis `1, y, …, y^{n−1}` (powers `≥ n` folded by `yⁿ = T`). -/
def yCoords (n : ℕ) (T : PQ) (rows : List (List PQ)) : Fin n → ZQ := fun r =>
  ((List.range rows.length).map fun k =>
    if k % n = r.1 then CPolynomial.C (T ^ (k / n)) * zqOf (rows.getD k []) else 0).sum

/-- A denominator (`y⁰` only) as coordinates. -/
def yConst (n : ℕ) (D : ZQ) : Fin n → ZQ := fun r => if r.1 = 0 then D else 0

/-- `(nT)·X′` in coordinates: `nT·∂ₓXₖ + k·T′·Xₖ` (`y′ = T′y/(nT)`). -/
def yDer (n : ℕ) (T : PQ) (b : Fin n → ZQ) : Fin n → ZQ := fun k =>
  CPolynomial.C (pC (n : ℚ) * T) * dxZ (b k) + CPolynomial.C (pC (k : ℚ) * CPolynomial.derivative T) * b k

/-- The trace over `ℚ[z]/(μ)` of `a`, coefficientwise in `x`: `Σ_{i<d} pᵢ·(a mod μ)ᵢ`. -/
def trQ (μ : PQ) (a : ZQ) : PQ :=
  let r := a.modByMonic (zLift μ)
  let ps := Risch.Run.powerSumsC μ
  ((List.range μ.natDegree).map fun i => pC (ps.getD i 0) * r.coeff i).sum

/-- The `z`-norm matrix: multiplication by `N` on `ℚ[x][z]/(μ)`, basis `1, …, z^{d−1}`. -/
def zMat (μ : PQ) (N : ZQ) : Matrix (Fin μ.natDegree) (Fin μ.natDegree) PQ :=
  fun i j => ((CPolynomial.X ^ (j : ℕ) * N).modByMonic (zLift μ)).coeff i

/-- `S` with `S·N ≡ det (zMat μ N) (mod μ)`: the first column of the adjugate. -/
def zInv (μ : PQ) (N : ZQ) (hd : 0 < μ.natDegree) : ZQ :=
  ∑ i : Fin μ.natDegree, CPolynomial.C ((zMat μ N).adjugate i ⟨0, hd⟩) * CPolynomial.X ^ (i : ℕ)

/-- The zero element of `powB` (coordinates `0`, denominator `1`). -/
def bZero (n : ℕ) : BElt := ⟨(List.range n).map fun _ => 0, 1⟩

/-- **One term's trace** `Σ_{μ(ρ)=0} c(ρ)·X(ρ)′/X(ρ)` over `ℚ` (`μ` monic irreducible; `X` in
coordinates over `ℚ[x][z]`, read at `z = ρ`). -/
def ldTr (n : ℕ) (T μ c : PQ) (X : Fin n → ZQ) : BElt :=
  if hn : 0 < n then
    if hd : 0 < μ.natDegree then
      let M := mulMatG n (CPolynomial.C T) X
      let N := M.det
      let w : Fin n → ZQ := fun i => M.adjugate i ⟨0, hn⟩
      let P := (mulMatG n (CPolynomial.C T) (yDer n T X)).mulVec w
      let S := zInv μ N hd
      ⟨(List.range n).map (fun k => if h : k < n then trQ μ (zLift c * S * P ⟨k, h⟩) else 0),
        pC (n : ℚ) * T * (zMat μ N).det⟩
    else bZero n
  else bZero n

/-- The terms of one `(c, u)` over one factor `μ`: `(A-term, 1)` and `(D-term, −1)`. -/
def ldTerms (n : ℕ) (T μ : PQ) (cu : PQ × AElt) : List (BElt × ℚ) :=
  [(ldTr n T μ cu.1 (yCoords n T cu.2.num), 1), (ldTr n T μ cu.1 (yConst n (zqOf cu.2.den)), -1)]

/-- `g₀ − v₀′` (`ratLd2`) on `powB` (`y⁰` only). -/
def ratB (n : ℕ) (q : PQ × PQ) : BElt := ⟨(List.range n).map fun k => if k = 0 then q.1 else 0, q.2⟩

/-- **M2-D18 (new; body S5's, for sign-off with B4). The remainder over ℚ**: `g − Σ_b blockVal b −
(g₀ − v₀′)` on `powB`, each block's value a trace over its factors (above). -/
def remBlocks (J : AlgInput) (blocks : List (PQ × List (PQ × AElt))) : BElt :=
  let n := J.C.n
  let T := (superF J.C).getD 0
  let start := bsub n (gFull J) (ratB n (ratLd2 J)) 1
  blocks.foldl (fun g b =>
    ((factorQ b.1).flatMap fun fe => b.2.flatMap fun cu => ldTerms n T fe.1 cu).foldl
      (fun g ta => bsub n g ta.1 ta.2) g) start

/-- **The remainder's common factor cancelled** (T11 at B4, fix 3): `g` the normalized gcd of the
denominator and the coordinates; when `g` is monic, nonconstant and divides each of them (checked by
`modByMonic`), every one is divided by it; otherwise `e` unchanged. Value-preserving (`eVal_bReduce`). -/
def bReduce (e : BElt) : BElt :=
  let g := e.c.foldl (fun g c => (CPolynomial.normXgcd g c).1) e.d
  if 0 < g.natDegree && g.monic && (e.d.modByMonic g == 0) && e.c.all (fun c => c.modByMonic g == 0) then
    ⟨e.c.map (·.divByMonic g), e.d.divByMonic g⟩
  else e

end Risch.AlgC.M2
