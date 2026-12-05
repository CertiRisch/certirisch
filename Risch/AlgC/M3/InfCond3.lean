import Risch.AlgC.M3.RiemInf3

/-!
# ADR 0060 stage S5a: the conditions at a place at infinity (§11q; signed off 2026-12-05, §11r)

**Cyclic-specific.** At a place `w` at infinity of `yⁿ = f` (`g = gcd(n, d)`, `e = n/g`, `β = d/g`) the
condition `ord_w b ≥ c − M` on `b = Σ_k b_k yᵏ` (weights `e·deg b_k + β·k ≤ M`) is imposed piece by piece
(`pieceK`, `ordK3_inr_ge_of_pieces`): the `r`-th piece's auxiliary series `t^{A_r − β·m − l}·W(t)^m`
(`k = r + e·m`) on `Wᵍ = rev f(t)` at `(0, θ_w)` vanishes to order `costK e β M c r`. `θ_w = ys[r']ᵉ·cinv^{r'}
mod μ` is read from the checked place witness. Generic over the coefficient field (`K`, `𝔽_p`).
-/

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.G5 Risch.AlgC Risch.AlgC.M1

section Generic

variable {k : Type} [Field k] [DecidableEq k]

/-- Truncated product of series over `k[z]/(μ)`. -/
def kMul (c : ℕ) (μ : Poly k) (a b : List (Poly k)) : List (Poly k) :=
  (List.range c).map fun i =>
    (((List.range (i + 1)).map fun j => a.getD j 0 * b.getD (i - j) 0).sum).modByMonic μ

/-- `aʲ` truncated to `c` terms. -/
def kPow (c : ℕ) (μ : Poly k) (a : List (Poly k)) : ℕ → List (Poly k)
  | 0 => (List.range c).map fun i => if i = 0 then (1 : Poly k).modByMonic μ else 0
  | j + 1 => kMul c μ (kPow c μ a j) a

/-- `(g·θ^{g−1})⁻¹` mod `μ`. -/
def kInv (g : ℕ) (μ θ : Poly k) : Poly k :=
  (CPolynomial.normXgcd (CPolynomial.C (g : k) * θ ^ (g - 1)) μ 0).2.1.modByMonic μ

/-- One Newton step for `Wᵍ = G(t)`. -/
def kStep (g : ℕ) (μ θ : Poly k) (G : ℕ → k) (Y : List (Poly k)) (i : ℕ) : List (Poly k) :=
  if i = 0 then [θ.modByMonic μ] else
    Y ++ [(kInv g μ θ * (CPolynomial.C (G i) - (kPow (i + 1) μ Y g).getD i 0)).modByMonic μ]

/-- **The auxiliary branch** `W(t)` with `Wᵍ = rev f(t)`, `W(0) = θ`, to `c` terms, over `k[z]/(μ)`. -/
def auxBranch (g c : ℕ) (μ : Poly k) (f : Poly k) (θ : Poly k) : List (Poly k) :=
  (List.range c).foldl (kStep g μ θ fun i => f.coeff (f.natDegree - i) * if i ≤ f.natDegree then 1 else 0) []

/-- `θ_w = ys[r']ᵉ · cinv^{r'} mod μ` (the value of `u = yᵉ/x^β` at the place). -/
def thetaW (e r' : ℕ) (μ cinv : Poly k) (ys : List (Poly k)) : Poly k :=
  (lget ys r' ^ e * cinv ^ r').modByMonic μ

/-- The infinity data of `yⁿ = f`: `(g, e, β, r')`, `E = ⌈d/n⌉`. -/
def infArith (n d : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let g := Nat.gcd n d
  let E := (d + n - 1) / n
  (g, n / g, d / g, (n * E - d) / g)

/-- **The rows at one place at infinity**, as the values on the monomial `xˡyᵏ`: for each piece
`r < e`, the `θ`-coordinates of the first `costK e β M c r` coefficients of the `r`-th piece's
auxiliary series `t^{A_r − β·m − l}·W(t)^m` (`k = r + e·m`, `A_r = ⌊(M − β·r)/e⌋`), and zeros on the
other pieces. `c = 0` gives no rows. -/
def condInfMono (n d M c : ℕ) (f μ θ : Poly k) (kk l : ℕ) : List k :=
  let (g, e, β, _) := infArith n d
  let T := (List.range e).foldl (fun a r => max a (costK e β M c r)) 0
  let Wser := auxBranch g T μ f θ
  (List.range e).flatMap fun r =>
    let cr := costK e β M c r
    let ser : List (Poly k) :=
      if kk % e = r then
        kMul cr μ ((List.range cr).map fun i => if i = (M - β * r) / e - β * (kk / e) - l then 1 else 0)
          (kPow cr μ Wser (kk / e))
      else (List.range cr).map fun _ => 0
    (List.range cr).flatMap fun i => resCoords μ (ser.getD i 0)

/-- The least multiplicity at infinity (`0` with no places). -/
def minInf (m : List ℤ) : ℤ := m.foldl min (m.getD 0 0)

/-- The largest multiplicity at infinity. -/
def maxInf (m : List ℤ) : ℤ := m.foldl max (m.getD 0 0)

end Generic


end Risch.AlgC.M3
