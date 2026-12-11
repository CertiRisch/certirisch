import Risch.AlgC.M4.P6.PlaceMainP
import Risch.AlgC.M1.FibreDefs
import Risch.AlgC.M4.P4.ResFin

/-!
# ADR 0062 P6-D3: `supportP`, the witnessed support on P (body; for sign-off with the fibre assembly)

`supportP F S inp N`: the fibres over the monic irreducible factors `π` of `hermP`'s `V` (`factorQ`), and the fibre at
infinity, every place witnessed by `placeP` (unramified and ramified alike, §2.27.26) at precision `≥ N`:
- **`deg π = 1`** (`π = x − a`): the monic irreducible factors `g` of `F(a, Y)` over `ℚ` with their multiplicities `e`
  (`factorQ`); a linear `g` has `μ = π`, `x(0) = z`, `y(0) = −g₀`, residue generator `x`; any other `g` has `μ = g`,
  `x(0) = a`, `y(0) = z`, residue generator `y` (`fibreQP`);
- **`deg π ≥ 2`**: the factors `g` of `F(α, Y)` over `ℚ(α) = NF P` (F2's `FactorDeliverable`), with milestone 1's
  residue data `resNF` (`fibreNFP`);
- **at infinity**: `fibreQP` on `C.atInf` over `π = t` (`F*(0, w) = F_n(1, w)`, separable, so every `e = 1`).

The uniformizer is `π(x)` when `e = 1` and `g(x, y)` (its coordinates) when `e ≥ 2`; the separators are the factors'
coordinates, as milestone 1's. Every input is computed from `f` (rule 9c); `F` and `S` are the factorization and
certificate services.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open CompPoly Risch Risch.GC Risch.NumField Risch.AlgC Risch.AlgC.F2 Risch.AlgC.M1
open Risch.AlgC (IrrCertSystem)

variable {W : Type} [Inhabited W]

/-- `F(a, Y)` over `ℚ`, `a ∈ ℚ`. -/
def fibAtQ (C : Curve ℚ) (a : ℚ) : PQ :=
  ((List.range (C.n + 1)).map fun i => pC ((Risch.GC.K.coefA C i).eval a) * pX ^ i).sum

/-- `F(α, Y)` over `ℚ(α) = NF P`. -/
def fibAtNF {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)] (C : Curve ℚ) : Poly (NF P) :=
  ((List.range (C.n + 1)).map fun i => CPolynomial.C (NF.ofCPoly (Risch.GC.K.coefA C i)) * CPolynomial.X ^ i).sum

/-- The uniformizer's coordinates: `π(x)` when `e = 1`, else the factor's. -/
def unifP (n e : ℕ) (π : PQ) (g : List PQ) : List PQ := if e = 1 then π :: List.replicate (n - 1) 0 else g

/-- **The place of a factor `(g, e)` of `F(a, Y)`** over `π = x − a`. -/
def placeQP (S : IrrCertSystem ℚ W) (C : Curve ℚ) (π : PQ) (N : ℕ) (ge : PQ × ℕ) : Risch.GC.K.PlaceWK ℚ W :=
  if ge.1.natDegree ≤ 1 then
    placeP S C π π pX (pC (-ge.1.coeff 0)) ge.2 N (unifP C.n ge.2 π (coordsQ C.n ge.1))
      ((List.range C.n).map fun i => if i = 0 then pX else 0)
  else
    placeP S C π ge.1 (pC (-π.coeff 0)) pX ge.2 N (unifP C.n ge.2 π (coordsQ C.n ge.1))
      ((List.range C.n).map fun i => if i = 1 then 1 else 0)

/-- **The fibre over `π = x − a`** (and, on `C.atInf` with `π = t`, the fibre at infinity). -/
def fibreQP (S : IrrCertSystem ℚ W) (C : Curve ℚ) (π : PQ) (N : ℕ) : Risch.GC.K.FibreWK ℚ W :=
  let gs := factorQ (fibAtQ C (-π.coeff 0))
  ⟨π, gs.map (placeQP S C π N), sepsOf (gs.map fun ge => coordsQ C.n ge.1)⟩

/-- **The place of a factor `(g, e)` of `F(α, Y)`** over `ℚ(α)`. -/
def placeNFP {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)] (S : IrrCertSystem ℚ W)
    (C : Curve ℚ) (π : PQ) (N : ℕ) (ge : Poly (NF P) × ℕ) : Risch.GC.K.PlaceWK ℚ W :=
  let r := resNF C.n π ge.1
  placeP S C π r.1 r.2.1 r.2.2.1 ge.2 N (unifP C.n ge.2 π (coordsNF C.n ge.1)) r.2.2.2

/-- **The fibre over `π` of degree `≥ 2`**: the factors of `F(α, Y)` over `ℚ(α)`. -/
def fibreNFP (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (C : Curve ℚ) (π : PQ) (N : ℕ) :
    Risch.GC.K.FibreWK ℚ W :=
  if h : 2 ≤ π.natDegree ∧ checkIrrZ π (zcertOf π) = true then
    haveI := fact_irreducible_of_checkIrrZ π h.1 (zcertOf π) h.2
    let P := nfParams π h.1
    let gs := (F P).factor (fibAtNF (P := P) C)
    ⟨π, gs.map (placeNFP S C π N), sepsOf (gs.map fun ge => coordsNF C.n ge.1)⟩
  else ⟨π, [], []⟩

/-- The fibre over a monic irreducible `π`. -/
def fibreP (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (C : Curve ℚ) (π : PQ) (N : ℕ) : Risch.GC.K.FibreWK ℚ W :=
  if π.natDegree ≤ 1 then fibreQP S C π N else fibreNFP F S C π N

/-- **P6-D3 `supportP`.** The fibres over the factors of `hermP`'s `V`, and at infinity, at precision `≥ N`. -/
def supportP (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (inp : AlgInput) (N : ℕ) : Risch.GC.K.WSuppK ℚ W :=
  let V := (Risch.AlgC.M4.P3.hermP inp.C (Risch.AlgC.M4.P4.gP inp)).r.d
  ⟨(factorQ V).map fun πe => fibreP F S inp.C πe.1 N, fibreQP S inp.C.atInf pX N⟩

end Risch.AlgC.M4.P6
