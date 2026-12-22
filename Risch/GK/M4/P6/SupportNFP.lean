import Risch.GK.M4.P6.SupportP
import Risch.GK.Defs

/-!
# ADR 0065 GK group 3 (over a constant field `K`): M4's fibre over a `π` of degree `≥ 2`

Ported from `Risch/AlgC/M4/P6/SupportP.lean` (`fibAtNF`, `placeNFP`, `fibreNFP`, `fibreP`) and the residue data of
`Risch/AlgC/M1/FibreDefs.lean` (`coordsNF`, `resNF`) (ADR 0065 §28.49–§28.52, route R), over a constant field `K`
with `ClassCBase K` (D-K1 as amended, amendment A). The ℚ files are unchanged.

Where the ℚ code works over `ℚ(α) = NF (nfParams π)`, this code works over the checked presentation
`K[x]/(π) = NF (presField w)`, `w = ClassCBase.pres π` (`presOf π`; S-K6): `θ = ofCPoly w.θ` is the residue of `x`,
`ιOf w : K → NF M` the inclusion, and an element of `NF M` is read back over `K` (in the basis `θⁱ`) with `backOf`
(`backPoly`), so every polynomial a place carries is exact over `K`.

**The residue data of a factor `g` of `F(θ, Y)` over `NF M`** (`resNF`). A linear `g` keeps `μ = π`, `x(0) = x`,
`y(0) = −g₀` read back over `K`. Otherwise the residue field `NF M[Y]/(g)` is presented, through the `NF M` instance of
`ClassCBase`, as `NF M₂` (`w₂ = ClassCBase.pres g`, checked by `checkPres g w₂`); its generator `γ` is primitive over
`K` (it generates `NF M₂` over `ℚ`), so `μ` is the factor over `K` (`F : FactorSystem K`) of `M₂` that vanishes at
`γ`, and `A`, `B` (the residues of `x` and `y`) are the images of `ι₂(θ)` and `θ₂` in `K[z]/(μ)` (their `ℚ`-coordinates
over `γ`, reduced mod `μ`); the residue generator `rg` gives `γ` over `K[x]` in powers of `y` (two read-backs). The
ℚ code's route (the shift and norm over ℚ, F2's `findShift`/`normQ`, and `alphaIn` over `ℚ(θ)`) has no counterpart
here: its norm goes down to `ℚ`, not to `K`. When a check fails the producer refuses as the ℚ code does (an empty
fibre, or the data `(π, x, 0, [])`).
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.M4.P6

open CompPoly Risch Risch.GC Risch.NumField Risch.AlgCK
open Risch.AlgC (IrrCertSystem FactorSystem FactorDeliverable)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K]
variable {W : Type} [Inhabited W]

/-- `p(θ) = Σₖ ι(pₖ)·θᵏ` in the residue field `NF M` of a presentation `w`. -/
def evθ (w : PresW) (p : Poly K) : NF (presField w) :=
  ((List.range (p.natDegree + 1)).map fun k => ιOf w (p.coeff k) * (NF.ofCPoly w.θ) ^ k).sum

/-- `F(θ, Y)` over `K[x]/(π) = NF M`. -/
def fibAtNF (w : PresW) (C : Curve K) : Poly (NF (presField w)) :=
  ((List.range (C.n + 1)).map fun i => CPolynomial.C (evθ w (Risch.GC.K.coefA C i)) * CPolynomial.X ^ i).sum

/-- An element of `NF M` read back over `K`: `Σᵢ cᵢ xⁱ`, `c = backOf m w y` (`m = deg π`). -/
def backPoly (m : ℕ) (w : PresW) (y : NF (presField w)) : Poly K :=
  ((List.range m).map fun i => pCK ((backOf m w y).getD i 0) * pXK ^ i).sum

/-- A polynomial in `Y` over `NF M` as coordinates over `K[x]` in the power basis (length `n`). -/
def coordsNF (n m : ℕ) (w : PresW) (g : Poly (NF (presField w))) : List (Poly K) :=
  (List.range n).map fun k => backPoly m w (g.coeff k)

/-- A polynomial over `ℚ` as one over `K`. -/
def castQ (p : PQ) : Poly K :=
  ((List.range (p.natDegree + 1)).map fun i => pCK ((p.coeff i : ℚ) : K) * pXK ^ i).sum

/-- `q(γ)` in `NF M₂`, through `K → NF M → NF M₂`. -/
def evE (w w₂ : PresW) [Fact (Irreducible (presField w).poly)] (q : Poly K) : NF (presField w₂) :=
  ((List.range (q.natDegree + 1)).map fun k => ιOf w₂ (ιOf w (q.coeff k)) * NF.gen ^ k).sum

/-- **The residue data of a factor `g` over `NF M`** (`deg π ≥ 2`): `(μ, A, B, rg)`, with `K[z]/(μ)` the residue
field, `x(0) = A(z)`, `y(0) = B(z)`, and `rg` the coordinates of an element of value `z`. -/
def resNF (F : FactorSystem K) (n : ℕ) (π : Poly K) (w : PresW) [Fact (Irreducible (presField w).poly)]
    (g : Poly (NF (presField w))) : Poly K × Poly K × Poly K × List (Poly K) :=
  if g.natDegree ≤ 1 then
    (π, pXK, backPoly π.natDegree w (-(g.coeff 0)), (List.range n).map fun i => if i = 0 then pXK else 0)
  else
    let w₂ := ClassCBase.pres (K₀ := NF (presField w)) g
    if checkPres g w₂ then
      match (F.factor (castQ w₂.M)).find? (fun qe => evE w w₂ qe.1 == 0) with
      | none => (π, pXK, 0, [])
      | some qe =>
        let μ := qe.1
        let c := backOf g.natDegree w₂ (NF.gen : NF (presField w₂))
        (μ, Risch.GC.nred μ (castQ (ιOf w₂ (NF.ofCPoly w.θ : NF (presField w))).toCPoly),
          Risch.GC.nred μ (castQ w₂.θ), (List.range n).map fun i => backPoly π.natDegree w (c.getD i 0))
    else (π, pXK, 0, [])

/-- **The place of a factor `(g, e)` of `F(θ, Y)`** over `NF M`. -/
def placeNFP (F : FactorSystem K) (S : IrrCertSystem K W) (C : Curve K) (π : Poly K) (w : PresW)
    [Fact (Irreducible (presField w).poly)] (N : ℕ) (ge : Poly (NF (presField w)) × ℕ) : Risch.GC.K.PlaceWK K W :=
  let r := resNF F C.n π w ge.1
  Risch.AlgC.M4.P6.placeP S C π r.1 r.2.1 r.2.2.1 ge.2 N (unifP C.n ge.2 π (coordsNF C.n π.natDegree w ge.1)) r.2.2.2

/-- **The fibre over `π` of degree `≥ 2`**: the factors of `F(θ, Y)` over `K[x]/(π) = NF M` (`FD`), when the
presentation `ClassCBase.pres π` passes `checkPres` (`presOf π ≠ none`); else an empty fibre. -/
def fibreNFP (F : FactorSystem K) (FD : FactorDeliverable) (S : IrrCertSystem K W) (C : Curve K) (π : Poly K)
    (N : ℕ) : Risch.GC.K.FibreWK K W :=
  if h : checkPres π (ClassCBase.pres π) = true then
    haveI := (checkPres_sound π _ h).1
    let w := ClassCBase.pres π
    let gs := (FD (presField w)).factor (fibAtNF w C)
    ⟨π, gs.map (placeNFP F S C π w N), Risch.GK.M1.sepsOf (gs.map fun ge => coordsNF C.n π.natDegree w ge.1)⟩
  else ⟨π, [], []⟩

/-- The fibre over a monic irreducible `π`. -/
def fibreP (F : FactorSystem K) (FD : FactorDeliverable) (S : IrrCertSystem K W) (C : Curve K) (π : Poly K) (N : ℕ) :
    Risch.GC.K.FibreWK K W :=
  if π.natDegree ≤ 1 then fibreQP F S C π N else fibreNFP F FD S C π N

/-- `fibreNFP` reads the presentation `presOf π`. -/
lemma fibreNFP_presOf (F : FactorSystem K) (FD : FactorDeliverable) (S : IrrCertSystem K W) (C : Curve K)
    (π : Poly K) (N : ℕ) (h : presOf π = none) : fibreNFP F FD S C π N = ⟨π, [], []⟩ := by
  unfold presOf at h
  unfold fibreNFP
  split_ifs at h ⊢ with h1
  · simp [h1] at h
  · rfl

end Risch.GK.M4.P6
