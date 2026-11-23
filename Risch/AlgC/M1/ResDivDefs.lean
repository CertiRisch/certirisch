import Risch.AlgC.M1.DPlaceOver
import Risch.Fac.Defs

/-!
# ADR 0054 stage M1e: **M1-D22** `resDivOf`, the residue divisor (M1-S19's producer)

`resDivOf F inp = (m, s, mD)`, computed from `inp` (rule 9c):
- `D` is the denominator of `hermOf`'s remainder `r = (Σ cₖ yᵏ)/D` of the `y^{≥1}` part, and `t` its
  Bézout coefficient (`s·D + t·D′ = 1`), so `t(α) = D′(α)⁻¹` at a root `α` of `D`;
- the support `s` has `fibreOf F C π` over each irreducible factor `π` of `D` (`factorQ`) and the
  fibre at infinity `fibreInfOf C`;
- at a listed place `w` (`x = α_w + c tᵉ`, `y(0) = β_w`, in `ℚ[θ]/μ_w`), the residue of `r dx` is
  `e_w · gAt(α_w, β_w) · t(α_w)`, read as the constant coefficient `q_w` of its reduction mod `μ_w`
  (rational on `S₁`);
- `m` is the common denominator of the `q_w`, and `mD` is `m·q_w` at the finite places and `0` at
  infinity.
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.G5 Risch.GCInt

/-- `p(a)` in `ℚ[θ]/μ`, reduced: `Σᵢ pᵢ aⁱ mod μ`. -/
def evK (μ a p : PQ) : PQ :=
  nred μ ((List.range (p.natDegree + 1)).map fun i => pC (p.coeff i) * a ^ i).sum

/-- `gAt(α, β) = Σ_{k<n} cₖ(α) βᵏ` in `ℚ[θ]/μ`, reduced. -/
def gAtK (μ α β : PQ) (n : ℕ) (cs : List PQ) : PQ :=
  nred μ ((List.range n).map fun k => evK μ α (lget cs k) * β ^ k).sum

/-- The read residue at a listed place: `e · gAt(α, β) · t(α)` mod `μ`, its constant coefficient. -/
def resAt (n : ℕ) (hw : HermW) (w : PlaceW) : ℚ :=
  (nred w.μ (pC (w.e : ℚ) * gAtK w.μ w.α (w.ys.headD 0) n hw.r.c * evK w.μ w.α hw.t)).coeff 0

/-- The common denominator of a list of rationals. -/
def denLcmL (qs : List ℚ) : ℕ := qs.foldl (fun a q => Nat.lcm a q.den) 1

/-- **M1-D22. The residue divisor's support and multiplicities**, computed by the run from the
roots of `R(Z)` (rational on `S₁`), their common denominator `m`, and the places over the factors
of the remainder's denominator (P3). -/
def resDivOf (F : FactorDeliverable) (inp : AlgInput) : ℕ × WSupp × Mults :=
  let hw := hermOf inp.C (gOf inp)
  let s : WSupp := ⟨(factorQ hw.r.d).map fun pe => fibreOf F inp.C pe.1, fibreInfOf inp.C⟩
  let qs : List (List ℚ) := s.fins.map fun fw => fw.places.map (resAt inp.C.n hw)
  let m := denLcmL qs.flatten
  (m, s, ⟨qs.map (·.map fun q : ℚ => (q * (m : ℚ)).num), s.inf.places.map fun _ => 0⟩)

end Risch.AlgC.M1
