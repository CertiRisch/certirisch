import Risch.AlgC.M2.RB.Psi
import Risch.AlgC.M1.PrimeB
import Risch.G5.K.RedDefs
import Risch.GC.K.G3a

/-!
# ADR 0058 part B, B3: M2-D21–D24 (signed texts, Appendix A, verbatim)

`piProdK`, M2-D21 `HintK`, M2-D22 `SepRedK`, `clearExpK`, M2-D23 `precPK`, M2-D24 `boundNF` (since §11j in the
existence proofs only), §11j's M2-D24a `polysNF` and M2-D24b `checkNF` (the run's direct check).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.AlgC.M2

open CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.NumField

/-- `Π π` over a `K`-support. -/
def piProdK {K : Type} [Field K] [DecidableEq K] {W : Type} (s : Risch.GC.K.WSuppK K W) : Poly K :=
  (s.fins.map (·.π)).prod

/-- **M2-D21 (new; sweep: M1-S10's `hint` over `K`).** The witnesses are integral at the degree-1
prime `R`. -/
def HintK {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type}
    (R : Risch.GC.K.DegOnePrime K) (s : Risch.GC.K.WSuppK K W) : Prop :=
  ∀ fw ∈ s.fins, ∀ w ∈ fw.places, Risch.GC.K.polyIntK R w.μ = true ∧
    Risch.GC.K.polyIntK R w.α = true ∧ Risch.GC.K.polyIntK R (lget w.ys 0) = true

/-- **M2-D22 (new; sweep: M1-S10's `hsep`, amendment E item 6, over `K`).** Separated reduction at
`R` (through `σ`): `π`s integral, `Π π` reduces separably, each `π` divides `f` or reduces coprime
to `f̄`. -/
def SepRedK {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type}
    (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p])
    (s : Risch.GC.K.WSuppK K W) (f : Poly K) : Prop :=
  (∀ fw ∈ s.fins, Risch.GC.K.polyIntK R fw.π = true) ∧
  (Risch.G5.K.redPolyσ σ (CPolynomial.toPoly (piProdK s))).Separable ∧
  ∀ fw ∈ s.fins, CPolynomial.toPoly fw.π ∣ CPolynomial.toPoly f ∨
    IsCoprime (Risch.G5.K.redPolyσ σ (CPolynomial.toPoly fw.π))
      (Risch.G5.K.redPolyσ σ (CPolynomial.toPoly f))

/-- `clearExp` over `K`. -/
def clearExpK {K : Type} [Zero K] {W : Type} (fw : Risch.GC.K.FibreWK K W) (ds : List ℤ) : ℕ :=
  ((fw.places.zip ds).map fun wd => (((wd.1.e : ℤ) - 1 - wd.2) / (wd.1.e : ℤ)).toNat).foldl max 0

/-- **M2-D23 (new; sweep: M1-S11's precision `precP` over `K`, M1-D13p's text).** -/
def precPK {K : Type} [Field K] [DecidableEq K] {W : Type} (C : Curve K) (s : Risch.GC.K.WSuppK K W) (mD : Mults) :
    Bool :=
  ((s.fins.zip mD.fin).all fun fd =>
    (fd.1.places.zip fd.2).all fun wd =>
      decide (((clearExpK fd.1 fd.2 * wd.1.e : ℕ) : ℤ) + wd.2 < (wd.1.ys.length : ℤ) ∧
        clearExpK fd.1 fd.2 * wd.1.e + wd.1.e ≤ wd.1.ys.length)) &&
  s.inf.places.all fun w => decide (w.e * C.infExp * (C.n - 1) < w.ys.length)

/-- **M2-D24 (new).** The run's bound for `HintK`/`SepRedK` over `Kᵢ = NF P`: past every coordinate
of every listed coefficient and of `P`'s modulus (then `z` and the coefficients are integral at every
prime above `p`), and of the Bézout pairs of `Π π`, `(Π π)′` and of each `π`, `f` (`normXgcd` over
`NF P`). -/
def boundNF (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] {W : Type}
    (s : Risch.GC.K.WSuppK (NF P) W) (f : Poly (NF P)) : ℕ :=
  let crds : NF P → List ℚ := fun x => (List.range P.d).map fun k =>
    if h : k < P.d then x.coord ⟨k, h⟩ else 0
  let Pp := piProdK s
  let bz := CPolynomial.normXgcd Pp (CPolynomial.derivative Pp) 0
  let polys : List (Poly (NF P)) := [Pp, bz.2.1, bz.2.2] ++ (s.fins.flatMap fun fw =>
    let bz' := CPolynomial.normXgcd fw.π f 0
    [fw.π, bz'.2.1, bz'.2.2] ++ fw.places.flatMap fun w => [w.μ, w.α, lget w.ys 0])
  ratBound ((List.range P.d).map (fun k => P.lowerCoeffNat k) ++
    polys.flatMap fun a => (List.range (a.natDegree + 1)).flatMap fun k => crds (a.coeff k))

/-- **M2-D24a (new, §11j). The polynomials `HintK` and `SepRedK` read**: `Π π`, the Bézout pair of
`Π π, (Π π)′`, and per fibre `π`, its Bézout pair with `f`, and each place's `μ`, `α`, `y₀` (the list
`boundNF` reads, without `P`'s modulus). -/
def polysNF {K : Type} [Field K] [DecidableEq K] {W : Type} (s : Risch.GC.K.WSuppK K W) (f : Poly K) :
    List (Poly K) :=
  let Pp := piProdK s
  let bz := CPolynomial.normXgcd Pp (CPolynomial.derivative Pp) 0
  [Pp, bz.2.1, bz.2.2] ++ (s.fins.flatMap fun fw =>
    let bz' := CPolynomial.normXgcd fw.π f 0
    [fw.π, bz'.2.1, bz'.2.2] ++ fw.places.flatMap fun w => [w.μ, w.α, lget w.ys 0])

/-- **M2-D24b (new, §11j). The direct check at a degree-1 prime `R`**: every listed polynomial is
`R`-integral. Computed from the support and `f` at the candidate prime (rule 9c). -/
def checkNF {K : Type} [Field K] [DecidableEq K] {W : Type} (R : Risch.GC.K.DegOnePrime K)
    (s : Risch.GC.K.WSuppK K W) (f : Poly K) : Bool :=
  (polysNF s f).all (Risch.GC.K.polyIntK R)


end Risch.AlgC.M2
