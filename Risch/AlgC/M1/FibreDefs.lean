import Risch.AlgC.M1.P3
import Risch.AlgC.F2.Deliver
import Risch.Rational.SubresPRS

/-!
# ADR 0054 stage M1c: the fibre producer over a finite `π` (M1-D8)

`fibreOf F C π` for `C : yⁿ = T` (`superM1`) and a monic irreducible `π`:
* **`π ∣ T`** (ramified): one totally ramified place, in closed form (`ramW`): `μ = π`, `x = z + c·tⁿ`
  with `c = T′(z)ⁿ⁻¹`, `y = t·S(t)`, `Sⁿ = T(z + c tⁿ)/tⁿ`, `S(0) = T′(z)`.
* **`π ∤ T`** (unramified): the monic irreducible factors `gᵢ` of `Yⁿ − T(α)` over `ℚ(α) = ℚ[x]/(π)`
  (F1's `factorQ` when `deg π = 1`; the deliverable `F` of F2 when `deg π ≥ 2`), one place each
  (`unramW`), with residue field `ℚ(θ)`: `θ = α` for a linear factor, `θ = β` (a root of `gᵢ`) when
  `deg π = 1`, else the primitive element `θ = β + sα` of F2's norm and shift (`resNF`); the
  separators are the factors themselves.
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.NumField Risch.AlgC Risch.AlgC.F2 Risch.G5

/-- `a⁻¹` mod `μ` (`0` when not invertible). -/
def invModP (μ a : PQ) : PQ :=
  let r := CPolynomial.normXgcd (a % μ) μ
  if r.1 == 1 then r.2.1 % μ else 0

/-- `[tᵏ]` of `(Σ sᵢ tⁱ)ⁿ` mod `μ` (products truncated at `K + 1`). -/
def powK (μ : PQ) (s : List PQ) (n K : ℕ) : PQ :=
  lget ((List.range n).foldl (fun p _ => smul' μ (K + 1) p s) [1]) K

/-- The first `K` coefficients of `S` with `Sⁿ = G`, `S(0) = s0`, over `ℚ[z]/(μ)`. -/
def rootSer (μ : PQ) (n : ℕ) (s0 : PQ) (G : ℕ → PQ) : ℕ → List PQ
  | 0 => []
  | K + 1 =>
    let s := rootSer μ n s0 G K
    s ++ [if K = 0 then s0 % μ else nred μ ((G K - powK μ s n K) * invModP μ (pC (n : ℚ) * s0 ^ (n - 1)))]

/-- `T(A + c·tᵉ)` as a series mod `μ`, truncated at `L`. -/
def taylorT (μ T A c : PQ) (e L : ℕ) : List PQ :=
  sevalQ μ L T ((List.range L).map fun k => (if k = 0 then A else 0) + (if k = e then c else 0))

/-- The precision of the finite places' witnesses. -/
def finN : ℕ := 2

/-- **An unramified place**: residue field `ℚ[z]/(μ)`, `x = A + t`, `y(0) = B`, residue generator
with coordinates `rg`, uniformizer `π(x)`. -/
abbrev unramW (C : Curve) (T π μ A B : PQ) (rg : List PQ) (N : ℕ := finN) : PlaceW :=
  let S := rootSer μ C.n B (lget (taylorT μ T A 1 1 (N + 2))) (N + 1)
  { πIrr := default, μ := μ, μIrr := default, α := A % μ, e := 1, c := 1, cinv := 1,
    ys := S.take N, M := N, z0 := lget S N, dinv := invModP μ (pC (C.n : ℚ) * B ^ (C.n - 1)),
    unif := π :: List.replicate (C.n - 1) 0, resgen := rg,
    πZ := some (zcertOf π), μZ := some (zcertOf μ) }

/-- **The ramified place over `π ∣ T`**: `μ = π`, `x = z + c tⁿ` (`c = T′(z)ⁿ⁻¹`), `y = t·S(t)`,
`S(0) = T′(z)`; uniformizer `y`, residue generator `x`. -/
abbrev ramW (C : Curve) (T π : PQ) (N : ℕ := finN) : PlaceW :=
  let n := C.n
  let d := CPolynomial.derivative T % π
  let c := d ^ (n - 1) % π
  let H := taylorT π T pX c n (N + 2 * n + 2)
  let ys := 0 :: rootSer π n d (fun k => lget H (k + n)) (N + 1)
  { πIrr := default, μ := π, μIrr := default, α := pX, e := n, c := c, cinv := invModP π c,
    ys := ys.take N, M := N + n - 1, z0 := lget ys N, dinv := invModP π (pC (n : ℚ) * d ^ (n - 1)),
    unif := (List.range n).map fun i => if i = 1 then 1 else 0, resgen := [pX],
    πZ := some (zcertOf π), μZ := some (zcertOf π) }

/-- A polynomial in `Y` over `ℚ(α)` as coordinates over `ℚ[x]` in the power basis (length `n`). -/
def coordsNF {P : CompPoly.Extension.ExtensionParams ℚ} (n : ℕ) (g : Poly (NF P)) : List PQ :=
  (List.range n).map fun k => (g.coeff k).toCPoly

/-- A polynomial in `Y` over `ℚ` as coordinates (length `n`). -/
def coordsQ (n : ℕ) (g : PQ) : List PQ := (List.range n).map fun k => pC (g.coeff k)

/-- `Yⁿ − T(α)` over `ℚ(α) = NF P`. -/
def kummerNF {P : CompPoly.Extension.ExtensionParams ℚ} (n : ℕ) (T : PQ) : Poly (NF P) :=
  CPolynomial.X ^ n - CPolynomial.C (NF.ofCPoly T)

/-- `α ∈ ℚ(θ)` by the gcd route: the root of `gcd(π(X), g^X(θ − sX))` over `ℚ(θ) = NF Pμ`, where `g^X` has the
coefficient polynomials `cs` (`g`'s coefficients as polynomials in `α`). -/
def alphaGcd (Pμ : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible Pμ.poly)] (π : PQ) (s : ℕ)
    (cs : List PQ) : NF Pμ :=
  let θ : NF Pμ := NF.gen
  let X : Poly (NF Pμ) := CPolynomial.X
  let G : Poly (NF Pμ) := ((List.range cs.length).map fun k =>
    liftQ (P := Pμ) (lget cs k) * (CPolynomial.C θ - CPolynomial.C (NF.ofRat (s : ℚ)) * X) ^ k).sum
  Neg.neg ((CPolynomial.normXgcd (liftQ (P := Pμ) π) G).1.coeff 0)

/-- `X ↦ g^X(z − sX)` with coefficients in `ℚ[z]`: `Σₖ csₖ(X)·(z − sX)ᵏ`, as a list over `X`-degrees (G3). -/
def hzList (s : ℕ) (cs : List PQ) : List PQ :=
  let mulL (a b : List PQ) : List PQ := (List.range (a.length + b.length - 1)).map fun i =>
    ((List.range (i + 1)).map fun j => lget a j * lget b (i - j)).sum
  let zX : List PQ := [pX, pC (-(s : ℚ))]
  (List.range cs.length).foldl (fun acc k =>
    let ck : List PQ := (List.range ((lget cs k).natDegree + 1)).map fun i => pC ((lget cs k).coeff i)
    let term := mulL ck ((List.range k).foldl (fun p _ => mulL p zX) [1])
    (List.range (max acc.length term.length)).map fun i => lget acc i + lget term i) []

/-- **G3's candidate** for `α ∈ ℚ(θ) = NF Pμ`: from the first subresultant `S₁ = S₁,₁·X + S₁,₀` of `π(X)` and
`g^X(z − sX)` over `ℚ[z]` (the unverified `Risch.Run.subresPRS`), `A = −S₁,₀/S₁,₁`; returned only if
`π(A) = 0` and `g^X(θ − sA) = 0` in `ℚ(θ)` (ADR 0065 amendment D, G3). -/
def alphaCand (Pμ : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible Pμ.poly)] (π : PQ) (s : ℕ)
    (cs : List PQ) : Option (NF Pμ) :=
  let θ : NF Pμ := NF.gen
  let X : Poly (NF Pμ) := CPolynomial.X
  let G : Poly (NF Pμ) := ((List.range cs.length).map fun k =>
    liftQ (P := Pμ) (lget cs k) * (CPolynomial.C θ - CPolynomial.C (NF.ofRat (s : ℚ)) * X) ^ k).sum
  let πx : List PQ := (List.range (π.natDegree + 1)).map fun i => pC (π.coeff i)
  match (Risch.Run.subresPRS πx (Risch.Run.tTrim (hzList s cs))).find? (fun r => r.length == 2) with
  | none => none
  | some S1 =>
    let A : NF Pμ := -(NF.ofCPoly (lget S1 0)) * (NF.ofCPoly (lget S1 1))⁻¹
    if (liftQ (P := Pμ) π).eval A == 0 && G.eval A == 0 then some A else none

/-- `α ∈ ℚ(θ)`: G3's checked candidate when there is one, else the gcd route (`alphaGcd`). -/
def alphaIn (Pμ : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible Pμ.poly)] (π : PQ) (s : ℕ)
    (cs : List PQ) : NF Pμ :=
  match alphaCand Pμ π s cs with
  | some A => A
  | none => alphaGcd Pμ π s cs

/-- The residue data in `ℚ(θ) = NF Pμ`: `(A, B)` with `α = A(θ)`, `y(0) = B(θ) = θ − s·A(θ)`. -/
def resAB (Pμ : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible Pμ.poly)] (π : PQ) (s : ℕ)
    (cs : List PQ) : PQ × PQ :=
  let A := alphaIn Pμ π s cs
  (A.toCPoly, ((NF.gen : NF Pμ) - NF.ofRat (s : ℚ) * A).toCPoly)

/-- **The residue data of a factor `g` over `NF P` (`deg π ≥ 2`)**: `(μ, A, B, rg)`, with
`ℚ(θ) = ℚ[z]/(μ)`, `α = A(θ)`, `y(0) = B(θ)`, and `rg` the coordinates of an element of value `θ`.
A linear factor keeps `θ = α`; otherwise `θ = β + sα` (F2's shift `s`, `μ = Norm(g(z − sα))`), and
`A` is the root of `gcd(π(X), g^X(θ − sX))` over `ℚ(θ)` (`alphaIn`). -/
def resNF (n : ℕ) (π : PQ) {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)]
    (g : Poly (NF P)) : PQ × PQ × PQ × List PQ :=
  if g.natDegree ≤ 1 then
    (π, pX, (-(g.coeff 0)).toCPoly, (List.range n).map fun i => if i = 0 then pX else 0)
  else
    let s := findShift g (shiftBound g)
    let μ := normQ (shiftNF (s : ℚ) g)
    if h : 2 ≤ μ.natDegree ∧ checkIrrZ μ (zcertOf μ) = true then
      haveI := fact_irreducible_of_checkIrrZ μ h.1 (zcertOf μ) h.2
      let AB := resAB (nfParams μ h.1) π s ((List.range (g.natDegree + 1)).map fun k => (g.coeff k).toCPoly)
      (μ, AB.1, AB.2, (List.range n).map fun i => if i = 0 then pC (s : ℚ) * pX else if i = 1 then 1 else 0)
    else (π, pX, 0, [])

/-- The separators, in `checkFibre`'s pair order (`i < j`, lexicographic): the coordinates of the
`i`-th factor. -/
def sepsOf (cs : List (List PQ)) : List (List PQ) :=
  let r := cs.length
  ((List.range r).flatMap fun i => ((List.range r).filter (i < ·)).map fun j => (i, j)).map
    fun ij => cs.getD ij.1 []

/-- **The unramified fibre, `deg π = 1`** (`π = x − a`): the factors of `Yⁿ − T(a)` over `ℚ`. -/
def fibreQ (C : Curve) (T π : PQ) (N : ℕ := finN) : FibreW :=
  let a := -π.coeff 0
  let gs := (factorQ (pX ^ C.n - pC (T.eval a))).map (·.1)
  let w (g : PQ) : PlaceW :=
    if g.natDegree ≤ 1 then unramW C T π π pX (pC (-g.coeff 0)) ((List.range C.n).map fun i => if i = 0 then pX else 0) N
    else unramW C T π g (pC a) pX ((List.range C.n).map fun i => if i = 1 then 1 else 0) N
  ⟨π, gs.map w, sepsOf (gs.map (coordsQ C.n))⟩

/-- **The unramified fibre, `deg π ≥ 2`**: the factors of `Yⁿ − T(α)` over `ℚ(α)` from `F`. -/
def fibreNF (F : FactorDeliverable) (C : Curve) (T π : PQ) (N : ℕ := finN) : FibreW :=
  if h : 2 ≤ π.natDegree ∧ checkIrrZ π (zcertOf π) = true then
    haveI := fact_irreducible_of_checkIrrZ π h.1 (zcertOf π) h.2
    let P := nfParams π h.1
    let gs := ((F P).factor (kummerNF (P := P) C.n T)).map (·.1)
    let w (g : Poly (NF P)) : PlaceW :=
      let r := resNF C.n π g
      unramW C T π r.1 r.2.1 r.2.2.1 r.2.2.2 N
    ⟨π, gs.map w, sepsOf (gs.map (coordsNF C.n))⟩
  else ⟨π, [], []⟩

/-- **M1-D8ᴺ. The fibre over `π` at precision `N`** (a computable producer; amendment D). Over `π ∣ T` one totally ramified place
(Stichtenoth Prop. 3.7.3(b) over `ℚ̄`, descended); over `π` coprime to `T` the irreducible factors
of `Yⁿ − T(α)` over `ℚ(α) = ℚ[x]/(π)`, from F2 (`F : FactorDeliverable`, ADR 0052 B-D3). -/
def fibreOfN (F : FactorDeliverable) (C : Curve) (π : PQ) (N : ℕ) : FibreW :=
  match superF C with
  | some T =>
    if T % π == 0 then ⟨π, [ramW C T π N], []⟩
    else if π.natDegree ≤ 1 then fibreQ C T π N else fibreNF F C T π N
  | none => ⟨π, [], []⟩

/-- **M1-D8. The fibre over `π`** at the default precision `finN = 2` (amendment D: `fibreOfN`). -/
def fibreOf (F : FactorDeliverable) (C : Curve) (π : PQ) : FibreW := fibreOfN F C π finN

/-- **Amendment D.** `fibreOf` is `fibreOfN` at precision `2`. -/
theorem fibreOf_eq (F : FactorDeliverable) (C : Curve) (π : PQ) : fibreOf F C π = fibreOfN F C π 2 := rfl

/-- **Amendment D (`fibreOfN_π`).** The fibre at any precision is over the given `π`. -/
theorem fibreOfN_π (F : FactorDeliverable) (C : Curve) (π : PQ) (N : ℕ) : (fibreOfN F C π N).π = π := by
  unfold fibreOfN fibreQ fibreNF
  split
  · split_ifs <;> rfl
  · rfl

/-- **M1-S5's pin (amendment B).** The fibre is over the given `π`. -/
theorem fibreOf_π (F : FactorDeliverable) (C : Curve) (π : PQ) : (fibreOf F C π).π = π :=
  fibreOfN_π F C π finN

end Risch.AlgC.M1
