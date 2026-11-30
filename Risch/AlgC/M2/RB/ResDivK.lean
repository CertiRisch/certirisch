import Risch.AlgC.M2.RB.ChainK
import Risch.AlgC.M2.RB.Psi
import Risch.AlgC.M2.BCData
import Risch.AlgC.M1.ResDivDefs
import Risch.AlgC.M1.P2
import Risch.GC.K.Fibre

/-!
# ADR 0058 part B, B3: M2-D9 `resDivNF`, the per-factor divisors over `Kᵢ` (body)

**The design (for the lead's sign-off with the stage).** `resDivNF` base-changes milestone 1's ℚ
support (`resDivOf`'s: the fibres of the `y^{≥1}` part's Hermite remainder denominator, M1-D22) to
`Kᵢ = NF P`, `P = resField inp i`:

* each ℚ-place witness `w` (residue field `ℚ[θ]/(μ)`) gives one `Kᵢ`-place per monic factor `μₖ` of
  `μ` over `Kᵢ` (F2's `F P`), with the same `α`, `e`, `ys`, … (`bcW`; part A's `PlaceWK.bcAt`);
* the `Kᵢ`-fibres are the monic factors `πⱼ` of `π` over `Kᵢ`; a place goes to the `πⱼ` with
  `πⱼ(α) ≡ 0 mod μₖ`;
* separators: between places over different ℚ-places, the ℚ separator (mapped); between two places
  over the same ℚ-place, `μₖ(rg)` (`rg` the residue generator), in the power basis;
* at a `Kᵢ`-place `(w, μₖ)` the residue polynomial `r_w` (milestone 1's `resAt` before its constant
  coefficient: `e·G(α, y₀)·t(α)` mod `μ`) gives `a = Tr_{Kᵢ[θ]/(μₖ)}(r_w)/deg μₖ ∈ Kᵢ` (`trK`, from
  the power sums of `μₖ`'s roots, `psGen`); `m` is the common denominator of the coordinates
  `coord_k(a)`, `k < deg Rᵢ`, and the `k`-th multiplicities are `m·coord_k(a)` (`0` at infinity).

No relative extensions: F2 factors ℚ-polynomials over `NF P` (T13 does not arise). The witness type
is `Unit` (`resDivNFU`, computable); `resDivNF` at a general `W` fills the witness fields by choice.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.NumField

section Defs

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- The base-changed place witness at the factor `μₖ` over the fibre factor `πⱼ` (part A's
`PlaceWK.bcAt` with unit witnesses). -/
def bcW (w : PlaceW) (μk πj : Poly K) : Risch.GC.K.PlaceWK K Unit where
  πIrr := ()
  μ := μk
  μIrr := ()
  α := mapP w.α
  e := w.e
  c := mapP w.c
  cinv := mapP w.cinv
  ys := w.ys.map mapP
  M := w.M
  z0 := mapP w.z0
  dinv := mapP w.dinv
  unif := w.unif.map mapP
  resgen := w.resgen.map mapP

/-- The monic factors of `g` (F2). -/
def factorsK (Fs : FactorSystem K) (g : Poly K) : List (Poly K) := (Fs.factor g).map (·.1)

/-- `πⱼ(α) ≡ 0 mod μₖ`. -/
def rootTest (μk πj α : Poly K) : Bool := nred μk (sevalQ μk 1 πj [α]).head! == 0

/-- The fibre factor of a place factor. -/
def pickPi (πs : List (Poly K)) (μk α : Poly K) : Poly K := (πs.find? (rootTest μk · α)).getD 0

/-- The `Kᵢ`-places over one ℚ-fibre, with their ℚ-place index and factor:
`(ℚ-place index, πⱼ, μₖ, witness)`. -/
def placesK (Fs : FactorSystem K) (fw : FibreW) : List (ℕ × Poly K × Poly K × Risch.GC.K.PlaceWK K Unit) :=
  let πs := factorsK Fs (mapP fw.π)
  (List.range fw.places.length).flatMap fun ia =>
    let w := fw.places.getD ia default
    (factorsK Fs (mapP w.μ)).map fun μk =>
      let πj := pickPi πs μk (mapP w.α)
      (ia, πj, μk, bcW w μk πj)

/-- Coordinates of `g(rg)` in the power basis (Horner with `prodCoords`). -/
def polyAtCoords (n : ℕ) (mc : MaxCert K) (g : Poly K) (rg : List (Poly K)) : List (Poly K) :=
  (List.range (g.natDegree + 1)).reverse.foldl (fun acc t =>
    ladd (prodCoords n mc acc rg) (lscale (CPolynomial.C (g.coeff t)) mc.one))
    ((List.range n).map fun _ => 0)

/-- The separator for the pair `(a, b)` of a `Kᵢ`-fibre's places. -/
def sepK (n : ℕ) (mc : MaxCert K) (fw : FibreW)
    (pl : List (ℕ × Poly K × Poly K × Risch.GC.K.PlaceWK K Unit)) (ab : ℕ × ℕ) : List (Poly K) :=
  let A := pl.getD ab.1 (0, 0, 0, default)
  let Bq := pl.getD ab.2 (0, 0, 0, default)
  if A.1 = Bq.1 then
    polyAtCoords n mc A.2.2.1 ((fw.places.getD A.1 default).resgen.map mapP)
  else
    (fw.sep.getD ((Risch.GC.K.fibrePairs fw.places.length).idxOf (A.1, Bq.1)) []).map mapP

/-- The `Kᵢ`-fibres over one ℚ-fibre. -/
def fibresK (Fs : FactorSystem K) (n : ℕ) (mc : MaxCert K) (fw : FibreW) :
    List (Risch.GC.K.FibreWK K Unit × List (ℕ × Poly K × Poly K × Risch.GC.K.PlaceWK K Unit)) :=
  (factorsK Fs (mapP fw.π)).map fun πj =>
    let pl := (placesK Fs fw).filter fun t => t.2.1 == πj
    (⟨πj, pl.map (·.2.2.2), (Risch.GC.K.fibrePairs pl.length).map (sepK n mc fw pl)⟩, pl)

/-- The infinite fibre, base-changed. -/
def fibreInfK (Fs : FactorSystem K) (fw : FibreW) : Risch.GC.K.FibreWK K Unit :=
  ⟨Risch.GC.pXK, (List.range fw.places.length).flatMap (fun ia =>
    let w := fw.places.getD ia default
    (factorsK Fs (mapP w.μ)).map fun μk => bcW w μk Risch.GC.pXK), fw.sep.map (·.map mapP)⟩

/-- The power sums of the roots of a monic `μ` of degree `d`, `p₀, …, p_{d−1}`. -/
def powSumsK [Inhabited K] (μ : Poly K) : Array K :=
  psGen (fun q : ℚ => (q : K)) ((List.range (μ.natDegree + 1)).map fun k => μ.coeff k).toArray
    μ.natDegree μ.natDegree

/-- `Tr_{K[θ]/(μ)/K}(r)` for `r` reduced mod `μ` (monic). -/
def trK [Inhabited K] (μ r : Poly K) : K :=
  let ps := powSumsK μ
  ((List.range μ.natDegree).map fun j => r.coeff j * ps.getD j 0).sum

/-- The residue polynomial at a ℚ-place witness (`resAt` before its constant coefficient). -/
def resPolyAt (n : ℕ) (hw : HermW) (w : PlaceW) : PQ :=
  nred w.μ (pC (w.e : ℚ) * gAtK w.μ w.α (w.ys.headD 0) n hw.r.c * evK w.μ w.α hw.t)

/-- The averaged residue at a `Kᵢ`-place `(w, μₖ)`: `Tr(r_w mod μₖ)/deg μₖ`. -/
def avgResK [Inhabited K] (n : ℕ) (hw : HermW) (w : PlaceW) (μk : Poly K) : K :=
  trK μk (nred μk (mapP (resPolyAt n hw w))) / (μk.natDegree : K)

end Defs

section Run

variable (F : FactorDeliverable) (inp : AlgInput) (i : ℕ) [Fact (Irreducible (resField inp i).poly)]

/-- The coordinates `coord_k`, read as `0` past `P.d`. -/
def crdK (P : CompPoly.Extension.ExtensionParams ℚ) (x : NF P) (k : ℕ) : ℚ :=
  if h : k < P.d then x.coord ⟨k, h⟩ else 0

/-- **The core of M2-D9** at unit witnesses (computable). -/
def resDivNFU : ℕ × Risch.GC.K.WSuppK (NF (resField inp i)) Unit × List Mults :=
  let P := resField inp i
  let Fs := F P
  let n := inp.C.n
  let dR := ((resFactors inp).getD i 0).natDegree
  let hw := hermOf inp.C (gOf inp)
  let s₀ := (resDivOf F inp).2.1
  let mc : MaxCert (NF P) := MaxCert.bc (mcPow inp.C)
  let fibs := s₀.fins.flatMap fun fw => (fibresK Fs n mc fw).map fun fp => (fp, fw)
  let s : Risch.GC.K.WSuppK (NF P) Unit := ⟨fibs.map (·.1.1), fibreInfK Fs s₀.inf⟩
  let avg : List (List (NF P)) := fibs.map fun fp =>
    fp.1.2.map fun t => avgResK n hw (fp.2.places.getD t.1 default) t.2.2.1
  let m := denLcmL ((avg.flatten.flatMap fun a => (List.range dR).map (crdK P a)))
  (m, s, (List.range dR).map fun k =>
    ⟨avg.map (·.map fun a => ((m : ℚ) * crdK P a k).num), s.inf.places.map fun _ => 0⟩)

end Run

/-- Witness maps. -/
def PlaceWK.mapWit {K : Type} [Zero K] {W W' : Type} (g : W → W') (w : Risch.GC.K.PlaceWK K W) :
    Risch.GC.K.PlaceWK K W' :=
  { w with πIrr := g w.πIrr, μIrr := g w.μIrr }

def FibreWK.mapWit {K : Type} [Zero K] {W W' : Type} (g : W → W') (fw : Risch.GC.K.FibreWK K W) :
    Risch.GC.K.FibreWK K W' :=
  ⟨fw.π, fw.places.map (PlaceWK.mapWit g), fw.sep⟩

def WSuppK.mapWit {K : Type} [Zero K] {W W' : Type} (g : W → W') (s : Risch.GC.K.WSuppK K W) :
    Risch.GC.K.WSuppK K W' :=
  ⟨s.fins.map (FibreWK.mapWit g), FibreWK.mapWit g s.inf⟩

open Classical in
/-- **M2-D9 (new; v1's `resDivNF` with `P` fixed from `inp`, M-5).** The `i`-th factor's divisors
over `Kᵢ = NF (resField inp i)`: the common denominator `m`, the support (fibres of the remainder's
denominator over `Kᵢ`, with irreducibility witnesses of type `W`, F2), and for each coordinate
`k < deg Rᵢ` the multiplicities of `m·coord_k(π_ρ(res))` (`ρ` the class of `z`). Body: S5's
(signed off then). -/
noncomputable def resDivNF (F : FactorDeliverable) (W : Type) (inp : AlgInput) (i : ℕ)
    [Fact (Irreducible (resField inp i).poly)] :
    ℕ × Risch.GC.K.WSuppK (NF (resField inp i)) W × List Mults :=
  if h : Nonempty W then
    ((resDivNFU F inp i).1, WSuppK.mapWit (fun _ => Classical.choice h) (resDivNFU F inp i).2.1,
      (resDivNFU F inp i).2.2)
  else (1, ⟨[], ⟨Risch.GC.pXK, [], []⟩⟩, [])

end Risch.AlgC.M2
