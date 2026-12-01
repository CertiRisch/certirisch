import Risch.AlgC.M2.RB.ChainK
import Risch.AlgC.M2.RB.Psi
import Risch.AlgC.M2.BCData
import Risch.AlgC.M1.ResDivDefs
import Risch.AlgC.M1.P2
import Risch.GC.K.Fibre
import Risch.AlgC.M2.B2
import Risch.K0.CompatGC

/-!
# ADR 0058 part B, B3: M2-D9 `resDivNF`, the per-factor divisors over `Kᵢ` (body)

**The design (for the lead's sign-off with the stage).** `resDivNF` base-changes milestone 1's ℚ
support (`resDivOf`'s: the fibres of the `y^{≥1}` part's Hermite remainder denominator, M1-D22) to
`Kᵢ = NF P`, `P = resField inp i`:

* each ℚ-place witness `w` (residue field `ℚ[θ]/(μ)`) gives one `Kᵢ`-place per monic factor `μₖ` of
  `μ` over `Kᵢ` (F2's `F P`), with the same `α`, `e`, `ys`, … (part A's `PlaceWK.bcAt`); the support is
  part A's `b2_sK` (`b2_G`, `b2_H`) with the separators below;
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
`resDivNF` runs `resDivNFC`, `resDivNFU` with each place's `μ` and each fibre's `π` factored once
(`FactorSystem.cached`; the lead, 2026-11-30); `resDivNFC_eq` (in `ResDivKBasic`) makes them equal.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.NumField

section Defs

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- `Fs.factor`, read from a table of precomputed factorizations when `g` is in it. -/
def cachedFactor (Fs : FactorSystem K) (tbl : List (Poly K × List (Poly K × ℕ))) (g : Poly K) :
    List (Poly K × ℕ) :=
  ((tbl.find? fun e => e.1 == g).map (·.2)).getD (Fs.factor g)

lemma cachedFactor_eq (Fs : FactorSystem K) (gs : List (Poly K)) (g : Poly K) :
    cachedFactor Fs (gs.map fun g => (g, Fs.factor g)) g = Fs.factor g := by
  unfold cachedFactor
  cases h : (gs.map fun g => (g, Fs.factor g)).find? (fun e => e.1 == g) with
  | none => rfl
  | some e =>
    have he := List.find?_some h
    obtain ⟨g', -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some h)
    simp only [beq_iff_eq] at he
    simp [he]

/-- **The factorization cache** (the lead, 2026-11-30): `Fs` with the factorizations of `gs` computed
once (the table is built when the system is). It is `Fs` (`FactorSystem.cached_eq`). -/
def _root_.Risch.AlgC.FactorSystem.cached (Fs : FactorSystem K) (gs : List (Poly K)) : FactorSystem K :=
  let tbl := gs.map fun g => (g, Fs.factor g)
  { factor := cachedFactor Fs tbl
    spec := fun g hg => by rw [cachedFactor_eq]; exact Fs.spec g hg }

lemma _root_.Risch.AlgC.FactorSystem.cached_eq (Fs : FactorSystem K) (gs : List (Poly K)) : Fs.cached gs = Fs := by
  cases Fs with
  | mk fac sp =>
    simp only [Risch.AlgC.FactorSystem.cached, FactorSystem.mk.injEq]
    funext g
    exact cachedFactor_eq ⟨fac, sp⟩ gs g

/-- Coordinates of `g(rg)` in the power basis (Horner with `prodCoords`). -/
def polyAtCoords (n : ℕ) (mc : MaxCert K) (g : Poly K) (rg : List (Poly K)) : List (Poly K) :=
  (List.range (g.natDegree + 1)).reverse.foldl (fun acc t =>
    ladd (prodCoords n mc acc rg) (lscale (CPolynomial.C (g.coeff t)) mc.one))
    ((List.range n).map fun _ => 0)

/-- The places of the `Kᵢ`-fibre `πⱼ` over the ℚ-fibre `z` (with multiplicities), in part A's order
(`b2_H`): `(ℚ-place index, μₖ)`. -/
def plK (Fs : FactorSystem K) {W₀ : Type} (z : Risch.GC.K.FibreWK ℚ W₀ × List ℤ) (πj : Poly K) :
    List (ℕ × Poly K) :=
  (z.1.places.zip z.2).zipIdx.flatMap fun pr =>
    ((b2_facs Fs (mapP pr.1.1.μ)).filter fun μk => decide (b2_piOf Fs z.1.π pr.1.1.α μk = πj)).map
      fun μk => (pr.2, μk)

/-- **The separators** of the `Kᵢ`-fibre `πⱼ` over `z`, in `checkFibreK`'s pair order: between places
over different ℚ-places, the ℚ separator (mapped); between two places over the same ℚ-place,
`μₖ(rg)` in the power basis. -/
def sepFK (Fs : FactorSystem K) (n : ℕ) (mc : MaxCert K) {W₀ : Type} [Inhabited W₀]
    (z : Risch.GC.K.FibreWK ℚ W₀ × List ℤ) (πj : Poly K) : List (List (Poly K)) :=
  let pl := plK Fs z πj
  (Risch.GC.K.fibrePairs pl.length).map fun ab =>
    let A := pl.getD ab.1 (0, 0)
    let Bq := pl.getD ab.2 (0, 0)
    if A.1 = Bq.1 then polyAtCoords n mc A.2 ((z.1.places.getD A.1 default).resgen.map mapP)
    else (z.1.sep.getD ((Risch.GC.K.fibrePairs z.1.places.length).idxOf (A.1, Bq.1)) []).map mapP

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

/-- `resPolyAt` on a generic-form ℚ witness. -/
def resPolyAtW {W₀ : Type} (n : ℕ) (hw : HermW) (w : Risch.GC.K.PlaceWK ℚ W₀) : PQ :=
  nred w.μ (pC (w.e : ℚ) * gAtK w.μ w.α (w.ys.headD 0) n hw.r.c * evK w.μ w.α hw.t)

/-- The averaged residue at a `Kᵢ`-place `(w, μₖ)`: `Tr(r_w mod μₖ)/deg μₖ`. -/
def avgResK [Inhabited K] {W₀ : Type} (n : ℕ) (hw : HermW) (w : Risch.GC.K.PlaceWK ℚ W₀) (μk : Poly K) : K :=
  trK μk (nred μk (mapP (resPolyAtW n hw w))) / (μk.natDegree : K)

/-- The averaged residues of the `Kᵢ`-fibre `πⱼ` over `z`, in `b2_H`'s order. -/
def avgK [Inhabited K] (Fs : FactorSystem K) {W₀ : Type} (n : ℕ) (hw : HermW)
    (z : Risch.GC.K.FibreWK ℚ W₀ × List ℤ) (πj : Poly K) : List K :=
  (z.1.places.zip z.2).flatMap fun p =>
    ((b2_facs Fs (mapP p.1.μ)).filter fun μk => decide (b2_piOf Fs z.1.π p.1.α μk = πj)).map
      fun μk => avgResK n hw p.1 μk

end Defs

section Run

variable (F : FactorDeliverable) (inp : AlgInput) (i : ℕ) [Fact (Irreducible (resField inp i).poly)]

/-- The coordinates `coord_k`, read as `0` past `P.d`. -/
def crdK (P : CompPoly.Extension.ExtensionParams ℚ) (x : NF P) (k : ℕ) : ℚ :=
  if h : k < P.d then x.coord ⟨k, h⟩ else 0

/-- **The core of M2-D9** at unit witnesses (computable): part A's base-changed support `b2_sK` (with
the separators `sepFK`) and the averaged residues' coordinates. -/
def resDivNFU : ℕ × Risch.GC.K.WSuppK (NF (resField inp i)) Unit × List Mults :=
  let P := resField inp i
  let Fs := F P
  let S : IrrCertSystem (NF P) Unit := Fs.toIrrCert
  let n := inp.C.n
  let dR := ((resFactors inp).getD i 0).natDegree
  let hw := hermOf inp.C (gOf inp)
  let s' := Risch.GC.K.WSupp.toK (resDivOf F inp).2.1
  let m0 := (resDivOf F inp).2.2
  let mc : MaxCert (NF P) := MaxCert.bc (mcPow inp.C)
  let s : Risch.GC.K.WSuppK (NF P) Unit := b2_sK S Fs (sepFK Fs n mc) s' m0
  let avg : List (List (NF P)) := (s'.fins.zip m0.fin).flatMap fun z =>
    (b2_facs Fs (mapP z.1.π)).map fun πj => avgK Fs n hw z πj
  let m := denLcmL ((avg.flatten.flatMap fun a => (List.range dR).map (crdK P a)))
  (m, s, (List.range dR).map fun k =>
    ⟨avg.map (·.map fun a => ((m : ℚ) * crdK P a k).num), s.inf.places.map fun _ => 0⟩)

/-- **`resDivNFU` with the factorization cache** (what `resDivNF` runs): every place's `μ` and every
fibre's `π`, mapped to `Kᵢ`, is factored once (`FactorSystem.cached`); equal to `resDivNFU`
(`resDivNFC_eq`). -/
def resDivNFC : ℕ × Risch.GC.K.WSuppK (NF (resField inp i)) Unit × List Mults :=
  let P := resField inp i
  let s₀ := (resDivOf F inp).2.1
  let Fs := (F P).cached ((s₀.fins.map fun fw => mapP fw.π) ++
    s₀.fins.flatMap fun fw => fw.places.map fun w => mapP w.μ)
  let S : IrrCertSystem (NF P) Unit := Fs.toIrrCert
  let n := inp.C.n
  let dR := ((resFactors inp).getD i 0).natDegree
  let hw := hermOf inp.C (gOf inp)
  let s' := Risch.GC.K.WSupp.toK (resDivOf F inp).2.1
  let m0 := (resDivOf F inp).2.2
  let mc : MaxCert (NF P) := MaxCert.bc (mcPow inp.C)
  let s : Risch.GC.K.WSuppK (NF P) Unit := b2_sK S Fs (sepFK Fs n mc) s' m0
  let avg : List (List (NF P)) := (s'.fins.zip m0.fin).flatMap fun z =>
    (b2_facs Fs (mapP z.1.π)).map fun πj => avgK Fs n hw z πj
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
    ((resDivNFC F inp i).1, WSuppK.mapWit (fun _ => Classical.choice h) (resDivNFC F inp i).2.1,
      (resDivNFC F inp i).2.2)
  else (1, ⟨[], ⟨Risch.GC.pXK, [], []⟩⟩, [])

end Risch.AlgC.M2
