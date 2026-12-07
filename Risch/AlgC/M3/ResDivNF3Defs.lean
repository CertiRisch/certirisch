import Risch.AlgC.M3.JoinDefs3
import Risch.AlgC.M2.RB.ResDivK

/-!
# ADR 0060 stage S3: **M3-D15's body** `resDivNF3`/`resDivNFU3` (for sign-off)

K1's per-factor divisors over `Kᵢ = NF (resField3 inp i)` (the joined list, M3-D33), as milestone 2's
`resDivNFU`/`resDivNF` (M2-D9) on K1's residue divisor `resDivOf3` (M3-D14), with the places at
infinity:
* the finite fibres are milestone 2's (part A's base change `b2_G` of `resDivOf3`'s finite fibres, with
  the separators `sepFK` in the power basis), with milestone 2's averaged residues `avgK`;
* the fibre at infinity is base-changed **the same way** (general place data, no cyclic shape): `b2_G` on
  the fibre `fibreInfOf3` over `π = t`, each ℚ-place `w` split into one `Kᵢ`-place per monic factor `μₖ`
  of `μ_w` over `Kᵢ`, with the separators `sepFK` in `biInf`'s coordinates (`MaxCert.bc (mcInf C)`);
* at the `Kᵢ`-place `(w_q, μₖ)` over the place of the factor `q` of `Yᵍ − ℓ`, the averaged residue is
  `Tr(r_q mod μₖ)/deg μₖ` (milestone 2's `trK`), `r_q = β(Y) mod q` (`evK q pX β`, `β = betaInf3`; the
  residue at the place is `β(u(θ))`, M3-S4) — **cyclic-specific** only through `r_q`;
* `m` is the common denominator of all coordinates `coord_k(a)`, finite and infinite, and the `k`-th
  multiplicities are `m·coord_k(a)` at every place.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open Polynomial CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.NumField

section Defs

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- The averaged residues at the `Kᵢ`-places over the fibre at infinity over `πj`, in `b2_H`'s order:
at `(w_q, μₖ)`, `Tr(r_q mod μₖ)/deg μₖ`, with `r_q` given per ℚ-place (`rs`, aligned with the places). -/
def avgInfK [Inhabited K] (Fs : FactorSystem K) {W₀ : Type} (z : Risch.GC.K.FibreWK ℚ W₀) (rs : List PQ)
    (πj : Poly K) : List K :=
  (z.places.zip rs).flatMap fun p =>
    ((b2_facs Fs (mapP p.1.μ)).filter fun μk => decide (b2_piOf Fs z.π p.1.α μk = πj)).map
      fun μk => trK μk (nred μk (mapP p.2)) / (μk.natDegree : K)

end Defs

section Run

variable (F : FactorDeliverable) (inp : AlgInput) (i : ℕ) [Fact (Irreducible (resField3 inp i).poly)]

/-- The residue polynomials at the places at infinity, in `fibreInfOf3`'s order: `r_q = β(Y) mod q`. -/
def infResPolys3 (inp : AlgInput) : List PQ :=
  (infFactors3 (infData3 inp.C)).map fun q => evK q pX (ofList (betaInf3 inp))

/-- **M3-D15's core** at unit witnesses (computable). -/
def resDivNFU3' : ℕ × Risch.GC.K.WSuppK (NF (resField3 inp i)) Unit × List Mults :=
  let P := resField3 inp i
  let Fs := F P
  let S : IrrCertSystem (NF P) Unit := Fs.toIrrCert
  let n := inp.C.n
  let dR := ((resFactors3 inp).getD i 0).natDegree
  let hw := hermOf inp.C (gOf inp)
  let s' := Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1
  let m0 := (resDivOf3 F inp).2.2
  let mc : MaxCert (NF P) := MaxCert.bc (mcPow inp.C)
  let mci : MaxCert (NF P) := MaxCert.bc (mcInf inp.C)
  let fins := (b2_G S Fs (sepFK Fs n mc) (s'.fins.zip m0.fin)).map Prod.fst
  let πI := (b2_facs Fs (mapP s'.inf.π)).headD pXK
  let sinf : Risch.GC.K.FibreWK (NF P) Unit :=
    ⟨πI, (b2_H S Fs (s'.inf, m0.inf) πI).map Prod.fst, sepFK Fs n mci (s'.inf, m0.inf) πI⟩
  let s : Risch.GC.K.WSuppK (NF P) Unit := ⟨fins, sinf⟩
  let avg : List (List (NF P)) := (s'.fins.zip m0.fin).flatMap fun z =>
    (b2_facs Fs (mapP z.1.π)).map fun πj => avgK Fs n hw z πj
  let avgI : List (NF P) := avgInfK Fs s'.inf (infResPolys3 inp) πI
  let m := denLcmL (((avg.flatten ++ avgI).flatMap fun a => (List.range dR).map (crdK P a)))
  (m, s, (List.range dR).map fun k =>
    ⟨avg.map (·.map fun a => ((m : ℚ) * crdK P a k).num), avgI.map fun a => ((m : ℚ) * crdK P a k).num⟩)

/-- **`resDivNFU3'` with the factorization cache** (§11as, the lead 2026-12-06; B3's `FactorSystem.cached`, as
M2's `resDivNFC`): every finite fibre's `π`, the fibre at infinity's `π`, and every place's `μ` (finite and at
infinity), mapped to `Kᵢ`, are factored once, and `resDivOf3` is evaluated once. Equal to `resDivNFU3'`
(`resDivNFC3_eq`). -/
def resDivNFC3 : ℕ × Risch.GC.K.WSuppK (NF (resField3 inp i)) Unit × List Mults :=
  let P := resField3 inp i
  let rd := resDivOf3 F inp
  let s' := Risch.GC.K.WSupp.toK rd.2.1
  let m0 := rd.2.2
  let Fs := (F P).cached (mapP s'.inf.π :: (s'.fins.map fun fw => mapP fw.π) ++
    (s'.fins ++ [s'.inf]).flatMap fun fw => fw.places.map fun w => mapP w.μ)
  let S : IrrCertSystem (NF P) Unit := Fs.toIrrCert
  let n := inp.C.n
  let dR := ((resFactors3 inp).getD i 0).natDegree
  let hw := hermOf inp.C (gOf inp)
  let mc : MaxCert (NF P) := MaxCert.bc (mcPow inp.C)
  let mci : MaxCert (NF P) := MaxCert.bc (mcInf inp.C)
  let fins := (b2_G S Fs (sepFK Fs n mc) (s'.fins.zip m0.fin)).map Prod.fst
  let πI := (b2_facs Fs (mapP s'.inf.π)).headD pXK
  let sinf : Risch.GC.K.FibreWK (NF P) Unit :=
    ⟨πI, (b2_H S Fs (s'.inf, m0.inf) πI).map Prod.fst, sepFK Fs n mci (s'.inf, m0.inf) πI⟩
  let s : Risch.GC.K.WSuppK (NF P) Unit := ⟨fins, sinf⟩
  let avg : List (List (NF P)) := (s'.fins.zip m0.fin).flatMap fun z =>
    (b2_facs Fs (mapP z.1.π)).map fun πj => avgK Fs n hw z πj
  let avgI : List (NF P) := avgInfK Fs s'.inf (infResPolys3 inp) πI
  let m := denLcmL (((avg.flatten ++ avgI).flatMap fun a => (List.range dR).map (crdK P a)))
  (m, s, (List.range dR).map fun k =>
    ⟨avg.map (·.map fun a => ((m : ℚ) * crdK P a k).num), avgI.map fun a => ((m : ℚ) * crdK P a k).num⟩)

/-- The cache changes nothing: `resDivNFC3 = resDivNFU3'`. -/
theorem resDivNFC3_eq : resDivNFC3 F inp i = resDivNFU3' F inp i := by
  simp only [resDivNFC3, resDivNFU3', Risch.AlgC.FactorSystem.cached_eq]

open Classical in
/-- **M3-D15 (`resDivNF` on K1, over the joined list's fields).** The core `resDivNFU3'` with the
witness fields filled by choice at a general `W` (as M2-D9). -/
noncomputable def resDivNF3 (F : FactorDeliverable) (W : Type) (inp : AlgInput) (i : ℕ)
    [Fact (Irreducible (resField3 inp i).poly)] :
    ℕ × Risch.GC.K.WSuppK (NF (resField3 inp i)) W × List Mults :=
  if h : Nonempty W then
    ((resDivNFC3 F inp i).1, WSuppK.mapWit (fun _ => Classical.choice h) (resDivNFC3 F inp i).2.1,
      (resDivNFC3 F inp i).2.2)
  else (1, ⟨[], ⟨Risch.GC.pXK, [], []⟩⟩, [])

/-- **M3-D15 (`resDivNFU` on K1).** -/
noncomputable def resDivNFU3 (F : FactorDeliverable) (inp : AlgInput) (i : ℕ)
    [Fact (Irreducible (resField3 inp i).poly)] :
    ℕ × Risch.GC.K.WSuppK (NF (resField3 inp i)) Unit × List Mults :=
  resDivNF3 F Unit inp i

end Run

end Risch.AlgC.M3
