import Risch.GC.K.BaseChange
import Risch.GC.Generic
import Risch.GC.K.Fibre
import Risch.GC.CheckMap

/-!
# ADR 0065 GK group 4: base change along a ring hom `φ : K₀ →+* K` — the witness data (low, generic)

Decision (lead, 2026-12-22, §28.53 db0e7dc57): base change is written over a general `φ : K₀ →+* K` and the ℚ → `K`
results (`Risch/AlgC/M2/BCData.lean`, `B2.lean`, `RB/ResDivK.lean`, `RB/PrinKDefs.lean`'s `zeroOnK`,
`Risch/GC/C6a/BCDefs.lean`'s `bcSupp`) are its instances at `φ = Rat.castHom K`. This module holds the data, with only
low imports, so the ℚ files can import the generic proofs built on it:

* `b2_facs`, `zeroOnK`, `polyAtCoords` (generic copies of the ℚ files' generic helpers; equal by `rfl`);
* `PlaceWK.bcAt φ`, `b2_piOf φ`, `b2_H φ`, `b2_G φ`, `plK φ`, `sepFK φ`, `bcSupp φ` (ℚ's with `mapP` replaced by
  `CM.pm φ`; at `φ = Rat.castHom K` each is the ℚ one by `rfl`).

Orders and certificates are mapped with `CM.mapB φ`, `CM.mapMC φ`; the curve with `CM.mapC φ` (`Curve.baseChange K` is
`CM.mapC (Rat.castHom K)` by `rfl`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GK.BC

open CompPoly Risch Risch.GC
open Risch.AlgC (IrrCertSystem FactorSystem)

section Gen

variable {K : Type} [Field K] [DecidableEq K]

/-- The monic irreducible factors of `g` from a factorization system (ℚ's `Risch.AlgC.M2.b2_facs`). -/
def b2_facs (Fs : FactorSystem K) (g : Poly K) : List (Poly K) := (Fs.factor g).map (·.1)

/-- The zero multiplicities on a support (ℚ's `Risch.AlgC.M2.zeroOnK`). -/
def zeroOnK {W : Type} (s : Risch.GC.K.WSuppK K W) : Mults :=
  ⟨s.fins.map (fun fw => fw.places.map fun _ => 0), s.inf.places.map fun _ => 0⟩

/-- Coordinates of `g(rg)` in the power basis (ℚ's `Risch.AlgC.M2.polyAtCoords`). -/
def polyAtCoords (n : ℕ) (mc : MaxCert K) (g : Poly K) (rg : List (Poly K)) : List (Poly K) :=
  (List.range (g.natDegree + 1)).reverse.foldl (fun acc t =>
    ladd (prodCoords n mc acc rg) (lscale (CPolynomial.C (g.coeff t)) mc.one))
    ((List.range n).map fun _ => 0)

end Gen

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [Field K] [DecidableEq K]
variable (φ : K₀ →+* K)

lemma coeff_mapRingHom (f : Poly K₀) (i : ℕ) :
    (CPolynomial.mapRingHom φ f).coeff i = φ (f.coeff i) := by
  rw [CPolynomial.coeff_toPoly, CPolynomial.coeff_toPoly, CPolynomial.toPoly_mapRingHom,
    Polynomial.coeff_map]

lemma natDegree_mapRingHom (f : Poly K₀) :
    (CPolynomial.mapRingHom φ f).natDegree = f.natDegree := by
  rw [CPolynomial.natDegree_toPoly, CPolynomial.natDegree_toPoly, CPolynomial.toPoly_mapRingHom,
    Polynomial.natDegree_map_eq_of_injective φ.injective]

/-- A place witness over `K` at the factor `μk` of its mapped `μ`, in the fibre of `πj` (certificates from `S`). -/
def PlaceWK.bcAt {W₀ W : Type} (S : IrrCertSystem K W) (w : Risch.GC.K.PlaceWK K₀ W₀) (μk πj : Poly K) :
    Risch.GC.K.PlaceWK K W where
  πIrr := S.produce πj
  μ := μk
  μIrr := S.produce μk
  α := CM.pm φ w.α
  e := w.e
  c := CM.pm φ w.c
  cinv := CM.pm φ w.cinv
  ys := w.ys.map (CM.pm φ)
  M := w.M
  z0 := CM.pm φ w.z0
  dinv := CM.pm φ w.dinv
  unif := w.unif.map (CM.pm φ)
  resgen := w.resgen.map (CM.pm φ)

/-- The `K`-factor of `π` assigned to the factor `μk` (the first one vanishing at `α` mod `μk`). -/
def b2_piOf (Fs : FactorSystem K) (π α : Poly K₀) (μk : Poly K) : Poly K :=
  ((b2_facs Fs (CM.pm φ π)).find? fun πj => nred μk (sevalQ μk 1 πj [CM.pm φ α]).head! == 0).getD 0

variable {W : Type} [Inhabited W] {W₀ : Type} [Inhabited W₀]
variable (S : IrrCertSystem K W) (Fs : FactorSystem K)

/-- The `K`-places (with multiplicities) over `πj` from a `K₀`-fibre with multiplicities `z`. -/
def b2_H (z : Risch.GC.K.FibreWK K₀ W₀ × List ℤ) (πj : Poly K) : List (Risch.GC.K.PlaceWK K W × ℤ) :=
  (z.1.places.zip z.2).flatMap fun p =>
    ((b2_facs Fs (CM.pm φ p.1.μ)).filter fun μk => decide (b2_piOf φ Fs z.1.π p.1.α μk = πj)).map
      fun μk => (PlaceWK.bcAt φ S p.1 μk πj, p.2)

/-- The `K`-fibres (with multiplicities): one per `K`-factor of each `K₀` fibre polynomial. -/
def b2_G (sepF : Risch.GC.K.FibreWK K₀ W₀ × List ℤ → Poly K → List (List (Poly K)))
    (Z : List (Risch.GC.K.FibreWK K₀ W₀ × List ℤ)) : List (Risch.GC.K.FibreWK K W × List ℤ) :=
  Z.flatMap fun z => (b2_facs Fs (CM.pm φ z.1.π)).map fun πj =>
    (⟨πj, (b2_H φ S Fs z πj).map Prod.fst, sepF z πj⟩, (b2_H φ S Fs z πj).map Prod.snd)

/-- The places of the `K`-fibre `πⱼ` over the `K₀`-fibre `z`, in `b2_H`'s order: `(K₀-place index, μₖ)`. -/
def plK (z : Risch.GC.K.FibreWK K₀ W₀ × List ℤ) (πj : Poly K) : List (ℕ × Poly K) :=
  (z.1.places.zip z.2).zipIdx.flatMap fun pr =>
    ((b2_facs Fs (CM.pm φ pr.1.1.μ)).filter fun μk => decide (b2_piOf φ Fs z.1.π pr.1.1.α μk = πj)).map
      fun μk => (pr.2, μk)

/-- **The separators** of the `K`-fibre `πⱼ` over `z`, in `checkFibreK`'s pair order. -/
def sepFK (n : ℕ) (mc : MaxCert K) (z : Risch.GC.K.FibreWK K₀ W₀ × List ℤ) (πj : Poly K) : List (List (Poly K)) :=
  let pl := plK φ Fs z πj
  (Risch.GC.K.fibrePairs pl.length).map fun ab =>
    let A := pl.getD ab.1 (0, 0)
    let Bq := pl.getD ab.2 (0, 0)
    if A.1 = Bq.1 then polyAtCoords n mc A.2 ((z.1.places.getD A.1 default).resgen.map (CM.pm φ))
    else (z.1.sep.getD ((Risch.GC.K.fibrePairs z.1.places.length).idxOf (A.1, Bq.1)) []).map (CM.pm φ)

/-- **C6a-3-D3 `bcSupp` along `φ`**: a `K₀`-support base-changed to `K`. -/
def bcSupp (C : Curve K₀) (mc mci : MaxCert K₀) (s : Risch.GC.K.WSuppK K₀ W₀) : Risch.GC.K.WSuppK K W :=
  let n := C.n
  let m0 := zeroOnK s
  let πI := (b2_facs Fs (CM.pm φ s.inf.π)).headD pXK
  ⟨(b2_G φ S Fs (sepFK φ Fs n (CM.mapMC φ mc)) (s.fins.zip m0.fin)).map Prod.fst,
    ⟨πI, (b2_H φ S Fs (s.inf, m0.inf) πI).map Prod.fst, sepFK φ Fs n (CM.mapMC φ mci) (s.inf, m0.inf) πI⟩⟩

end Risch.GK.BC

/-! ## The ℚ instance's bridge (`Curve.baseChange K = CM.mapC (Rat.castHom K)` by `rfl`)

Scoped instances, opened by the ℚ files that re-prove their lemmas from the generic ones (`open scoped
Risch.GK.BC.RatInst`): the irreducibility facts of `C.baseChange K` serve for `CM.mapC (Rat.castHom K) C`. -/

namespace Risch.GK.BC.RatInst

open Risch.GC

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

lemma mapC_rat (C : Curve) : CM.mapC (Rat.castHom K) C = C.baseChange K := rfl

scoped instance factMapC (C : Curve) [h : Fact (Irreducible (C.baseChange K).toPolyK)] :
    Fact (Irreducible (CM.mapC (Rat.castHom K) C).toPolyK) := h

scoped instance factMapCAtInf (C : Curve) [h : Fact (Irreducible (C.baseChange K).atInf.toPolyK)] :
    Fact (Irreducible (CM.mapC (Rat.castHom K) C).atInf.toPolyK) := h

end Risch.GK.BC.RatInst
