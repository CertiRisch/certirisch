import Risch.AlgC.M2.RB.ResDivK
import Risch.GC.CheckMap
import Risch.GK.Defs

/-!
# ADR 0065 GK group 4 (over a constant field `K`): base change along a ring hom (decision 7)

Decision (7) (lead, 2026-12-22, §28.53): the base change `K → Kᵢ = NF (presField w)` is a computable coefficient map
through `ιOf w`, with S-K6's `ι` in proofs (`ι x = ιOf w x`). Here:

* **`presHom ρ w h`**: `ιOf w` as a ring hom `K →+* NF (presField w)` behind `checkPres ρ w = true` (S-K6); its
  `toFun` is `ιOf w` (computable), `presHom_apply`;
* the ℚ → `K` base change of the witness data (`Risch/AlgC/M2/BCData.lean`, `B2.lean`, `RB/ResDivK.lean`) restated
  along any ring hom `φ : K →+* L` (`CM.pm φ` for `mapP`): `PlaceWK.bcAt`, `b2_piOf`, `b2_H`, `b2_G`, `b2_infK`,
  `plK`, `sepFK`, `avgInfK` (Kᵢ-averaged readings, `Tr/deg` at each factor of the mapped `μ`), and `bcSupp` (C6a-3-D3:
  a support over `K` base-changed to `L`). Order bases and certificates use `CM.mapB φ`, `CM.mapMC φ` (generic twins
  of `OrderBasis.bc`, `MaxCert.bc`). Same bodies as ℚ's with `mapP` replaced by `CM.pm φ`.

Untrusted helpers (no signed statement uses them). The ℚ files are unchanged.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GK.M2

open CompPoly Risch Risch.GC Risch.NumField Risch.AlgCK
open Risch.AlgC (IrrCertSystem FactorSystem FactorDeliverable)

/-! ## `ιOf` as a ring hom (S-K6) -/

section Pres

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K]

/-- **`ιOf w` as a ring hom** `K →+* NF (presField w)`, behind `checkPres ρ w` (S-K6). Computable: its function is
`ιOf w`. -/
def presHom (ρ : Poly K) (w : PresW) (h : checkPres ρ w = true) : K →+* NF (presField w) where
  toFun := ιOf w
  map_one' := by
    obtain ⟨-, ι, hι, -⟩ := checkPres_sound ρ w h
    rw [← hι, map_one]
  map_mul' x y := by
    obtain ⟨-, ι, hι, -⟩ := checkPres_sound ρ w h
    rw [← hι, ← hι, ← hι, map_mul]
  map_zero' := by
    obtain ⟨-, ι, hι, -⟩ := checkPres_sound ρ w h
    rw [← hι, map_zero]
  map_add' x y := by
    obtain ⟨-, ι, hι, -⟩ := checkPres_sound ρ w h
    rw [← hι, ← hι, ← hι, map_add]

@[simp] lemma presHom_apply (ρ : Poly K) (w : PresW) (h : checkPres ρ w = true) (x : K) :
    presHom ρ w h x = ιOf w x := rfl

/-- S-K6's `ι` is `presHom`. -/
lemma presHom_eq (ρ : Poly K) (w : PresW) (h : checkPres ρ w = true) (ι : K →+* NF (presField w))
    (hι : ∀ x, ι x = ιOf w x) : ι = presHom ρ w h :=
  RingHom.ext fun x => hι x

/-- `NF M` is a field when the witness passes. -/
lemma fact_presField (ρ : Poly K) (w : PresW) (h : checkPres ρ w = true) :
    Fact (Irreducible (presField w).poly) :=
  (checkPres_sound ρ w h).1

end Pres

/-! ## Witness data along `φ` -/

section Data

variable {K L : Type} [Field K] [DecidableEq K] [CharZero K] [Field L] [DecidableEq L] [CharZero L]
variable (φ : K →+* L)

/-- A place witness over `L` at the factor `μk` of its mapped `μ`, in the fibre of `πj` (certificates from `S`):
`Risch.AlgC.M2.PlaceWK.bcAt` along `φ`. -/
def PlaceWK.bcAt {W₀ W : Type} (S : IrrCertSystem L W) (w : Risch.GC.K.PlaceWK K W₀) (μk πj : Poly L) :
    Risch.GC.K.PlaceWK L W where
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

variable (Fs : FactorSystem L)

/-- The `L`-factor of `π` assigned to the factor `μk` (the first one vanishing at `α` mod `μk`). -/
def b2_piOf (π α : Poly K) (μk : Poly L) : Poly L :=
  ((Risch.AlgC.M2.b2_facs Fs (CM.pm φ π)).find? fun πj =>
    nred μk (sevalQ μk 1 πj [CM.pm φ α]).head! == 0).getD 0

variable {W : Type} [Inhabited W] {W₀ : Type} [Inhabited W₀]
variable (S : IrrCertSystem L W)

/-- The `L`-places (with multiplicities) over `πj` from a `K`-fibre with multiplicities `z`. -/
def b2_H (z : Risch.GC.K.FibreWK K W₀ × List ℤ) (πj : Poly L) : List (Risch.GC.K.PlaceWK L W × ℤ) :=
  (z.1.places.zip z.2).flatMap fun p =>
    ((Risch.AlgC.M2.b2_facs Fs (CM.pm φ p.1.μ)).filter fun μk => decide (b2_piOf φ Fs z.1.π p.1.α μk = πj)).map
      fun μk => (PlaceWK.bcAt φ S p.1 μk πj, p.2)

/-- The `L`-fibres (with multiplicities): one per `L`-factor of each `K`-fibre polynomial. -/
def b2_G (sepF : Risch.GC.K.FibreWK K W₀ × List ℤ → Poly L → List (List (Poly L)))
    (Z : List (Risch.GC.K.FibreWK K W₀ × List ℤ)) : List (Risch.GC.K.FibreWK L W × List ℤ) :=
  Z.flatMap fun z => (Risch.AlgC.M2.b2_facs Fs (CM.pm φ z.1.π)).map fun πj =>
    (⟨πj, (b2_H φ Fs S z πj).map Prod.fst, sepF z πj⟩, (b2_H φ Fs S z πj).map Prod.snd)

/-- The places of the `L`-fibre `πⱼ` over the `K`-fibre `z`, in `b2_H`'s order: `(K-place index, μₖ)`. -/
def plK (z : Risch.GC.K.FibreWK K W₀ × List ℤ) (πj : Poly L) : List (ℕ × Poly L) :=
  (z.1.places.zip z.2).zipIdx.flatMap fun pr =>
    ((Risch.AlgC.M2.b2_facs Fs (CM.pm φ pr.1.1.μ)).filter fun μk => decide (b2_piOf φ Fs z.1.π pr.1.1.α μk = πj)).map
      fun μk => (pr.2, μk)

/-- **The separators** of the `L`-fibre `πⱼ` over `z`, in `checkFibreK`'s pair order: between places over different
`K`-places, the `K` separator (mapped); between two places over the same `K`-place, `μₖ(rg)` in the power basis. -/
def sepFK (n : ℕ) (mc : MaxCert L) (z : Risch.GC.K.FibreWK K W₀ × List ℤ) (πj : Poly L) : List (List (Poly L)) :=
  let pl := plK φ Fs z πj
  (Risch.GC.K.fibrePairs pl.length).map fun ab =>
    let A := pl.getD ab.1 (0, 0)
    let Bq := pl.getD ab.2 (0, 0)
    if A.1 = Bq.1 then Risch.AlgC.M2.polyAtCoords n mc A.2 ((z.1.places.getD A.1 default).resgen.map (CM.pm φ))
    else (z.1.sep.getD ((Risch.GC.K.fibrePairs z.1.places.length).idxOf (A.1, Bq.1)) []).map (CM.pm φ)

/-- The averaged readings at the `L`-places over the `K`-fibre `z` over `πj`, in `b2_H`'s order: at `(w, μₖ)`,
`Tr(r_w mod μₖ)/deg μₖ`, with `r_w` given per `K`-place (`rs`, aligned with the places). -/
def avgInfK [Inhabited L] (z : Risch.GC.K.FibreWK K W₀) (rs : List (Poly K)) (πj : Poly L) : List L :=
  (z.places.zip rs).flatMap fun p =>
    ((Risch.AlgC.M2.b2_facs Fs (CM.pm φ p.1.μ)).filter fun μk => decide (b2_piOf φ Fs z.π p.1.α μk = πj)).map
      fun μk => Risch.AlgC.M2.trK μk (nred μk (CM.pm φ p.2)) / (μk.natDegree : L)

/-- **C6a-3-D3 `bcSupp` along `φ`**: a `K`-support base-changed to `L` (each finite fibre's `π` and each place's `μ`
factored over `L` by `Fs`, with `sepFK`'s separators; the fibre at infinity over `x`). -/
def bcSupp (C : Curve K) (mc mci : MaxCert K) (s : Risch.GC.K.WSuppK K W₀) : Risch.GC.K.WSuppK L W :=
  let n := C.n
  let m0 := Risch.AlgC.M2.zeroOnK s
  let πI := (Risch.AlgC.M2.b2_facs Fs (CM.pm φ s.inf.π)).headD pXK
  ⟨(b2_G φ Fs S (sepFK φ Fs n (CM.mapMC φ mc)) (s.fins.zip m0.fin)).map Prod.fst,
    ⟨πI, (b2_H φ Fs S (s.inf, m0.inf) πI).map Prod.fst, sepFK φ Fs n (CM.mapMC φ mci) (s.inf, m0.inf) πI⟩⟩

end Data

end Risch.GK.M2
