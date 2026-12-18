import Risch.AlgC.M4.P8.SupportPK
import Risch.AlgC.M2.RB.ResDivK

/-!
# ADR 0065 C6a-3: definitions (signed, §27.9; draft `4f4df082…`)

`CompleteBC`, `DistinctBC` (the local facts of base-changed places) and `bcSupp` (a ℚ-support base-changed to `NF P`).
-/

set_option autoImplicit false

open Polynomial CompPoly Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P6 Risch.AlgC.M4.P8
open IsDedekindDomain Risch.NumField

namespace Risch.GC.C6a

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
  {W₀ : Type} [Inhabited W₀]

/-! ## The local facts -/

/-- **C6a-3-D1. Completeness of the base-changed places** over a witnessed ℚ-place (the conclusion of class P's
`place_complete_P`, for every witnessed place): every place of `C_K` over `P` is one named by some factor `μₖ`. -/
def CompleteBC (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W) (C : Curve) [Fact (Irreducible C.toPolyK)]
    [Fact (Irreducible (C.baseChange K).toPolyK)] (B : OrderBasis) : Prop :=
  ∀ (π : PQ) (w : Risch.GC.K.PlaceWK ℚ W₀), Risch.GC.K.checkPlaceK S₀ C B π w = true →
    ∀ (P : HeightOneSpectrum (Risch.GC.OC C)), Risch.GC.K.PlaceIs C w P.asIdeal →
    ∀ (μs : List (Poly K)), CPolynomial.toPoly (mapP w.μ) = (μs.map CPolynomial.toPoly).prod →
    ∀ (πj : Poly K → Poly K),
      (∀ μk ∈ μs, μk.leadingCoeff = 1) → (∀ μk ∈ μs, Irreducible (CPolynomial.toPoly μk)) →
      (∀ μk ∈ μs, (πj μk).leadingCoeff = 1) → (∀ μk ∈ μs, Irreducible (CPolynomial.toPoly (πj μk))) →
      (∀ μk ∈ μs, nred μk (sevalQ μk 1 (πj μk) [mapP w.α]).head! = 0) →
    ∀ (Q : Poly K → HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))),
      (∀ μk ∈ μs, Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (πj μk)) (Q μk).asIdeal) →
    ∀ (Q' : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))) (e : ℕ),
      LiesOver C K (.inl Q') (.inl P) e → ∃ μk ∈ μs, Q' = Q μk

/-- **C6a-3-D2. Distinctness** (class P's `place_distinct_P`'s conclusion, for every witnessed place): distinct
coprime factors name distinct places. -/
def DistinctBC (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W) (C : Curve) [Fact (Irreducible C.toPolyK)]
    [Fact (Irreducible (C.baseChange K).toPolyK)] (B : OrderBasis) : Prop :=
  ∀ (π : PQ) (w : Risch.GC.K.PlaceWK ℚ W₀), Risch.GC.K.checkPlaceK S₀ C B π w = true →
    ∀ (P : HeightOneSpectrum (Risch.GC.OC C)), Risch.GC.K.PlaceIs C w P.asIdeal →
    ∀ (μs : List (Poly K)), CPolynomial.toPoly (mapP w.μ) = (μs.map CPolynomial.toPoly).prod →
      (∀ a ∈ μs, ∀ b ∈ μs, a ≠ b → IsCoprime (CPolynomial.toPoly a) (CPolynomial.toPoly b)) →
    ∀ (πj : Poly K → Poly K),
      (∀ μk ∈ μs, μk.leadingCoeff = 1) → (∀ μk ∈ μs, Irreducible (CPolynomial.toPoly μk)) →
      (∀ μk ∈ μs, (πj μk).leadingCoeff = 1) → (∀ μk ∈ μs, Irreducible (CPolynomial.toPoly (πj μk))) →
      (∀ μk ∈ μs, nred μk (sevalQ μk 1 (πj μk) [mapP w.α]).head! = 0) →
    ∀ (Q : Poly K → HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))),
      (∀ μk ∈ μs, Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (πj μk)) (Q μk).asIdeal) →
    ∀ {μk μk' : Poly K}, μk ∈ μs → μk' ∈ μs → μk ≠ μk' → Q μk ≠ Q μk'

/-- **C6a-3-D3. `bcSupp`**: a ℚ-support base-changed to `NF P` (P8's `supportPK` body, over any `s`): each finite
fibre's `π` and each place's `μ` factored over `NF P`, with `sepFK`'s separators; the fibre at infinity over `x`. -/
def bcSupp (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    (C : Curve) (mc mci : MaxCert) (s : Risch.GC.K.WSuppK ℚ W₀) : Risch.GC.K.WSuppK (NF P) Unit :=
  let Fs := F P
  let S : IrrCertSystem (NF P) Unit := Fs.toIrrCert
  let n := C.n
  let m0 := zeroOnK s
  let πI := (b2_facs Fs (mapP s.inf.π)).headD pXK
  ⟨(b2_G S Fs (sepFK Fs n (MaxCert.bc mc)) (s.fins.zip m0.fin)).map Prod.fst,
    ⟨πI, (b2_H S Fs (s.inf, m0.inf) πI).map Prod.fst, sepFK Fs n (MaxCert.bc mci) (s.inf, m0.inf) πI⟩⟩

end Risch.GC.C6a
