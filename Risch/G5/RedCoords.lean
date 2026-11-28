import Risch.G5.RedMul
import Risch.G5.IntBasis
import Risch.G5.Base.RedCoords
import Risch.G5.K.RedCoords
import Risch.K0.G5Compat

/-!
# G5c milestone 2 (C2-br): coordinates on `R = ℚ[x, y]/(yⁿ − f)`

* `Risch.G5.K.inR_iff_mkK`: `InR C z b` says `z` is the class of `Σ bₖ Yᵏ`.
* `inR_unique`: coordinates are unique (`deg < n`).
* `exists_inR_OC`: under Bézout every element of `OC C` has coordinates (P3a, `inR_of_regular`).
* `isProdRep_of_inR` / `isProdRep_toKK`: the coordinates of a product represent the product of the
  coordinates modulo `Yⁿ − f`, over `ℚ` and over `𝕂`.
* `evK`: the value `Σ bₖ(ξ)ηᵏ` at a point of `C` over `𝕂`; it is multiplicative (`evK_prod`).
-/

namespace Risch.G5

open Polynomial Risch.GC CompPoly IsDedekindDomain

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

local notation "ιK" => algebraMap ℚ[X] (RatFunc ℚ)

omit [Fact (Irreducible C.toPolyK)] in
lemma toPolyK_eq {f : PQ} (hf : superF C = some f) :
    C.toPolyK = ((X : (ℚ[X])[X]) ^ C.n - Polynomial.C (CPolynomial.toPoly f)).map ιK :=
  Risch.G5.K.toPolyK_eqK C hf

omit [Fact (Irreducible C.toPolyK)] in
lemma natDegree_toPolyK {f : PQ} (hf : superF C = some f) : C.toPolyK.natDegree = C.n :=
  Risch.G5.K.natDegree_toPolyKK C hf

/-- **Coordinates are unique.** -/
lemma inR_unique {f : PQ} (hf : superF C = some f) {z : FF C} {b b' : Fin C.n → ℚ[X]}
    (h : InR C z b) (h' : InR C z b') : b = b' :=
  Risch.G5.K.inR_uniqueK C hf h h'

/-- **Under Bézout, every element of `OC C` has coordinates.** -/
lemma exists_inR_OC {f : PQ} (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (a : OC C) :
    ∃ b : Fin C.n → ℚ[X], InR C (a : FF C) b :=
  Risch.G5.K.exists_inR_OCK C hf ⟨gw.s, gw.t⟩ hgw a

/-- **The coordinates of a product represent the product of the coordinates.** -/
lemma isProdRep_of_inR {f : PQ} (hf : superF C = some f) {z₁ z₂ : FF C}
    {b₁ b₂ b₃ : Fin C.n → ℚ[X]} (h₁ : InR C z₁ b₁) (h₂ : InR C z₂ b₂) (h₃ : InR C (z₁ * z₂) b₃) :
    IsProdRep C.n (CPolynomial.toPoly f) b₁ b₂ b₃ :=
  Risch.G5.K.isProdRep_of_inRK C hf h₁ h₂ h₃

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- … and over `𝕂`. -/
lemma isProdRep_toKK {n : ℕ} {F : ℚ[X]} {b₁ b₂ b₃ : Fin n → ℚ[X]} (h : IsProdRep n F b₁ b₂ b₃) :
    IsProdRep n (toKK (p := p) F) (fun k => toKK (p := p) (b₁ k)) (fun k => toKK (p := p) (b₂ k))
      (fun k => toKK (p := p) (b₃ k)) := by
  simpa [Risch.K0.G5C.toKKσ_eq] using Risch.G5.K.isProdRep_toKKσ (Risch.G5.K.embσ (algebraMap ℚ ℚ_[p])) h

/-- The value of `Σ bₖ yᵏ` at a point `(ξ, η)` over `𝕂`. -/
noncomputable def evK {n : ℕ} (b : Fin n → ℚ[X]) (ξ η : 𝕂) : 𝕂 :=
  ∑ k : Fin n, (toKK (p := p) (b k)).eval ξ * η ^ (k : ℕ)

omit [Fact (Irreducible C.toPolyK)] in
lemma evK_prod {n : ℕ} {F : ℚ[X]} {b₁ b₂ b₃ : Fin n → ℚ[X]} (h : IsProdRep n F b₁ b₂ b₃)
    (ξ η : 𝕂) (hη : η ^ n = (toKK (p := p) F).eval ξ) :
    evK (p := p) b₃ ξ η = evK (p := p) b₁ ξ η * evK (p := p) b₂ ξ η := by
  obtain ⟨q, hq⟩ := isProdRep_toKK (p := p) h
  have := congrArg (fun P => P.eval₂ (Polynomial.evalRingHom ξ) η) hq
  simp only [eval₂_sub, eval₂_mul, eval₂_X_pow, eval₂_C, coe_evalRingHom, hη, sub_self,
    zero_mul] at this
  simp only [sumCX, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow, coe_evalRingHom] at this
  exact (sub_eq_zero.1 this).symm

end Risch.G5
