import Risch.G5.RedMul
import Risch.G5.IntBasis

/-!
# G5c milestone 2 (C2-br): coordinates on `R = ℚ[x, y]/(yⁿ − f)`

* `inR_iff_mk`: `InR C z b` says `z` is the class of `Σ bₖ Yᵏ`.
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

lemma inR_iff_mk (z : FF C) (b : Fin C.n → ℚ[X]) :
    InR C z b ↔ z = AdjoinRoot.mk C.toPolyK ((sumCX b).map ιK) := by
  unfold InR
  rw [sumCX, Polynomial.map_sum, map_sum]
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, map_mul,
    map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  rfl

omit [Fact (Irreducible C.toPolyK)] in
lemma toPolyK_eq {f : PQ} (hf : superF C = some f) :
    C.toPolyK = ((X : (ℚ[X])[X]) ^ C.n - Polynomial.C (CPolynomial.toPoly f)).map ιK := by
  rw [Curve.toPolyK, toPoly_of_superF C hf]

omit [Fact (Irreducible C.toPolyK)] in
lemma natDegree_toPolyK {f : PQ} (hf : superF C = some f) : C.toPolyK.natDegree = C.n := by
  rw [toPolyK_eq C hf, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
    natDegree_X_pow_sub_C]

lemma sumCX_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ} (b : Fin n → R) :
    (sumCX b).map φ = sumCX (fun k => φ (b k)) := by
  simp only [sumCX, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X]

/-- **Coordinates are unique.** -/
lemma inR_unique {f : PQ} (hf : superF C = some f) {z : FF C} {b b' : Fin C.n → ℚ[X]}
    (h : InR C z b) (h' : InR C z b') : b = b' := by
  rw [inR_iff_mk] at h h'
  have hd : C.toPolyK ∣ (sumCX b).map ιK - (sumCX b').map ιK := by
    rw [← AdjoinRoot.mk_eq_mk]; exact h.symm.trans h'
  have hB : (sumCX b).map ιK - (sumCX b').map ιK = 0 := by
    by_contra hne
    have h1 := natDegree_le_of_dvd hd hne
    have h2 : ((sumCX b).map ιK - (sumCX b').map ιK).natDegree ≤ C.n - 1 := by
      rw [sumCX_map, sumCX_map, sumCX, sumCX, ← Finset.sum_sub_distrib]
      exact natDegree_sum_le_of_forall_le _ _ fun i _ => by
        rw [← sub_mul, ← C_sub]
        exact (natDegree_C_mul_X_pow_le _ _).trans (by have := i.2; omega)
    rw [natDegree_toPolyK C hf] at h1
    have hn : 2 ≤ C.n := two_le_n_of_superF hf
    omega
  rw [sub_eq_zero, sumCX_map, sumCX_map] at hB
  funext k
  have := congrArg (fun P => P.coeff k) hB
  simp only [sumCX_coeff] at this
  exact IsFractionRing.injective ℚ[X] (RatFunc ℚ) this

/-- **Under Bézout, every element of `OC C` has coordinates.** -/
lemma exists_inR_OC {f : PQ} (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (a : OC C) :
    ∃ b : Fin C.n → ℚ[X], InR C (a : FF C) b :=
  inR_of_regular C f hf gw hgw _ fun v => by
    show v.valuation (FF C) (algebraMap (OC C) (FF C) a) ≤ 1
    exact HeightOneSpectrum.valuation_le_one v a

/-- **The coordinates of a product represent the product of the coordinates.** -/
lemma isProdRep_of_inR {f : PQ} (hf : superF C = some f) {z₁ z₂ : FF C}
    {b₁ b₂ b₃ : Fin C.n → ℚ[X]} (h₁ : InR C z₁ b₁) (h₂ : InR C z₂ b₂) (h₃ : InR C (z₁ * z₂) b₃) :
    IsProdRep C.n (CPolynomial.toPoly f) b₁ b₂ b₃ := by
  rw [inR_iff_mk] at h₁ h₂ h₃
  have hd : C.toPolyK ∣ ((sumCX b₁ * sumCX b₂ - sumCX b₃).map ιK) := by
    rw [← AdjoinRoot.mk_eq_zero, Polynomial.map_sub, Polynomial.map_mul, map_sub, map_mul, ← h₁,
      ← h₂, ← h₃, sub_self]
  rw [toPolyK_eq C hf] at hd
  exact (Polynomial.map_dvd_map _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))
    (monic_X_pow_sub_C _ (by have := two_le_n_of_superF hf; omega))).1 hd

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- … and over `𝕂`. -/
lemma isProdRep_toKK {n : ℕ} {F : ℚ[X]} {b₁ b₂ b₃ : Fin n → ℚ[X]} (h : IsProdRep n F b₁ b₂ b₃) :
    IsProdRep n (toKK (p := p) F) (fun k => toKK (p := p) (b₁ k)) (fun k => toKK (p := p) (b₂ k))
      (fun k => toKK (p := p) (b₃ k)) := by
  have := Polynomial.map_dvd (Polynomial.mapRingHom (algebraMap ℚ (PadicAlgCl p))) h
  unfold IsProdRep
  simp only [toKK]
  simpa only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, sumCX_map, coe_mapRingHom] using this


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
