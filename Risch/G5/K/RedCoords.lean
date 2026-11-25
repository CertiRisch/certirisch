import Risch.G5.K.Points
import Risch.G5.RedCoords

/-!
# K0-3: G5c milestone 2 (C2-br, step 3) over `K`: coordinates on `R = K[x, y]/(yⁿ − f)`

* `inR_iff_mkK`: `InRK C z b` says `z` is the class of `Σ bₖ Yᵏ`.
* `inR_uniqueK`: coordinates are unique (`deg < n`).
* `exists_inR_OCK`: under Bézout every element of `OC C` has coordinates (P3a, `inR_of_regularK`).
* `isProdRep_of_inRK` / `isProdRep_toKKσ`: the coordinates of a product represent the product of the
  coordinates modulo `Yⁿ − f`, over `K` and over `𝕂` (coefficients through `embσ σ₀`).
* `evKσ_prod`: Appendix D.5's `evKσ` at `embσ σ₀` (`main`'s `evK`) is multiplicative.

`main`'s `sumCX_map` (any rings) and `RedMul` (any field) are reused.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open Polynomial CompPoly IsDedekindDomain

variable (C : Curve K) [Fact (Irreducible C.toPolyK)]

local notation "ιK" => algebraMap K[X] (RatFunc K)

lemma inR_iff_mkK (z : FF C) (b : Fin C.n → K[X]) :
    InRK C z b ↔ z = AdjoinRoot.mk C.toPolyK ((G5.sumCX b).map ιK) := by
  unfold InRK
  rw [G5.sumCX, Polynomial.map_sum, map_sum]
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, map_mul,
    map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  rfl

omit [Fact (Irreducible C.toPolyK)] in
lemma toPolyK_eqK {f : Poly K} (hf : Risch.GC.K.superF C = some f) :
    C.toPolyK = ((X : (K[X])[X]) ^ C.n - Polynomial.C (CPolynomial.toPoly f)).map ιK := by
  rw [Curve.toPolyK, toPoly_of_superFK C hf]

omit [Fact (Irreducible C.toPolyK)] in
lemma natDegree_toPolyKK {f : Poly K} (hf : Risch.GC.K.superF C = some f) :
    C.toPolyK.natDegree = C.n := by
  rw [toPolyK_eqK C hf, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
    natDegree_X_pow_sub_C]

/-- **Coordinates are unique.** -/
lemma inR_uniqueK {f : Poly K} (hf : Risch.GC.K.superF C = some f) {z : FF C}
    {b b' : Fin C.n → K[X]} (h : InRK C z b) (h' : InRK C z b') : b = b' := by
  rw [inR_iff_mkK] at h h'
  have hd : C.toPolyK ∣ (G5.sumCX b).map ιK - (G5.sumCX b').map ιK := by
    rw [← AdjoinRoot.mk_eq_mk]; exact h.symm.trans h'
  have hB : (G5.sumCX b).map ιK - (G5.sumCX b').map ιK = 0 := by
    by_contra hne
    have h1 := natDegree_le_of_dvd hd hne
    have h2 : ((G5.sumCX b).map ιK - (G5.sumCX b').map ιK).natDegree ≤ C.n - 1 := by
      rw [G5.sumCX_map, G5.sumCX_map, G5.sumCX, G5.sumCX, ← Finset.sum_sub_distrib]
      exact natDegree_sum_le_of_forall_le _ _ fun i _ => by
        rw [← sub_mul, ← C_sub]
        exact (natDegree_C_mul_X_pow_le _ _).trans (by have := i.2; omega)
    rw [natDegree_toPolyKK C hf] at h1
    have hn : 2 ≤ C.n := two_le_n_of_superFK hf
    omega
  rw [sub_eq_zero, G5.sumCX_map, G5.sumCX_map] at hB
  funext k
  have := congrArg (fun P => P.coeff k) hB
  simp only [G5.sumCX_coeff] at this
  exact IsFractionRing.injective K[X] (RatFunc K) this

/-- **Under Bézout, every element of `OC C` has coordinates.** -/
lemma exists_inR_OCK {f : Poly K} (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (a : Risch.GC.K.OC C) :
    ∃ b : Fin C.n → K[X], InRK C (a : FF C) b :=
  inR_of_regularK C f hf gw hgw _ fun v => by
    show v.valuation (FF C) (algebraMap (Risch.GC.K.OC C) (FF C) a) ≤ 1
    exact HeightOneSpectrum.valuation_le_one v a

/-- **The coordinates of a product represent the product of the coordinates.** -/
lemma isProdRep_of_inRK {f : Poly K} (hf : Risch.GC.K.superF C = some f) {z₁ z₂ : FF C}
    {b₁ b₂ b₃ : Fin C.n → K[X]} (h₁ : InRK C z₁ b₁) (h₂ : InRK C z₂ b₂) (h₃ : InRK C (z₁ * z₂) b₃) :
    G5.IsProdRep C.n (CPolynomial.toPoly f) b₁ b₂ b₃ := by
  rw [inR_iff_mkK] at h₁ h₂ h₃
  have hd : C.toPolyK ∣ ((G5.sumCX b₁ * G5.sumCX b₂ - G5.sumCX b₃).map ιK) := by
    rw [← AdjoinRoot.mk_eq_zero, Polynomial.map_sub, Polynomial.map_mul, map_sub, map_mul, ← h₁,
      ← h₂, ← h₃, sub_self]
  rw [toPolyK_eqK C hf] at hd
  exact (Polynomial.map_dvd_map _ (IsFractionRing.injective K[X] (RatFunc K))
    (monic_X_pow_sub_C _ (by have := two_le_n_of_superFK hf; omega))).1 hd

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- … and over `𝕂`, coefficients through `embσ σ₀`. -/
lemma isProdRep_toKKσ (σ₀ : K →+* ℚ_[p]) {n : ℕ} {F : K[X]} {b₁ b₂ b₃ : Fin n → K[X]}
    (h : G5.IsProdRep n F b₁ b₂ b₃) :
    G5.IsProdRep n (toKKσ σ₀ F) (fun k => toKKσ σ₀ (b₁ k)) (fun k => toKKσ σ₀ (b₂ k))
      (fun k => toKKσ σ₀ (b₃ k)) := by
  have := Polynomial.map_dvd (Polynomial.mapRingHom (embσ σ₀)) h
  unfold G5.IsProdRep
  simp only [toKKσ]
  simpa only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, G5.sumCX_map, coe_mapRingHom] using this

omit [Fact (Irreducible C.toPolyK)] in
/-- `main`'s `evK_prod`: Appendix D.5's `evKσ` at `embσ σ₀` is multiplicative on a point. -/
lemma evKσ_prod (σ₀ : K →+* ℚ_[p]) {n : ℕ} {F : K[X]} {b₁ b₂ b₃ : Fin n → K[X]}
    (h : G5.IsProdRep n F b₁ b₂ b₃) (ξ η : 𝕂) (hη : η ^ n = (toKKσ σ₀ F).eval ξ) :
    evKσ (embσ σ₀) b₃ ξ η = evKσ (embσ σ₀) b₁ ξ η * evKσ (embσ σ₀) b₂ ξ η := by
  obtain ⟨q, hq⟩ := isProdRep_toKKσ σ₀ h
  have := congrArg (fun P => P.eval₂ (Polynomial.evalRingHom ξ) η) hq
  simp only [eval₂_sub, eval₂_mul, eval₂_X_pow, eval₂_C, coe_evalRingHom, hη, sub_self,
    zero_mul] at this
  simp only [G5.sumCX, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow, coe_evalRingHom] at this
  simp only [evKσ, ← Polynomial.eval_map]
  exact (sub_eq_zero.1 this).symm

end Risch.G5.K
