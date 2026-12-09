import Risch.AlgC.M4.B2

/-!
# ADR 0062 P2, I8: check (i), computable (§2.22)

`checkIK R u a d` (`u` is `p`-integral and `u − (T − a)ᵈ ≡ 0 mod p`) is T1's `CheckI R u a d`, both ways, at an
integral `a` (`checkIK_iff`), through the residue map on `σ`'s integral subring (`intSub`, `resHom`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P2

open Polynomial Risch.GC.K Risch.G5.K CompPoly
open Risch.GC (pXK pCK)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

noncomputable section Res

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ)

/-- The `p`-integral elements of `K` at `σ`. -/
def intSub (σ : K →+* ℚ_[R.p]) : Subring K := (PadicInt.subring R.p).comap σ

include hR in
lemma mem_intSub {a : K} : a ∈ intSub R σ ↔ R.isInt a = true := by
  rw [hR.isInt_iff]; rfl

/-- `σ` into `ℤ_p` on the integral elements. -/
def toZp (σ : K →+* ℚ_[R.p]) : intSub R σ →+* ℤ_[R.p] where
  toFun x := ⟨σ x, x.2⟩
  map_one' := Subtype.ext (by rw [PadicInt.coe_one]; exact map_one σ)
  map_mul' x y := Subtype.ext (map_mul σ (x : K) y)
  map_zero' := Subtype.ext (by rw [PadicInt.coe_zero]; exact map_zero σ)
  map_add' x y := Subtype.ext (map_add σ (x : K) y)

/-- The residue map on the integral elements. -/
def resHom (σ : K →+* ℚ_[R.p]) : intSub R σ →+* ZMod R.p := PadicInt.toZMod.comp (toZp R σ)

include hR in
lemma resHom_apply (x : intSub R σ) : resHom R σ x = R.res x := hR.res_eq _ x.2

include hR in
lemma res_zero : R.res 0 = 0 := (isInt_zero_res_zeroσ R hR).2

include hR in
/-- For a polynomial with integral coefficients, `resPoly` is the map by the residue hom. -/
lemma resPoly_map (q : (intSub R σ)[X]) :
    resPoly R (q.map (intSub R σ).subtype) = q.map (resHom R σ) := by
  ext i
  rw [coeff_resPoly R (res_zero R hR), coeff_map, coeff_map, Subring.subtype_apply, resHom_apply R hR]

end Res

/-- **Check (i), computable.** `u` is `p`-integral and `u ≡ (T − a)ᵈ (mod p)`. -/
def checkIK (R : DegOnePrime K) (u : Poly K) (a : K) (d : ℕ) : Bool :=
  polyIntK R u && polyZeroK R (u - (pXK - pCK a) ^ d)

lemma polyIntK_iff (R : DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) (u : Poly K) :
    polyIntK R u = true ↔ ∀ i, R.isInt ((CPolynomial.toPoly u).coeff i) = true := by
  rw [polyIntK, List.all_eq_true]
  constructor
  · intro h i
    by_cases hi : i ≤ u.natDegree
    · have := h i (List.mem_range.2 (by omega))
      rwa [pIntK, CPolynomial.coeff_toPoly] at this
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [CPolynomial.toPoly_natDegree]; omega)]
      exact (isInt_zero_res_zeroσ R hR).1
  · intro h i _
    rw [pIntK, CPolynomial.coeff_toPoly]; exact h i

lemma polyZeroK_iff (R : DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) (u : Poly K) :
    polyZeroK R u = true ↔ ∀ i, R.isInt ((CPolynomial.toPoly u).coeff i) = true ∧
      R.res ((CPolynomial.toPoly u).coeff i) = 0 := by
  rw [polyZeroK, List.all_eq_true]
  constructor
  · intro h i
    by_cases hi : i ≤ u.natDegree
    · have := h i (List.mem_range.2 (by omega))
      rw [pZeroK, Bool.and_eq_true, beq_iff_eq, CPolynomial.coeff_toPoly] at this
      exact this
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [CPolynomial.toPoly_natDegree]; omega)]
      exact isInt_zero_res_zeroσ R hR
  · intro h i _
    rw [pZeroK, Bool.and_eq_true, beq_iff_eq, CPolynomial.coeff_toPoly]
    exact h i

/-- **I8.** The computable check (i) is `CheckI`, at an integral `a`. -/
theorem checkIK_iff (R : DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ)
    (u : Poly K) {a : K} (ha : R.isInt a = true) (d : ℕ) :
    checkIK R u a d = true ↔ CheckI R (CPolynomial.toPoly u) a d := by
  classical
  set O := intSub R σ
  have hint : ∀ i, R.isInt ((CPolynomial.toPoly u).coeff i) = true → (CPolynomial.toPoly u).coeff i ∈ O :=
    fun i h => (mem_intSub R hR).2 h
  let a' : O := ⟨a, (mem_intSub R hR).2 ha⟩
  let q0 : O[X] := (X - C a') ^ d
  have hq0 : q0.map O.subtype = CPolynomial.toPoly ((pXK - pCK a) ^ d) := by
    simp [q0, a', pXK, pCK, CPolynomial.toPoly_pow, CPolynomial.toPoly_sub, CPolynomial.X_toPoly,
      CPolynomial.C_toPoly, Polynomial.map_pow, Polynomial.map_sub]
  have hres0 : q0.map (resHom R σ) = (X - C (R.res a)) ^ d := by
    simp [q0, Polynomial.map_pow, Polynomial.map_sub, resHom_apply R hR, a']
  rw [checkIK, Bool.and_eq_true, polyIntK_iff R hR, polyZeroK_iff R hR, CheckI]
  constructor
  · rintro ⟨hu, hz⟩
    refine ⟨hu, ?_⟩
    have hsub : (↑(CPolynomial.toPoly u).coeffs : Set K) ⊆ O := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hx
      exact hint i (hu i)
    let q := (CPolynomial.toPoly u).toSubring O hsub
    have hq : q.map O.subtype = CPolynomial.toPoly u := Polynomial.map_toSubring _ _ _
    rw [← hq, resPoly_map R hR, ← hres0]
    ext i
    rw [coeff_map, coeff_map, ← sub_eq_zero, ← map_sub, ← coeff_sub, resHom_apply R hR]
    have := (hz i).2
    rwa [CPolynomial.toPoly_sub, ← hq, ← hq0, ← Polynomial.map_sub, coeff_map] at this
  · rintro ⟨hu, hr⟩
    refine ⟨hu, fun i => ?_⟩
    have hsub : (↑(CPolynomial.toPoly u).coeffs : Set K) ⊆ O := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hx
      exact hint i (hu i)
    let q := (CPolynomial.toPoly u).toSubring O hsub
    have hq : q.map O.subtype = CPolynomial.toPoly u := Polynomial.map_toSubring _ _ _
    rw [← hq, resPoly_map R hR, ← hres0] at hr
    rw [CPolynomial.toPoly_sub, ← hq, ← hq0, ← Polynomial.map_sub, coeff_map]
    refine ⟨(mem_intSub R hR).1 ((q - q0).coeff i).2, ?_⟩
    rw [Subring.subtype_apply, ← resHom_apply R hR, ← coeff_map, Polynomial.map_sub, hr, sub_self, coeff_zero]

end Risch.AlgC.M4.P2
