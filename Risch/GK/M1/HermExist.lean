import Risch.AlgC.M1.HermExist

/-!
# ADR 0065 GK group 3 (over a field `K`): ADR 0054 stage P4 (M1-S7): Hermite reduction exists for `D_k h = h′ + (k T′/(nT)) h`

Ported from `Risch/AlgC/M1/HermExist.lean` (ADR 0065 §28.49, route R): only the declarations in the closure of class
C's class C's old ℚ run (`integrateMCc`, removed in ADR 0065 §28.59) and its completeness proof that are specific to `ℚ`, with a constant field `K` for `ℚ`; same
bodies and proofs, the generic twins (`Risch.GC.K`) in place of the ℚ lemmas. The ℚ file is unchanged. Its original
description follows.

The squarefree part `F / gcd(F, F′)` contains every prime of `F` and is squarefree
(`prime_dvd_sq`, `squarefree_sq`). Horowitz–Ostrogradsky for the twisted derivation: with `Rd`
squarefree, containing every prime of `Hd` and of the squarefree `T`, the map
`(H, R) ↦ numerator of D_k(H/Hd) + R/Rd` on `deg H < deg Hd`, `deg R < deg Rd` is injective
(`herm_kernel`: a pole of order `m` of `H/Hd` at a prime `V` gives one of order `m + 1`, coefficient
`(k t − n m)·V′ ≠ 0` mod `V`), hence bijective onto polynomials of degree `< deg Hd + deg Rd`
(`hermL_surjective`).
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.M1.SqfPart

open Risch.GC.K

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open Polynomial

/-- The squarefree part `F / gcd(F, F′)`. -/
noncomputable def sq (F : K[X]) : K[X] := F / normalize (EuclideanDomain.gcd F (derivative F))

lemma sq_mul_gcd {F : K[X]} (hF : F ≠ 0) :
    sq F * normalize (EuclideanDomain.gcd F (derivative F)) = F := by
  have hG : normalize (EuclideanDomain.gcd F (derivative F)) ≠ 0 := by
    rw [Ne, normalize_eq_zero]; exact fun h0 => hF (EuclideanDomain.gcd_eq_zero_iff.1 h0).1
  rw [mul_comm, sq]
  exact EuclideanDomain.mul_div_cancel' hG (normalize_dvd_iff.2 (EuclideanDomain.gcd_dvd_left _ _))

lemma deriv_pow_mul (V B : K[X]) (e : ℕ) (he : 1 ≤ e) :
    derivative (V ^ e * B) = V ^ (e - 1) * ((e : K[X]) * derivative V * B + V * derivative B) := by
  obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
  rw [derivative_mul, derivative_pow]
  simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]
  ring

lemma not_dvd_derivative {V : K[X]} (hV : Prime V) : ¬ V ∣ derivative V := by
  intro h
  have h0 : V ≠ 0 := hV.ne_zero
  have hdeg : 0 < V.natDegree := by
    by_contra h'
    have : V = Polynomial.C (V.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
    exact hV.not_isUnit (this ▸ isUnit_C.2 (isUnit_iff_ne_zero.2 (by
      intro hc; apply h0; rw [this, hc, map_zero])))
  have hd0 : derivative V ≠ 0 := by
    intro hd
    have := natDegree_eq_zero_of_derivative_eq_zero hd
    omega
  have := Polynomial.natDegree_le_of_dvd h hd0
  have := Polynomial.natDegree_derivative_lt (p := V) (by omega)
  omega

/-- Every prime factor of `F` divides `F / gcd(F, F′)`. -/
theorem prime_dvd_sq {F V : K[X]} (hF : F ≠ 0) (hV : Prime V) (hVF : V ∣ F) : V ∣ sq F := by
  have hfin := FiniteMultiplicity.of_not_isUnit hV.not_unit hF
  obtain ⟨B, hFB, hVB⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  set e := multiplicity V F with he
  have he1 : 1 ≤ e := by
    rw [he]; exact Nat.one_le_iff_ne_zero.2 ((multiplicity_ne_zero hfin).2 hVF)
  by_contra hS
  have hG : V ^ e ∣ normalize (EuclideanDomain.gcd F (derivative F)) :=
    hV.pow_dvd_of_dvd_mul_left e hS (by rw [sq_mul_gcd hF]; exact ⟨B, hFB⟩)
  have hd : V ^ e ∣ derivative F :=
    hG.trans (normalize_dvd_iff.2 (EuclideanDomain.gcd_dvd_right _ _))
  rw [hFB, deriv_pow_mul V B e he1] at hd
  have hd' : V ∣ (e : K[X]) * derivative V * B + V * derivative B := by
    have : V ^ e = V ^ (e - 1) * V := by rw [← pow_succ, Nat.sub_add_cancel he1]
    rw [this] at hd
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ hV.ne_zero)).1 hd
  have h1 : V ∣ (e : K[X]) * derivative V * B := (dvd_add_left (dvd_mul_right V _)).1 hd'
  rcases hV.dvd_or_dvd h1 with h2 | h2
  · rcases hV.dvd_or_dvd h2 with h3 | h3
    · apply hV.not_isUnit
      exact isUnit_of_dvd_unit h3 (by
        rw [← map_natCast Polynomial.C]
        exact isUnit_C.2 (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (by omega))))
    · exact not_dvd_derivative hV h3
  · exact hVB h2

/-- `F / gcd(F, F′)` is squarefree. -/
theorem squarefree_sq {F : K[X]} (hF : F ≠ 0) : Squarefree (sq F) := by
  intro y hy
  by_contra hyu
  have hS0 : sq F ≠ 0 := fun h0 => hF (by rw [← sq_mul_gcd hF, h0, zero_mul])
  have hy0 : y ≠ 0 := fun h0 => hS0 (by rw [h0, zero_mul] at hy; exact zero_dvd_iff.1 hy)
  obtain ⟨V, hVirr, hVy⟩ := WfDvdMonoid.exists_irreducible_factor hyu hy0
  have hV : Prime V := hVirr.prime
  have hVV : V * V ∣ sq F := (mul_dvd_mul hVy hVy).trans hy
  have hVF : V ∣ F := (dvd_mul_right V V).trans (hVV.trans ⟨_, (sq_mul_gcd hF).symm⟩)
  have hfin := FiniteMultiplicity.of_not_isUnit hV.not_isUnit hF
  obtain ⟨B, hFB, hVB⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  set e := multiplicity V F with he
  have he1 : 1 ≤ e := by rw [he]; exact Nat.one_le_iff_ne_zero.2 ((multiplicity_ne_zero hfin).2 hVF)
  have hd : V ^ (e - 1) ∣ derivative F := by
    rw [hFB, deriv_pow_mul V B e he1]; exact dvd_mul_right _ _
  have hf : V ^ (e - 1) ∣ F := by
    rw [hFB]; exact (pow_dvd_pow V (Nat.sub_le e 1)).trans (dvd_mul_right _ _)
  have hG : V ^ (e - 1) ∣ normalize (EuclideanDomain.gcd F (derivative F)) :=
    dvd_normalize_iff.2 (EuclideanDomain.dvd_gcd hf hd)
  have hbig : V ^ (e + 1) ∣ F := by
    rw [← sq_mul_gcd hF]
    have : V ^ (e + 1) = (V * V) * V ^ (e - 1) := by
      rw [← pow_two, ← pow_add]; congr 1; omega
    rw [this]; exact mul_dvd_mul hVV hG
  have := hfin.le_multiplicity_of_pow_dvd hbig
  omega

open UniqueFactorizationMonoid in
/-- Every squarefree divisor of `F` divides `F / gcd(F, F′)`. -/
theorem dvd_sq_of_squarefree {F T : K[X]} (hF : F ≠ 0) (hT : Squarefree T) (hTF : T ∣ F) : T ∣ sq F := by
  have hS0 : sq F ≠ 0 := fun h0 => hF (by rw [← sq_mul_gcd hF, h0, zero_mul])
  have hT0 : T ≠ 0 := hT.ne_zero
  have h1 : T ∣ radical T := hT.isRadical.dvd_radical hT0
  have h2 : radical T ∣ radical F := radical_dvd_radical hTF hF
  have h3 : radical F ∣ sq F := by
    rw [radical_dvd_iff_primeFactors_subset hS0]
    intro x hx
    rw [mem_primeFactors] at hx ⊢
    have hxp : Prime x := prime_of_normalized_factor x hx
    have hxS : x ∣ sq F := prime_dvd_sq hF hxp (dvd_of_mem_normalizedFactors hx)
    obtain ⟨y, hy, hxy⟩ := exists_mem_normalizedFactors_of_dvd hS0 hxp.irreducible hxS
    have hxn : normalize x = x := normalize_normalized_factor x hx
    have hyn : normalize y = y := normalize_normalized_factor y hy
    have hxy' : normalize x = normalize y := normalize_eq_normalize hxy.dvd hxy.symm.dvd
    rw [← hxn, hxy', hyn]; exact hy
  exact h1.trans (h2.trans h3)

/-! ### Horowitz's map and the dimension count -/

end Risch.GK.M1.SqfPart
