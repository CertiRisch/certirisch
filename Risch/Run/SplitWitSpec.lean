import Risch.Run.GcdWitSpec
import Risch.Rde.IPP

/-!
# The squarefree-part producer and normality in the primitive case (ADR 0005 P10c, row 1)

* `squarefree_div_gcd_derivative`: `d / gcd(d, d')` is squarefree (any field).
* `isNormalPoly_of_squarefree_prim`: in a primitive extension with no new constants (the model),
  a squarefree polynomial is normal: an irreducible common factor of `s` and `Ds` would be
  special, hence constant.
-/

namespace Risch.Run

open Polynomial Risch.Rde
open scoped Differential

/-- **The squarefree part is squarefree.** -/
theorem squarefree_div_gcd_derivative {F : Type*} [Field F] [DecidableEq F] (d : F[X])
    (hd : d ≠ 0) : Squarefree (d / EuclideanDomain.gcd d (derivative d)) := by
  set g := EuclideanDomain.gcd d (derivative d)
  have hg0 : g ≠ 0 := fun h => hd (EuclideanDomain.gcd_eq_zero_iff.mp h).1
  have hds : d = g * (d / g) :=
    (EuclideanDomain.mul_div_cancel' hg0 (EuclideanDomain.gcd_dvd_left _ _)).symm
  have hs0 : d / g ≠ 0 := fun h => hd (by rw [hds, h, mul_zero])
  rw [squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hs0]
  intro π hπ hπ2'
  have hπ2 : π ^ 2 ∣ d / g := by rwa [sq]
  have hsd : d / g ∣ d := ⟨g, by rw [mul_comm]; exact hds⟩
  have hfin : FiniteMultiplicity π d := FiniteMultiplicity.of_not_isUnit hπ.not_isUnit hd
  obtain ⟨e, hde, -⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  set k := multiplicity π d
  have hk : 2 ≤ k := hfin.le_multiplicity_of_pow_dvd (hπ2.trans hsd)
  -- `π^(k-1)` divides `d'`, hence `g`
  have hder : π ^ (k - 1) ∣ derivative d := by
    rw [hde, derivative_mul, derivative_pow]
    have e1 : π ^ k = π ^ (k - 1) * π := by rw [← pow_succ]; congr 1; omega
    exact dvd_add (Dvd.intro (C (k : F) * derivative π * e) (by ring))
      (Dvd.intro (π * derivative e) (by rw [e1]; ring))
  have hpd : π ^ (k - 1) ∣ d := (pow_dvd_pow π (Nat.sub_le k 1)).trans ⟨e, hde⟩
  have hg : π ^ (k - 1) ∣ g := EuclideanDomain.dvd_gcd hpd hder
  have : π ^ (k + 1) ∣ d := by
    rw [hds, show k + 1 = (k - 1) + 2 by omega, pow_add]
    exact mul_dvd_mul hg hπ2
  exact hfin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self k) this

section Prim

variable {k : Type*} [Field k] [CharZero k] [Differential k]

local notation "𝒟" η => Differential.implicitDeriv η

/-- **Squarefree is normal in the primitive case** (no new constants): an irreducible common
factor `π` of `s` and `Ds` divides `Dπ` (as `π ∤ s/π`), so it is special, hence constant. -/
theorem isNormalPoly_of_squarefree_prim (η₀ : k) (hnc : ModelNoNewConstants (C η₀)) {s : k[X]}
    (hs : Squarefree s) : IsNormalPoly (C η₀) s := by
  have hs0 : s ≠ 0 := hs.ne_zero
  refine isCoprime_of_irreducible_dvd (fun h => hs0 h.1) fun π hπ hπs hπD => ?_
  obtain ⟨r, rfl⟩ := hπs
  have hπr : ¬ π ∣ r := fun ⟨r', hr'⟩ => hπ.not_isUnit (hs π (⟨r', by rw [hr']; ring⟩))
  have hD : (𝒟 (C η₀)) (π * r) = (𝒟 (C η₀)) π * r + π * (𝒟 (C η₀)) r := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  rw [hD] at hπD
  have h1 : π ∣ (𝒟 (C η₀)) π * r := (dvd_add_left (dvd_mul_right π _)).mp hπD
  have hsp : IsSpecialPoly (C η₀) π := (hπ.prime.dvd_or_dvd h1).resolve_right hπr
  have hdeg := natDegree_eq_zero_of_isSpecialPoly_prim η₀ hnc hπ.ne_zero hsp
  exact hπ.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr
    (by rw [degree_eq_natDegree hπ.ne_zero, hdeg]; rfl))

end Prim

end Risch.Run
