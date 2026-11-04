import Risch.Run.Core2
import Risch.Run.SideSpec
import Risch.Run.GcdWitSpec
import Risch.Run.SplitWitSpec

/-!
# `unitTest` never fails on `Lvl n` (ADR 0005 P10c status 7, Appendix I v2 §4; core 2)
-/

namespace Risch.Run

open Polynomial
open scoped Differential

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [DecidableEq K]

/-- `eRed` on representatives is the Euclidean remainder. -/
theorem toPoly_eRed (RK e : Poly K) (hRK : RK ≠ 0) :
    (eRed RK e).toPoly = e.toPoly % RK.toPoly := CompPoly.CPolynomial.modU_toPoly _ _ hRK

/-- On `Lvl n`, a rational polynomial's monic part is read. -/
theorem readMonic_toK_isSome (n : ℕ) (Gq : Poly ℚ) : (readMonic (toK (Lvl n) Gq)).isSome := by
  unfold readMonic
  simp only
  rw [if_neg]
  · rfl
  · rw [Bool.not_eq_true, List.any_eq_false]
    intro c hc
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hc
    have hcoe : ∀ j, (toK (Lvl n) Gq).coeff j = ((Gq.coeff j : ℚ) : Lvl n) := fun j => by
      rw [CompPoly.CPolynomial.coeff_toPoly, toPoly_toK, Polynomial.coeff_map,
        ← CompPoly.CPolynomial.coeff_toPoly]; rfl
    have hlc : (toK (Lvl n) Gq).leadingCoeff = ((Gq.leadingCoeff : ℚ) : Lvl n) := by
      rw [CompPoly.CPolynomial.leadingCoeff_toPoly, toPoly_toK,
        Polynomial.leadingCoeff_map_of_injective (Rat.castHom (Lvl n)).injective,
        ← CompPoly.CPolynomial.leadingCoeff_toPoly]; rfl
    rw [hcoe, hlc, ← Rat.cast_div]
    show ¬ (lvlToRat n _).isNone = true
    rw [lvlToRat_ratCast]
    simp

/-- `(A + q·B) % q = A % q` for polynomials. -/
theorem add_mul_mod_left' {F : Type*} [Field F] (A B q : F[X]) : (A + q * B) % q = A % q := by
  rw [Polynomial.add_mod, EuclideanDomain.mod_eq_zero.mpr (dvd_mul_right _ _), add_zero]

/-- **`unitTest` never fails** over a field whose monic divisors of rational polynomials are
rational and read (generic form; `ℚ` itself, and `K` by core 2). -/
theorem unitTest_ne_fail_gen [CharZero K] [ToRat K]
    (hrat : ∀ R : Poly ℚ, R ≠ 0 → ∀ G : Poly K, G.leadingCoeff = 1 → G ∣ toK K R →
      ∃ Gq : Poly ℚ, G = toK K Gq)
    (hreadQ : ∀ Gq : Poly ℚ, (readMonic (toK K Gq)).isSome)
    (hread : ∀ (x : K) (q : ℚ), ToRat.toRat? x = some q → x = (q : K))
    (R : Poly ℚ) (hR : R.leadingCoeff = 1) (h1 : 1 ≤ R.natDegree)
    (c : Poly K) (hc : eRed (toK K R) c ≠ 0) : unitTest R c ≠ .fail := by
  set RK := toK (K) R with hRKdef
  have hR0' : R.toPoly ≠ 0 := fun h => by
    rw [CompPoly.CPolynomial.leadingCoeff_toPoly, h, Polynomial.leadingCoeff_zero] at hR
    exact zero_ne_one hR
  have hRKP : RK.toPoly = R.toPoly.map (Rat.castHom (K)) := toPoly_toK _ _
  have hRK0 : RK.toPoly ≠ 0 := by
    rw [hRKP]; exact (Polynomial.map_ne_zero_iff (Rat.castHom (K)).injective).mpr hR0'
  have hRK0' : RK ≠ 0 := fun h => hRK0 (by rw [h, CompPoly.CPolynomial.toPoly_zero])
  have hRKdeg : RK.toPoly.natDegree = R.natDegree := by
    rw [hRKP, Polynomial.natDegree_map_eq_of_injective (Rat.castHom (K)).injective,
      ← CompPoly.CPolynomial.natDegree_toPoly]
  have hcd : ¬ RK.toPoly ∣ c.toPoly := fun h => hc (CompPoly.CPolynomial.toPoly_injective (by
    rw [toPoly_eRed _ _ hRK0', CompPoly.CPolynomial.toPoly_zero]
    exact EuclideanDomain.mod_eq_zero.mpr h))
  obtain ⟨hbez, hass⟩ := xgcdUFuel_spec c RK _ c RK 1 0 0 1 (by ring) (by ring) (gcdWit_fuel c RK)
  set x := xgcdUFuel (c.val.size + RK.val.size + 1) c RK 1 0 0 1 with hxdef
  have hx0P : x.1.toPoly ≠ 0 := fun h => by
    rw [h] at hass
    exact hRK0 (EuclideanDomain.gcd_eq_zero_iff.mp
      ((associated_zero_iff_eq_zero _).mp hass.symm)).2
  have hx0 : x.1 ≠ 0 := fun h => hx0P (by rw [h, CompPoly.CPolynomial.toPoly_zero])
  have hgdvd : x.1.toPoly ∣ RK.toPoly := hass.dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
  have hgdvdc : x.1.toPoly ∣ c.toPoly := hass.dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
  unfold unitTest
  simp only [← hRKdef, ← hxdef]
  rw [if_neg hx0]
  split_ifs with hdeg hinv
  · exact fun h => by cases h
  · -- the checked inverse holds
    exfalso
    apply hinv
    have hdegP : x.1.toPoly.natDegree = 0 := by rw [← CompPoly.CPolynomial.natDegree_toPoly]; exact hdeg
    have hx1 : x.1.toPoly = Polynomial.C (x.1.coeff 0) := by
      rw [CompPoly.CPolynomial.coeff_toPoly]; exact Polynomial.eq_C_of_natDegree_eq_zero hdegP
    have hx00 : x.1.coeff 0 ≠ 0 := fun h => hx0P (by rw [hx1, h, map_zero])
    apply CompPoly.CPolynomial.toPoly_injective
    rw [toPoly_eRed _ _ hRK0', CompPoly.CPolynomial.toPoly_mul, toPoly_eRed _ _ hRK0',
      CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly, CompPoly.CPolynomial.toPoly_one]
    set y := Polynomial.C (x.1.coeff 0)⁻¹ * x.2.1.toPoly
    have hy : y % RK.toPoly = y + RK.toPoly * (-(y / RK.toPoly)) := by
      have := EuclideanDomain.mod_add_div y RK.toPoly; linear_combination this
    have hbezP : x.2.1.toPoly * c.toPoly + x.2.2.toPoly * RK.toPoly = x.1.toPoly := by
      have := congrArg CompPoly.CPolynomial.toPoly hbez
      rwa [CompPoly.CPolynomial.toPoly_add, CompPoly.CPolynomial.toPoly_mul,
        CompPoly.CPolynomial.toPoly_mul] at this
    have hcy : c.toPoly * y = 1 + RK.toPoly * (-(Polynomial.C (x.1.coeff 0)⁻¹ * x.2.2.toPoly)) := by
      simp only [y]
      have hCC : Polynomial.C (x.1.coeff 0)⁻¹ * Polynomial.C (x.1.coeff 0) = 1 := by
        rw [← Polynomial.C_mul, inv_mul_cancel₀ hx00, Polynomial.C_1]
      linear_combination (Polynomial.C (x.1.coeff 0)⁻¹) * hbezP + hCC + Polynomial.C (x.1.coeff 0)⁻¹ * hx1
    rw [hy, mul_add, show c.toPoly * (RK.toPoly * -(y / RK.toPoly)) =
      RK.toPoly * (-(c.toPoly * (y / RK.toPoly))) by ring, add_mul_mod_left', hcy,
      add_mul_mod_left']
    rw [Polynomial.mod_eq_self_iff hRK0, Polynomial.degree_one, Polynomial.degree_eq_natDegree hRK0,
      hRKdeg]
    exact_mod_cast h1
  · -- a split: the monic gcd is rational (core 2) and read
    have hlc0 : x.1.leadingCoeff ≠ 0 := by
      rw [CompPoly.CPolynomial.leadingCoeff_toPoly]; exact Polynomial.leadingCoeff_ne_zero.mpr hx0P
    set gm := CompPoly.CPolynomial.C x.1.leadingCoeff⁻¹ * x.1 with hgm
    have hgmP : gm.toPoly = Polynomial.C x.1.leadingCoeff⁻¹ * x.1.toPoly := by
      rw [hgm, CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly]
    have hgmlc : gm.leadingCoeff = 1 := by
      rw [CompPoly.CPolynomial.leadingCoeff_toPoly, hgmP, Polynomial.leadingCoeff_mul,
        Polynomial.leadingCoeff_C, ← CompPoly.CPolynomial.leadingCoeff_toPoly, inv_mul_cancel₀ hlc0]
    have hgmu : Associated gm.toPoly x.1.toPoly := by
      rw [hgmP, mul_comm]
      exact associated_mul_unit_left _ _ (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr
        (inv_ne_zero hlc0)))
    have hgmRK : gm.toPoly ∣ RK.toPoly := hgmu.dvd.trans hgdvd
    have hgmc : gm.toPoly ∣ c.toPoly := hgmu.dvd.trans hgdvdc
    have hgmdeg : gm.natDegree = x.1.natDegree := by
      rw [CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.natDegree_toPoly x.1, hgmP,
        Polynomial.natDegree_C_mul (inv_ne_zero hlc0)]
    obtain ⟨Gq, hGq⟩ := hrat R (fun h => hR0' (by
      rw [h, CompPoly.CPolynomial.toPoly_zero])) gm hgmlc ⟨_, eq_mul_divR_of_dvd hgmRK⟩
    obtain ⟨G, hG⟩ := Option.isSome_iff_exists.mp (hGq ▸ hreadQ Gq)
    have hGK : toK (K) G = gm := by
      rw [readMonic_spec hread gm G hG, hgmlc, inv_one]
      exact CompPoly.CPolynomial.toPoly_injective (by
        rw [CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly, Polynomial.C_1, one_mul])
    have hGP : G.toPoly.map (Rat.castHom (K)) = gm.toPoly := by rw [← toPoly_toK, hGK]
    have hGm : G.toPoly.Monic := by
      have hgl : gm.toPoly.leadingCoeff = 1 := by
        rw [← CompPoly.CPolynomial.leadingCoeff_toPoly]; exact hgmlc
      have := congrArg Polynomial.leadingCoeff hGP
      rw [Polynomial.leadingCoeff_map_of_injective (Rat.castHom (K)).injective, hgl] at this
      exact (Rat.castHom (K)).injective (this.trans (map_one _).symm)
    have hGdeg : G.natDegree = gm.natDegree := by
      rw [CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.natDegree_toPoly gm, ← hGP,
        Polynomial.natDegree_map_eq_of_injective (Rat.castHom (K)).injective]
    have hGR : G.toPoly ∣ R.toPoly := by
      exact (Polynomial.map_dvd_map (Rat.castHom (K)) (Rat.castHom (K)).injective hGm).mp
        (by rw [hGP, ← hRKP]; exact hgmRK)
    rw [hG]
    simp only
    rw [if_pos]
    · exact fun h => by cases h
    refine ⟨by rw [CompPoly.CPolynomial.leadingCoeff_toPoly]; exact hGm, ?_, ?_,
      (eq_mul_divR_of_dvd hGR).symm⟩
    · rw [hGdeg, hgmdeg]; exact Nat.pos_of_ne_zero hdeg
    · -- proper: equal degrees would make `RK ∣ c`
      have hle : gm.toPoly.natDegree ≤ RK.toPoly.natDegree := Polynomial.natDegree_le_of_dvd hgmRK hRK0
      rw [hGdeg, ← hRKdeg, CompPoly.CPolynomial.natDegree_toPoly]
      refine lt_of_le_of_ne hle fun heq => hcd ?_
      have hgmmon : gm.toPoly.Monic := by
        rw [Polynomial.Monic, ← CompPoly.CPolynomial.leadingCoeff_toPoly]; exact hgmlc
      obtain ⟨u, hu⟩ := hgmRK
      have hu0 : u ≠ 0 := fun h => hRK0 (by rw [hu, h, mul_zero])
      have hudeg : u.natDegree = 0 := by
        have := congrArg Polynomial.natDegree hu
        rw [Polynomial.natDegree_mul hgmmon.ne_zero hu0] at this; omega
      have huu : IsUnit u := Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hu0, hudeg]; rfl)
      have hRKgm : RK.toPoly ∣ gm.toPoly := by
        rw [hu]; exact (associated_mul_unit_left _ _ huu).dvd
      exact hRKgm.trans hgmc

/-- **`unitTest` never fails on `Lvl n`** (Appendix I v2 §4, signed off). -/
theorem unitTest_ne_fail (n : ℕ) (R : Poly ℚ) (hR : R.leadingCoeff = 1) (h1 : 1 ≤ R.natDegree)
    (c : Poly (Lvl n)) (hc : eRed (toK (Lvl n) R) c ≠ 0) : unitTest R c ≠ .fail :=
  unitTest_ne_fail_gen (monic_dvd_toK_rat n) (readMonic_toK_isSome n) (fun a q h => lvlToRat_sound n a q h) R hR h1 c hc

end Risch.Run
