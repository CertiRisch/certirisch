import Risch.P11b.Spec.NormalDenomParam

/-!
# P11b: the π-order of the normal-denominator bound `h` (ParamRdeNormalDenominator, p.219)

`h = gcd(E, E′) / gcd(P, P′)` with `P = gcd(D, E)` (`′` the formal derivative, normalized gcds).
At an irreducible `π` with `ord_π E = ε` and `ord_π D = δ`,
`ord_π h = (ε − 1)⁺ − (min(δ, ε) − 1)⁺` (`val_hND`). In characteristic `0` every irreducible is
separable, so `ord_π E′ = ε − 1` (`val_derivative`).
-/

namespace Risch.P11b

open Polynomial WithZero Risch.Rde
open scoped Differential

set_option linter.unusedSectionVars false

section Generic

variable {F : Type*} [Field F]

local notation "φ" => algebraMap F[X] (RatFunc F)

/-- A gcd with Bézout coefficients, as P8's witness. -/
noncomputable def gcdEvOf [DecidableEq F] (A B : F[X]) : GcdEv F :=
  ⟨EuclideanDomain.gcd A B, (EuclideanDomain.gcd_dvd_left A B).choose,
    (EuclideanDomain.gcd_dvd_right A B).choose, EuclideanDomain.gcdA A B,
    EuclideanDomain.gcdB A B⟩

theorem gcdEvOf_check [DecidableEq F] (A B : F[X]) : (gcdEvOf A B).Check A B := by
  refine ⟨(EuclideanDomain.gcd_dvd_left A B).choose_spec,
    (EuclideanDomain.gcd_dvd_right A B).choose_spec, ?_⟩
  show EuclideanDomain.gcdA A B * A + EuclideanDomain.gcdB A B * B = EuclideanDomain.gcd A B
  rw [EuclideanDomain.gcd_eq_gcd_ab A B]
  ring

variable {π : F[X]} (hπ : Irreducible π)

include hπ in
/-- A unit multiple has the same valuation. -/
theorem val_mul_C {c : F} (hc : c ≠ 0) (A : F[X]) :
    valuationAt hπ (φ (A * C c)) = valuationAt hπ (φ A) := by
  rw [map_mul, map_mul, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C,
    valuation_algebraMap_const hπ hc, mul_one]

include hπ in
theorem val_normalize (A : F[X]) [DecidableEq F] :
    valuationAt hπ (φ (normalize A)) = valuationAt hπ (φ A) := by
  by_cases hA : A = 0
  · rw [hA, normalize_zero]
  rw [normalize_apply]
  obtain ⟨c, hc, hcu⟩ := Polynomial.isUnit_iff.mp (normUnit A).isUnit
  rw [← hcu]
  exact val_mul_C hπ hc.ne_zero A

include hπ in
/-- **The gcd attains the larger valuation.** -/
theorem val_gcd [DecidableEq F] (A B : F[X]) :
    valuationAt hπ (φ (EuclideanDomain.gcd A B)) =
      max (valuationAt hπ (φ A)) (valuationAt hπ (φ B)) :=
  valuation_gcd hπ (gcdEvOf_check A B)

include hπ in
/-- **Exact division divides the valuations.** -/
theorem val_div_exact {A B : F[X]} (hB : B ≠ 0) (hd : B ∣ A) :
    valuationAt hπ (φ (A / B)) = valuationAt hπ (φ A) / valuationAt hπ (φ B) := by
  obtain ⟨c, rfl⟩ := hd
  rw [mul_div_cancel_left₀ c hB, map_mul, map_mul, mul_div_cancel_left₀]
  exact (Valuation.ne_zero_iff _).mpr (RatFunc.algebraMap_ne_zero hB)

include hπ in
/-- **The formal derivative lowers the order by one** (characteristic `0`: `π` is separable). -/
theorem val_derivative [CharZero F] {E : F[X]} (hE : E ≠ 0) {e : ℤ}
    (he : valuationAt hπ (φ E) = exp (-e)) (hpos : 0 < e) :
    valuationAt hπ (φ (derivative E)) = exp (-(e - 1)) := by
  let _ : Differential F := ⟨0⟩
  have hD : ∀ p : F[X], Differential.implicitDeriv 1 p = derivative p := fun p => by
    have h1 : (Differential.implicitDeriv 1) p = Differential.mapCoeffs p + 1 * derivative p := by
      simp [Differential.implicitDeriv]
    have : Differential.mapCoeffs p = 0 := by
      ext n; exact Derivation.mapCoeffs_apply _ p n
    rw [h1, this, zero_add, one_mul]
  have hn : IsNormalPoly 1 π := by
    unfold IsNormalPoly
    rw [hD]
    exact (PerfectField.separable_of_irreducible hπ)
  have := valuation_implicitDeriv_poly hπ hn hE he hpos
  rwa [hD] at this

include hπ in
/-- `ord_π gcd(E, E′) = (ε − 1)⁺`. -/
theorem val_gcd_derivative [CharZero F] [DecidableEq F] {E : F[X]} (hE : E ≠ 0) {e : ℤ}
    (he : valuationAt hπ (φ E) = exp (-e)) :
    valuationAt hπ (φ (EuclideanDomain.gcd E (derivative E))) = exp (-(max (e - 1) 0)) := by
  rw [val_gcd hπ, he]
  have he0 : 0 ≤ e := by
    have := valuation_algebraMap_le_one hπ E
    rw [he, ← exp_zero, exp_le_exp] at this; omega
  rcases eq_or_lt_of_le he0 with h0 | hpos
  · subst h0
    rw [neg_zero, exp_zero, max_eq_right (by omega : (0 : ℤ) - 1 ≤ 0), neg_zero, exp_zero]
    exact max_eq_left (valuation_algebraMap_le_one hπ _)
  · rw [val_derivative hπ hE he hpos, max_eq_left (by omega : (0 : ℤ) ≤ e - 1)]
    exact max_eq_right (exp_le_exp.mpr (by omega))

include hπ in
theorem val_eq_exp_of_ne_zero {A : F[X]} (hA : A ≠ 0) :
    ∃ a : ℤ, 0 ≤ a ∧ valuationAt hπ (φ A) = exp (-a) := by
  obtain ⟨a, ha⟩ := exists_valuation_eq_exp hπ (RatFunc.algebraMap_ne_zero hA)
  refine ⟨a, ?_, ha⟩
  have := valuation_algebraMap_le_one hπ A
  rw [ha, ← exp_zero, exp_le_exp] at this; omega

end Generic

section Dvd

variable {F : Type*} [Field F]

local notation "φ" => algebraMap F[X] (RatFunc F)

/-- **Divisibility from the valuations** at every irreducible. -/
theorem dvd_of_val {A B : F[X]} (hA : A ≠ 0)
    (h : ∀ (π : F[X]) (hπ : Irreducible π), valuationAt hπ (φ B) ≤ valuationAt hπ (φ A)) :
    A ∣ B := by
  set x : RatFunc F := φ B / φ A
  have hA' : φ A ≠ 0 := RatFunc.algebraMap_ne_zero hA
  have hx : ∀ (π : F[X]) (hπ : Irreducible π), ¬ π ∣ x.denom := fun π hπ => by
    rw [← valuation_le_one_iff hπ, map_div₀]
    have h0 : valuationAt hπ (φ A) ≠ 0 := (Valuation.ne_zero_iff _).mpr hA'
    rw [div_le_one₀ (zero_lt_iff.mpr h0)]
    exact h π hπ
  have hd1 : x.denom = 1 := by
    by_contra hne
    have hnu : ¬ IsUnit x.denom := fun hu =>
      hne ((RatFunc.monic_denom x).isUnit_iff.mp hu)
    obtain ⟨π, hπ, hπd⟩ := WfDvdMonoid.exists_irreducible_factor hnu (RatFunc.denom_ne_zero x)
    exact hx π hπ hπd
  have hxe : x = φ x.num := by
    conv_lhs => rw [← RatFunc.num_div_denom x, hd1, map_one, div_one]
  refine ⟨x.num, ?_⟩
  apply IsFractionRing.injective F[X] (RatFunc F)
  rw [map_mul, ← hxe, mul_div_cancel₀ _ hA']

end Dvd

section HND

variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]

local notation "φ" => algebraMap F[X] (RatFunc F)

/-- The normal-denominator bound `h = gcd(E, E′)/gcd(P, P′)`, `P = gcd(D, E)`. -/
noncomputable def hND (D E : F[X]) : F[X] :=
  EuclideanDomain.gcd E (derivative E) /
    EuclideanDomain.gcd (EuclideanDomain.gcd D E) (derivative (EuclideanDomain.gcd D E))

theorem gcd_ne_zero_left {A B : F[X]} (hA : A ≠ 0) : EuclideanDomain.gcd A B ≠ 0 :=
  fun h => hA (EuclideanDomain.gcd_eq_zero_iff.mp h).1

/-- `gcd(P, P′) ∣ gcd(E, E′)` (factor by factor). -/
theorem gcdP_dvd_gcdE {D E : F[X]} (hD : D ≠ 0) (hE : E ≠ 0) :
    EuclideanDomain.gcd (EuclideanDomain.gcd D E) (derivative (EuclideanDomain.gcd D E)) ∣
      EuclideanDomain.gcd E (derivative E) := by
  have hP : EuclideanDomain.gcd D E ≠ 0 := gcd_ne_zero_left hD
  refine dvd_of_val (gcd_ne_zero_left hP) fun π hπ => ?_
  obtain ⟨d, -, hd⟩ := val_eq_exp_of_ne_zero hπ hD
  obtain ⟨e, -, he⟩ := val_eq_exp_of_ne_zero hπ hE
  have hPv : valuationAt hπ (φ (EuclideanDomain.gcd D E)) = exp (-(min d e)) := by
    rw [val_gcd hπ, hd, he]
    rcases le_total d e with h | h
    · rw [min_eq_left h]; exact max_eq_left (exp_le_exp.mpr (by omega))
    · rw [min_eq_right h]; exact max_eq_right (exp_le_exp.mpr (by omega))
  rw [val_gcd_derivative hπ hE he, val_gcd_derivative hπ hP hPv, exp_le_exp]
  omega

/-- **`ord_π h = (ε − 1)⁺ − (min(δ, ε) − 1)⁺`.** -/
theorem val_hND {D E : F[X]} (hD : D ≠ 0) (hE : E ≠ 0) {π : F[X]} (hπ : Irreducible π) {d e : ℤ}
    (hd : valuationAt hπ (φ D) = exp (-d)) (he : valuationAt hπ (φ E) = exp (-e)) :
    valuationAt hπ (φ (hND D E)) = exp (-(max (e - 1) 0 - max (min d e - 1) 0)) := by
  have hP : EuclideanDomain.gcd D E ≠ 0 := gcd_ne_zero_left hD
  have hPv : valuationAt hπ (φ (EuclideanDomain.gcd D E)) = exp (-(min d e)) := by
    rw [val_gcd hπ, hd, he]
    rcases le_total d e with h | h
    · rw [min_eq_left h]; exact max_eq_left (exp_le_exp.mpr (by omega))
    · rw [min_eq_right h]; exact max_eq_right (exp_le_exp.mpr (by omega))
  unfold hND
  rw [val_div_exact hπ (gcd_ne_zero_left hP) (gcdP_dvd_gcdE hD hE), val_gcd_derivative hπ hE he,
    val_gcd_derivative hπ hP hPv, ← exp_sub]
  congr 1; ring

theorem hND_ne_zero {D E : F[X]} (hD : D ≠ 0) (hE : E ≠ 0) : hND D E ≠ 0 := by
  have hP : EuclideanDomain.gcd D E ≠ 0 := gcd_ne_zero_left hD
  intro h0
  have h1 := EuclideanDomain.mul_div_cancel' (gcd_ne_zero_left (B := derivative _) hP)
    (gcdP_dvd_gcdE hD hE)
  unfold hND at h0
  rw [h0, mul_zero] at h1
  exact gcd_ne_zero_left hE h1.symm

end HND

end Risch.P11b
