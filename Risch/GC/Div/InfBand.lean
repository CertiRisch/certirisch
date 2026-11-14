import Risch.GC.Div.InfLocal

/-!
# Divisors: the bands at infinity (ADR 0029, stage G3b)

At a place of `C.atInf` over `t`: power-basis elements and their numerator series (`eps_vecL_powB`,
`approx_numP`); the orders of `t^S` and of a unit polynomial (`orderTop_t_zpow`, `orderTop_unit`).
-/

namespace Risch.GC

open Polynomial CompPoly

local notation "ofPS" => HahnSeries.ofPowerSeries ℤ

/-- `orderTop` of an integer power, over a field. -/
lemma orderTop_zpow {K : Type} [Field K] {x : LaurentSeries K} {o : ℤ} (hx : x.orderTop = o) (S : ℤ) :
    (x ^ S).orderTop = ((o * S : ℤ) : WithTop ℤ) := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hpow : ∀ m : ℕ, (x ^ m).orderTop = ((o * m : ℤ) : WithTop ℤ) := by
    intro m
    induction m with
    | zero => simp [HahnSeries.orderTop_one]
    | succ m ih =>
      rw [pow_succ, HahnSeries.orderTop_mul, ih, hx, ← WithTop.coe_add]; congr 1; push_cast; ring
  rcases Int.eq_nat_or_neg S with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, hpow]
  · rw [zpow_neg, zpow_natCast]
    have hm := hpow m
    have hmul : x ^ m * (x ^ m)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hx0)
    have := congrArg HahnSeries.orderTop hmul
    rw [HahnSeries.orderTop_mul, hm, HahnSeries.orderTop_one] at this
    cases h : ((x ^ m)⁻¹).orderTop with
    | top => rw [h] at this; simp at this
    | coe k =>
      rw [h, ← WithTop.coe_add] at this
      have : o * m + k = 0 := by exact_mod_cast this
      congr 1; linarith

section Place

variable {D : Curve} [Fact (Irreducible D.toPolyK)] {Bi : OrderBasis} {w : PlaceW}
  [Fact (Irreducible (CPolynomial.toPoly w.μ))] (hμm : (CPolynomial.toPoly w.μ).Monic)
  {ε : FF D →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion D w (RingEquiv.refl _) ε)

local notation "ιI" => algebraMap (Polynomial ℚ) (FF D)

/-- The numerator series of a power-basis element. -/
noncomputable def numP (a : List PQ) : PowerSeries (Kμ w.μ) :=
  ∑ i ∈ Finset.range D.n, rhoW w (CPolynomial.toPoly (lget a i)) * sigmaW hε (yOC D) ^ i

/-- **P1.** `ε` of a power-basis element is its numerator series. -/
lemma eps_vecL_powB (a : List PQ) : ε (vecL (powB D.n) D a) = ofPS (Kμ w.μ) (numP hε a) := by
  rw [vecL_powB, numP, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, map_mul, map_pow, eps_algebraMap hε, ofPS_sigma]
  rfl

include hμm in
/-- **P2.** The computed numerator approximates it below the precision. -/
lemma approx_numP {T : ℕ} (hT : w.ys.length ≤ T) (a : List PQ) :
    Approx w.μ w.ys.length (w.elemSeries D (powB D.n) T a).1 (numP hε a) := by
  have := approx_elem_num (C := D) (B := powB D.n) hμm hT (Y := sigmaW hε (yOC D))
    (fun k hk => (coeff_sigma_yOC hε k hk).symm) a
  convert this using 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [lget_numPolyL_powB _ _ _ (Finset.mem_range.1 hi)]
  rfl

variable (pc : PlaceCheck D Bi pX w)

include pc hε in
/-- **P3.** At a place over `t`: `ord t = e`. -/
lemma orderTop_t : (ε (xF D)).orderTop = ((w.e : ℤ) : WithTop ℤ) := by
  rw [show xF D = ιI X from by
      rw [IsScalarTower.algebraMap_apply (Polynomial ℚ) (RatFunc ℚ) (FF D), RatFunc.algebraMap_X]; rfl,
    eps_algebraMap hε]
  have hX : CPolynomial.toPoly pX = X := by rw [pX, CPolynomial.X_toPoly]
  refine orderTop_ofPS (PowerSeries.order_eq_nat.2 ⟨?_, ?_⟩)
  · intro h0
    have := (X_pow_dvd_rho_pi pc (w.e + 1)).1
    rw [hX] at this
    refine absurd (this ?_) (by omega)
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
    · have := (X_pow_dvd_rho_pi pc w.e).2 le_rfl
      rw [hX] at this
      exact PowerSeries.X_pow_dvd_iff.1 this m hm
    · exact h0
  · have := (X_pow_dvd_rho_pi pc w.e).2 le_rfl
    rw [hX] at this
    exact PowerSeries.X_pow_dvd_iff.1 this

include pc hε in
/-- **P3.** A polynomial with a nonzero constant term is a unit at a place over `t`. -/
lemma orderTop_unit (p : ℚ[X]) (hp : p.coeff 0 ≠ 0) : (ε (ιI p)).orderTop = ((0 : ℤ) : WithTop ℤ) := by
  rw [eps_algebraMap hε]
  have hα : ev w.μ w.α = 0 := by
    have := ev2_pi (monic_of_checkIrrQ pc.μIrr) pc.α_root
    rwa [pX, CPolynomial.X_toPoly, ev2, eval₂_X] at this
  have hc : PowerSeries.constantCoeff (rhoW w p) ≠ 0 := by
    rw [constantCoeff_rhoW pc.e_pos, ev2, hα, Polynomial.eval₂_at_zero]
    exact (map_ne_zero_iff _ (algebraMap ℚ (Kμ w.μ)).injective).2 hp
  refine orderTop_ofPS (PowerSeries.order_eq_nat.2 ⟨by simpa using hc, fun i hi => by simp at hi⟩)

end Place

end Risch.GC
