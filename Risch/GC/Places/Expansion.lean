import Risch.GC.Places.Series
import Risch.GC.Places.Hensel
import Risch.GC.OrderGlue
import Risch.NumField.PlaceIrr
import Risch.GC.K.Expansion
import Risch.K0.CompatPl

/-!
# S6: a passing place witness gives an expansion (ADR 0025, stage G2a)

From `checkPlace C B π w = true`:
* `μ` is monic and irreducible (S2), so `K = ℚ[z]/(μ)` is a field;
* `F(Z) = f(x(t), Y_N(t) + t^N Z) ∈ K⟦t⟧[Z]` has every coefficient divisible by `t^M` (the computed
  `t`-coefficients below `M` vanish; `zapprox_G`), so `F = t^M F̃`;
* `F̃ mod t` is the computed `h(Z)`, with `h(z0) = 0` and `h′(z0)·dinv = 1`;
* Hensel (`PowerSeries.exists_root_hensel`, no monicity) gives `Z(t)` with `F̃(Z) = 0`, `Z(0) = z0`;
* `x(t) = α + c tᵉ` is transcendental over `ℚ` (`c ≠ 0`, `e ≥ 1`), so `x ↦ x(t)` extends to
  `ℚ(x) → K((t))`, and `y ↦ Y_N + t^N Z(t)` to `FF C → K((t))` (`AdjoinRoot.lift`).
The uniformizer, residue generator and `π` conjuncts are not used here (they are S7's).
-/

namespace Risch.GC

open CompPoly Polynomial

/-! ## Small lemmas -/

lemma foldl_add_range {A : Type*} [AddCommMonoid A] (g : ℕ → A) (L : ℕ) (a : A) :
    (List.range L).foldl (fun s i => s + g i) a = a + ∑ i ∈ Finset.range L, g i := by
  k0wrapH Risch.GC.K.foldl_add_range

lemma eval_eq_sum_of_coeff {R : Type*} [CommSemiring R] (p : R[X]) (L : ℕ)
    (h : ∀ i, L ≤ i → p.coeff i = 0) (z : R) :
    p.eval z = ∑ i ∈ Finset.range L, p.coeff i * z ^ i := by
  k0wrapH Risch.GC.K.eval_eq_sum_of_coeff

lemma derivative_eval_eq_sum_of_coeff {R : Type*} [CommSemiring R] (p : R[X]) (L : ℕ)
    (h : ∀ i, L ≤ i → p.coeff i = 0) (z : R) :
    (derivative p).eval z = ∑ i ∈ Finset.range L, p.coeff i * i * z ^ (i - 1) := by
  k0wrapH Risch.GC.K.derivative_eval_eq_sum_of_coeff

lemma lget_map_lget (G : SZ) (M i : ℕ) : lget (G.map fun s => lget s M) i = lget (zget G i) M := by
  k0wrapH Risch.GC.K.lget_map_lget

/-! ## The Hensel step -/

section Hensel

variable {C : Curve} {w : PlaceW}

/-- The computed `t`-coefficients below `M` vanish, so those of `F` do. -/
lemma fPS_coeff_low (hμ : (CPolynomial.toPoly w.μ).Monic) {T : ℕ} (hT : w.M < T)
    (hz : ∀ s ∈ w.G C T, ∀ j < w.M, nred w.μ (lget s j) = 0) (i j : ℕ) (hj : j < w.M) :
    PowerSeries.coeff j ((fPS C w).coeff i) = 0 := by
  exact Risch.GC.K.fPS_coeff_low (C := C) (w := Risch.GC.K.PlaceW.toK w) hμ hT hz i j hj

end Hensel

/-! ## `x ↦ x(t)` on `ℚ(x)` -/

section Lift

variable {w : PlaceW} [Fact (Irreducible (CPolynomial.toPoly w.μ))]

/-- `x(t)` as a Laurent series. -/
noncomputable def xLS (w : PlaceW) : LaurentSeries (Kμ w.μ) := HahnSeries.ofPowerSeries ℤ _ (xPS w)

/-- A ring hom `R → S` commutes with `aeval` of a polynomial over `ℚ`. -/
lemma map_aeval_rat {R S : Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S] (φ : R →+* S)
    (x : R) (p : ℚ[X]) : φ (Polynomial.aeval x p) = Polynomial.aeval (φ x) p := by
  exact Risch.GC.K.map_aeval_rat (K := ℚ) φ (fun a => RingHom.congr_fun (RingHom.ext_rat (φ.comp (algebraMap ℚ R)) (algebraMap ℚ S)) a) x p

lemma aeval_xLS (p : ℚ[X]) :
    Polynomial.aeval (xLS w) p = HahnSeries.ofPowerSeries ℤ _ (Polynomial.aeval (xPS w) p) := by
  exact Risch.GC.K.aeval_xLS (w := Risch.GC.K.PlaceW.toK w) p

/-- `x(t)` is transcendental over `ℚ`: `c ≠ 0` and `e ≥ 1`. -/
lemma aeval_xPS_ne_zero (hc : ev w.μ w.c ≠ 0) (he : 1 ≤ w.e) {p : ℚ[X]} (hp : p ≠ 0) :
    Polynomial.aeval (xPS w) p ≠ 0 := by
  exact Risch.GC.K.aeval_xPS_ne_zero (w := Risch.GC.K.PlaceW.toK w) hc he hp

/-- `ℚ(x) → K((t))`, `x ↦ x(t)`. -/
noncomputable def epsQ (hc : ev w.μ w.c ≠ 0) (he : 1 ≤ w.e) : RatFunc ℚ →+* LaurentSeries (Kμ w.μ) :=
  RatFunc.liftRingHom (Polynomial.aeval (xLS w)).toRingHom fun p hp => by
    simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at hp ⊢
    rw [aeval_xLS]
    exact fun h0 => aeval_xPS_ne_zero hc he hp
      (HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm))

lemma epsQ_algebraMap (hc : ev w.μ w.c ≠ 0) (he : 1 ≤ w.e) (p : ℚ[X]) :
    epsQ hc he (algebraMap ℚ[X] (RatFunc ℚ) p) = Polynomial.aeval (xLS w) p := by
  exact Risch.GC.K.epsQ_algebraMap (w := Risch.GC.K.PlaceW.toK w) hc he p

end Lift

/-! ## S6 -/

section S6

/-- The lift condition: if `Y` satisfies `Σᵢ aᵢ(x(t)) Yⁱ = 0`, then `Y` is a root of `f` over
`ℚ(x) → K((t))`. -/
lemma eval₂_toPolyK {C : Curve} {w : PlaceW} [Fact (Irreducible (CPolynomial.toPoly w.μ))]
    (hc : ev w.μ w.c ≠ 0) (he : 1 ≤ w.e) (Y : PowerSeries (Kμ w.μ))
    (hY : ∑ i ∈ Finset.range (C.n + 1),
      Polynomial.aeval (xPS w) (CPolynomial.toPoly (coefA C i)) * Y ^ i = 0) :
    C.toPolyK.eval₂ (epsQ hc he) (HahnSeries.ofPowerSeries ℤ _ Y) = 0 := by
  exact Risch.GC.K.eval₂_toPolyK (C := C) (w := Risch.GC.K.PlaceW.toK w) hc he Y hY

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

/-- **S6 (G2).** A passing place witness gives an embedding of the function field into Laurent
series over `ℚ(θ)` with `x ↦ α + c tᵉ` and `y`'s first `N` coefficients `ys`. -/
theorem exists_expansion (B : OrderBasis) (π : PQ) (w : PlaceW) (h : checkPlace C B π w = true) :
    ∃ ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ)),
      IsExpansion C w (RingEquiv.refl _) ε := by
  rw [Risch.GC.K.checkPlace_toK] at h
  obtain ⟨ε, hε⟩ := Risch.GC.K.exists_expansion Risch.GC.K.irrQZ C B π _ h
  exact ⟨ε, (Risch.GC.K.isExpansion_toK C w _ ε).1 hε⟩

end S6

end Risch.GC
