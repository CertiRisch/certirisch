import Risch.GC.K.Series
import Risch.GC.K.Sep
import Risch.GC.Places.Hensel
import Risch.GC.K.OrderGlue
import Risch.NumField.PlaceIrr

/-!
# S6: a passing place witness gives an expansion (ADR 0025, stage G2a)

From `checkPlaceK S C B π w = true`:
* `μ` is monic and irreducible (S2), so `K = K[z]/(μ)` is a field;
* `F(Z) = f(x(t), Y_N(t) + t^N Z) ∈ K⟦t⟧[Z]` has every coefficient divisible by `t^M` (the computed
  `t`-coefficients below `M` vanish; `zapprox_G`), so `F = t^M F̃`;
* `F̃ mod t` is the computed `h(Z)`, with `h(z0) = 0` and `h′(z0)·dinv = 1`;
* Hensel (`PowerSeries.exists_root_hensel`, no monicity) gives `Z(t)` with `F̃(Z) = 0`, `Z(0) = z0`;
* `x(t) = α + c tᵉ` is transcendental over `K` (`c ≠ 0`, `e ≥ 1`), so `x ↦ x(t)` extends to
  `K(x) → K((t))`, and `y ↦ Y_N + t^N Z(t)` to `FF C → K((t))` (`AdjoinRoot.lift`).
The uniformizer, residue generator and `π` conjuncts are not used here (they are S7's).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [PerfectField K]
variable {W : Type} [Inhabited W] (S : IrrCertSystem K W)

open CompPoly Polynomial

/-! ## Small lemmas -/

lemma foldl_add_range {A : Type*} [AddCommMonoid A] (g : ℕ → A) (L : ℕ) (a : A) :
    (List.range L).foldl (fun s i => s + g i) a = a + ∑ i ∈ Finset.range L, g i := by
  induction L with
  | zero => simp
  | succ L ih => rw [List.range_succ, List.foldl_append, ih]; simp [Finset.sum_range_succ, add_assoc]

/-- Monicity from a leading coefficient (ADR 0057 amendment A's conjunct). -/
lemma monic_of_lc {g : Poly K} (h : g.leadingCoeff = 1) : (CPolynomial.toPoly g).Monic := by
  rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly]; exact h

lemma eval_eq_sum_of_coeff {R : Type*} [CommSemiring R] (p : R[X]) (L : ℕ)
    (h : ∀ i, L ≤ i → p.coeff i = 0) (z : R) :
    p.eval z = ∑ i ∈ Finset.range L, p.coeff i * z ^ i := by
  by_cases hp : p = 0
  · simp [hp]
  · have hlt : p.natDegree < L := by
      by_contra hlt
      exact hp (Polynomial.leadingCoeff_eq_zero.1 (h _ (not_lt.1 hlt)))
    exact eval_eq_sum_range' hlt z

lemma derivative_eval_eq_sum_of_coeff {R : Type*} [CommSemiring R] (p : R[X]) (L : ℕ)
    (h : ∀ i, L ≤ i → p.coeff i = 0) (z : R) :
    (derivative p).eval z = ∑ i ∈ Finset.range L, p.coeff i * i * z ^ (i - 1) := by
  by_cases hp : p = 0
  · simp [hp]
  · have hlt : p.natDegree < L := by
      by_contra hlt
      exact hp (Polynomial.leadingCoeff_eq_zero.1 (h _ (not_lt.1 hlt)))
    rw [derivative_eval, sum_over_range' _ (fun n => by simp) L hlt]

lemma lget_map_lget (G : SZ K) (M i : ℕ) : lget (G.map fun s => lget s M) i = lget (zget G i) M := by
  simp only [lget, zget, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases G[i]? <;> simp

lemma zget_mem {u : SZ K} {i : ℕ} (hi : i < u.length) : zget u i ∈ u := by
  simp only [zget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

/-! ## The Hensel step -/

section Hensel

variable {C : Curve K} {w : (PlaceWK K W)}

/-- The computed `t`-coefficients below `M` vanish, so those of `F` do. -/
lemma fPS_coeff_low (hμ : (CPolynomial.toPoly w.μ).Monic) {T : ℕ} (hT : w.M < T)
    (hz : ∀ s ∈ w.G C T, ∀ j < w.M, nred w.μ (lget s j) = 0) (i j : ℕ) (hj : j < w.M) :
    PowerSeries.coeff j ((fPS C w).coeff i) = 0 := by
  rw [← zapprox_G C w hμ T i j (by omega)]
  by_cases hi : i < (w.G C T).length
  · rw [← ev_nred hμ, hz _ (zget_mem hi) j hj, map_zero]
  · rw [zget_eq_nil (by omega), lget_nil, map_zero]

/-- **The root.** From the Hensel certificate, a power series `Z` with `f(x(t), Y_N + t^N Z) = 0`
and `Z(0) = z0`. -/
lemma exists_hensel_root [Fact (Irreducible (CPolynomial.toPoly w.μ))]
    (hμ : (CPolynomial.toPoly w.μ).Monic) {T : ℕ} (hT : w.M < T)
    (hz : ∀ s ∈ w.G C T, ∀ j < w.M, nred w.μ (lget s j) = 0)
    (hv : nred w.μ ((List.range ((w.G C T).map fun s => lget s w.M).length).foldl
      (fun a i => a + lget ((w.G C T).map fun s => lget s w.M) i * w.z0 ^ i) 0) = 0)
    (hd : nred w.μ ((List.range ((w.G C T).map fun s => lget s w.M).length).foldl
      (fun a (i : ℕ) => a + pCK (i : K) * lget ((w.G C T).map fun s => lget s w.M) i * w.z0 ^ (i - 1)) 0 *
        w.dinv) = 1) :
    ∃ Z : PowerSeries (Kμ w.μ), (fPS C w).eval Z = 0 ∧ PowerSeries.constantCoeff Z = ev w.μ w.z0 := by
  set hZ := (w.G C T).map fun s => lget s w.M with hZdef
  obtain ⟨Ft, hFt⟩ : Polynomial.C (PowerSeries.X ^ w.M) ∣ fPS C w :=
    (Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun i =>
      PowerSeries.X_pow_dvd_iff.2 fun j hj => fPS_coeff_low hμ hT hz i j hj
  -- `F̃ mod t` is the computed `h`
  have hbar : ∀ i, (Ft.map PowerSeries.constantCoeff).coeff i = ev w.μ (lget hZ i) := by
    intro i
    rw [Polynomial.coeff_map, hZdef, lget_map_lget, zapprox_G C w hμ T i w.M hT, hFt,
      Polynomial.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    simp only [le_refl, ite_true, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff]
  have hbar0 : ∀ i, hZ.length ≤ i → (Ft.map PowerSeries.constantCoeff).coeff i = 0 := fun i hi => by
    rw [hbar, lget_eq_zero hi, map_zero]
  have h₁ : (Ft.map PowerSeries.constantCoeff).eval (ev w.μ w.z0) = 0 := by
    rw [eval_eq_sum_of_coeff _ _ hbar0, ← map_zero (ev w.μ), ← hv, ev_nred hμ, foldl_add_range,
      zero_add, map_sum]
    simp only [hbar, map_mul, map_pow]
  have h₂ : (Ft.map PowerSeries.constantCoeff).derivative.eval (ev w.μ w.z0) ≠ 0 := by
    intro h0
    have h1 : ev w.μ (nred w.μ ((List.range hZ.length).foldl (fun a (i : ℕ) =>
        a + pCK (i : K) * lget hZ i * w.z0 ^ (i - 1)) 0 * w.dinv)) = 1 := by rw [hd, map_one]
    rw [ev_nred hμ, map_mul, foldl_add_range, zero_add, map_sum] at h1
    rw [derivative_eval_eq_sum_of_coeff _ _ hbar0] at h0
    simp only [hbar, map_mul, map_pow, ev_pC, map_natCast] at h1 h0
    have : ∑ i ∈ Finset.range hZ.length, (i : Kμ w.μ) * ev w.μ (lget hZ i) * ev w.μ w.z0 ^ (i - 1) =
        ∑ i ∈ Finset.range hZ.length, ev w.μ (lget hZ i) * i * ev w.μ w.z0 ^ (i - 1) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [this, h0, zero_mul] at h1
    exact zero_ne_one h1
  obtain ⟨Z, hZroot, hZ0⟩ := PowerSeries.exists_root_hensel Ft (ev w.μ w.z0) h₁ h₂
  refine ⟨Z, ?_, hZ0⟩
  rw [hFt, Polynomial.eval_mul, Polynomial.eval_C, hZroot.eq_zero, mul_zero]

end Hensel

/-! ## `x ↦ x(t)` on `K(x)` -/

section Lift

variable {w : (PlaceWK K W)} [Fact (Irreducible (CPolynomial.toPoly w.μ))]

/-- `x(t)` as a Laurent series. -/
noncomputable def xLS (w : (PlaceWK K W)) : LaurentSeries (Kμ w.μ) := HahnSeries.ofPowerSeries ℤ _ (xPS w)

lemma xPS_eq_coe (w : (PlaceWK K W)) : xPS w = ((Polynomial.C (ev w.μ w.α) +
    Polynomial.C (ev w.μ w.c) * Polynomial.X ^ w.e : (Kμ w.μ)[X]) : PowerSeries (Kμ w.μ)) := by
  simp [xPS, Polynomial.coe_add, Polynomial.coe_C, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]

/-- A ring hom `R → S` commutes with `aeval` of a polynomial over `K`. -/
lemma map_aeval_rat {R S : Type*} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S] (φ : R →+* S)
    (hφ : ∀ a : K, φ (algebraMap K R a) = algebraMap K S a)
    (x : R) (p : K[X]) : φ (Polynomial.aeval x p) = Polynomial.aeval (φ x) p := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext hφ

lemma aeval_xLS (p : K[X]) :
    Polynomial.aeval (xLS w) p = HahnSeries.ofPowerSeries ℤ _ (Polynomial.aeval (xPS w) p) :=
  (map_aeval_rat (HahnSeries.ofPowerSeries ℤ (Kμ w.μ)) (fun a => rfl) _ p).symm

/-- `x(t)` is transcendental over `K`: `c ≠ 0` and `e ≥ 1`. -/
lemma aeval_xPS_ne_zero (hc : ev w.μ w.c ≠ 0) (he : 1 ≤ w.e) {p : K[X]} (hp : p ≠ 0) :
    Polynomial.aeval (xPS w) p ≠ 0 := by
  set q : (Kμ w.μ)[X] := Polynomial.C (ev w.μ w.α) + Polynomial.C (ev w.μ w.c) * Polynomial.X ^ w.e
  have hcoe : Polynomial.aeval (xPS w) p = ((Polynomial.aeval q p : (Kμ w.μ)[X]) : PowerSeries (Kμ w.μ)) := by
    rw [xPS_eq_coe]
    exact (map_aeval_rat (Polynomial.coeToPowerSeries.ringHom) (fun a => by
      rw [Polynomial.algebraMap_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C,
        PowerSeries.algebraMap_apply]) q p).symm
  have hcomp : Polynomial.aeval q p = (p.map (algebraMap K (Kμ w.μ))).comp q := by
    rw [Polynomial.comp, Polynomial.eval₂_map, Polynomial.aeval_def]
    congr 1
  rw [hcoe, Ne, Polynomial.coe_eq_zero_iff, hcomp, Polynomial.comp_eq_zero_iff]
  rintro (h0 | ⟨_, hq⟩)
  · exact hp ((Polynomial.map_eq_zero _).1 h0)
  · have := congrArg (fun r => r.coeff w.e) hq
    simp only [q, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X_pow,
      ite_true] at this
    have hne : w.e ≠ 0 := by omega
    simp [hne] at this
    exact hc this

/-- `K(x) → K((t))`, `x ↦ x(t)`. -/
noncomputable def epsQ (hc : ev w.μ w.c ≠ 0) (he : 1 ≤ w.e) : RatFunc K →+* LaurentSeries (Kμ w.μ) :=
  RatFunc.liftRingHom (Polynomial.aeval (xLS w)).toRingHom fun p hp => by
    simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at hp ⊢
    rw [aeval_xLS]
    exact fun h0 => aeval_xPS_ne_zero hc he hp
      (HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm))

lemma epsQ_algebraMap (hc : ev w.μ w.c ≠ 0) (he : 1 ≤ w.e) (p : K[X]) :
    epsQ hc he (algebraMap K[X] (RatFunc K) p) = Polynomial.aeval (xLS w) p := by
  rw [epsQ, ← div_one (algebraMap K[X] (RatFunc K) p), ← map_one (algebraMap K[X] _),
    RatFunc.liftRingHom_apply_div]
  simp

end Lift

/-! ## S6 -/

section S6

/-- The lift condition: if `Y` satisfies `Σᵢ aᵢ(x(t)) Yⁱ = 0`, then `Y` is a root of `f` over
`K(x) → K((t))`. -/
lemma eval₂_toPolyK {C : Curve K} {w : (PlaceWK K W)} [Fact (Irreducible (CPolynomial.toPoly w.μ))]
    (hc : ev w.μ w.c ≠ 0) (he : 1 ≤ w.e) (Y : PowerSeries (Kμ w.μ))
    (hY : ∑ i ∈ Finset.range (C.n + 1),
      Polynomial.aeval (xPS w) (CPolynomial.toPoly (coefA C i)) * Y ^ i = 0) :
    C.toPolyK.eval₂ (epsQ hc he) (HahnSeries.ofPowerSeries ℤ _ Y) = 0 := by
  have hcomp : (epsQ hc he).comp (algebraMap K[X] (RatFunc K)) = (Polynomial.aeval (xLS w)).toRingHom :=
    RingHom.ext (epsQ_algebraMap hc he)
  rw [Curve.toPolyK, Polynomial.eval₂_map, hcomp, Curve.toPoly]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have h2 := congrArg (HahnSeries.ofPowerSeries ℤ (Kμ w.μ)) hY
  rw [map_sum, map_zero, Finset.sum_range_succ] at h2
  simp only [map_mul, map_pow, ← aeval_xLS] at h2
  have hs : ∑ i ∈ Finset.range C.n, Polynomial.aeval (xLS w) (CPolynomial.toPoly (coefA C i)) *
      HahnSeries.ofPowerSeries ℤ _ Y ^ i = ∑ i ∈ Finset.range C.n,
      Polynomial.aeval (xLS w) (CPolynomial.toPoly (C.low.getD i 0)) * HahnSeries.ofPowerSeries ℤ _ Y ^ i :=
    Finset.sum_congr rfl fun i hi => by rw [coefA, ite_eq_right_iff.2 fun h => absurd h (Finset.mem_range.1 hi).ne]
  have hn : coefA C C.n = 1 := by simp [coefA]
  rw [hs, hn, CPolynomial.toPoly_one, map_one, one_mul] at h2
  rw [← h2, add_comm]

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]

/-- **S6 (G2).** A passing place witness gives an embedding of the function field into Laurent
series over `K(θ)` with `x ↦ α + c tᵉ` and `y`'s first `N` coefficients `ys`. -/
theorem exists_expansion (B : OrderBasis K) (π : (Poly K)) (w : (PlaceWK K W)) (h : checkPlaceK S C B π w = true) :
    ∃ ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ)),
      IsExpansion C w (RingEquiv.refl _) ε := by
  simp only [checkPlaceK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hμlc⟩, _⟩, hμ⟩, he⟩, _⟩, hc⟩, _⟩, ⟨hz, hv, hd⟩⟩, _⟩, _⟩ := h
  have hμm := monic_of_lc hμlc
  have : Fact (Irreducible (CPolynomial.toPoly w.μ)) := ⟨S.sound _ _ hμ⟩
  have hc' : ev w.μ w.c ≠ 0 := by
    intro h0
    have := congrArg (ev w.μ) hc
    rw [ev_nred hμm, map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  obtain ⟨Z, hZ, hZ0⟩ := exists_hensel_root (C := C) hμm (by omega) hz hv hd
  set Y := yPS w + PowerSeries.X ^ w.ys.length * Z with hYdef
  have hY : ∑ i ∈ Finset.range (C.n + 1),
      Polynomial.aeval (xPS w) (CPolynomial.toPoly (coefA C i)) * Y ^ i = 0 := by
    rw [fPS, list_sum_range, Polynomial.eval_finsetSum] at hZ
    simp only [yZ, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X] at hZ
    rw [← hZ]
  refine ⟨AdjoinRoot.lift (epsQ hc' he) (HahnSeries.ofPowerSeries ℤ _ Y) (eval₂_toPolyK hc' he Y hY),
    ?_, ?_, ?_, ?_⟩
  · rw [xF, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of, ← RatFunc.algebraMap_X, epsQ_algebraMap,
      Polynomial.aeval_X]
    ext g
    rw [HahnSeries.map_coeff]
    rfl
  · intro i hi
    rw [yF, AdjoinRoot.lift_root, HahnSeries.ofPowerSeries_apply_coeff, hYdef, map_add,
      PowerSeries.coeff_X_pow_mul', yPS, PowerSeries.coeff_mk]
    simp only [show ¬ w.ys.length ≤ i by omega, ite_false, add_zero]
    rfl
  · rw [yF, AdjoinRoot.lift_root, HahnSeries.ofPowerSeries_apply_coeff, hYdef, map_add,
      PowerSeries.coeff_X_pow_mul']
    simp only [le_refl, ite_true, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, hZ0, yPS,
      PowerSeries.coeff_mk, lget_eq_zero (le_refl _), map_zero, zero_add]
    rfl
  · -- amendment B: `ε` is `K`-linear
    intro a
    rw [IsScalarTower.algebraMap_apply K (RatFunc K) (FF C), AdjoinRoot.algebraMap_eq,
      AdjoinRoot.lift_of, RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, epsQ_algebraMap,
      Polynomial.aeval_C]
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
    rfl

end S6

end Risch.GC.K
