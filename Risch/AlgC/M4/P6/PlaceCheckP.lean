import Risch.AlgC.M4.P6.PlaceProdP

/-!
# ADR 0062 P6 (§2.27.26, A): `supportP`'s place witnesses pass `checkPlaceK`

**`checkPlaceK_placeP`**: at a residue point `(α, η)` over `K[z]/(μ)` where `η` is a root of `F(α, ·)` of multiplicity
exactly `e` (and `F_x(α, η) ≠ 0` when `e ≥ 2`), `placeP`'s witness passes `checkPlaceK` on the power basis, given a
uniformizer (`π(x)` when `e = 1`; when `e ≥ 2`, `G(x, y)` with `η` a simple root of `G(α, ·)`) and a residue generator
of value `z`. The computed coefficients are the branch's (`branchH`, `liftYs_spec`); the Hensel conjuncts come from
`ram_hensel` through `hensel_conj_of` (`extW_hensel`'s argument for any witness).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial Risch.GC Risch.GC.K Risch.G5.K CompPoly
open Risch.AlgC (IrrCertSystem)

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W]

section Hensel

variable {C : Curve K} {w : PlaceWK K W}

/-- **The Hensel conjuncts of `checkPlaceK`** from `fPS = t^M·Ft`, `Ft̄(z0) = 0` and `Ft̄′(z0)·dinv = 1`
(`extW_hensel`'s argument, for any witness). -/
lemma hensel_conj_of (hμ : (tp w.μ).Monic) (hdeg : 0 < (tp w.μ).natDegree)
    (Ft : (PowerSeries (Kμ w.μ))[X]) (hF : fPS C w = Polynomial.C (PowerSeries.X ^ w.M) * Ft)
    (h0 : (Ft.map PowerSeries.constantCoeff).eval (ev w.μ w.z0) = 0)
    (h1 : (Ft.map PowerSeries.constantCoeff).derivative.eval (ev w.μ w.z0) * ev w.μ w.dinv = 1)
    (T : ℕ) (hMT : w.M < T) :
    (∀ s ∈ w.G C T, ∀ j < w.M, nred w.μ (lget s j) = 0) ∧
    nred w.μ ((List.range ((w.G C T).map fun s => lget s w.M).length).foldl
      (fun a i => a + lget ((w.G C T).map fun s => lget s w.M) i * w.z0 ^ i) 0) = 0 ∧
    nred w.μ ((List.range ((w.G C T).map fun s => lget s w.M).length).foldl
      (fun a (i : ℕ) => a + pCK (i : K) * lget ((w.G C T).map fun s => lget s w.M) i * w.z0 ^ (i - 1)) 0 *
        w.dinv) = 1 := by
  have happ : ZApprox w.μ T (w.G C T) (fPS C w) := zapprox_G C w hμ T
  set hZ' := (w.G C T).map fun s => lget s w.M with hZ'def
  have hbar : ∀ i, (Ft.map PowerSeries.constantCoeff).coeff i = ev w.μ (lget hZ' i) := by
    intro i
    rw [Polynomial.coeff_map, hZ'def, Risch.GC.K.lget_map_lget, happ i w.M hMT, hF, Polynomial.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul']
    simp only [le_refl, ite_true, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff]
  have hbar0 : ∀ i, hZ'.length ≤ i → (Ft.map PowerSeries.constantCoeff).coeff i = 0 := fun i hi => by
    rw [hbar, Risch.GC.K.lget_eq_zero hi, map_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro s hs j hj
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    have hz : zget (w.G C T) i = (w.G C T)[i] := by
      simp [zget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rw [← hz, ← ev_nred_eq_zero hμ, ev_nred hμ]
    show ev w.μ (lget (zget (w.G C T) i) j) = 0
    rw [happ i j (by omega), hF, Polynomial.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  · rw [← ev_nred_eq_zero hμ, ev_nred hμ]
    show ev w.μ _ = 0
    rw [Risch.GC.K.foldl_add_range, zero_add, map_sum]
    simp only [map_mul, map_pow, ← hbar]
    rw [← Risch.GC.K.eval_eq_sum_of_coeff _ _ hbar0]
    exact h0
  · apply nred_eq_one hμ hdeg
    show ev w.μ _ = 1
    rw [map_mul, Risch.GC.K.foldl_add_range, zero_add, map_sum]
    simp only [map_mul, map_pow, Risch.GC.K.ev_pC, map_natCast, ← hbar]
    have : ∑ i ∈ Finset.range hZ'.length, (i : Kμ w.μ) * (Ft.map PowerSeries.constantCoeff).coeff i *
        ev w.μ w.z0 ^ (i - 1) = ∑ i ∈ Finset.range hZ'.length,
          (Ft.map PowerSeries.constantCoeff).coeff i * i * ev w.μ w.z0 ^ (i - 1) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [this, ← Risch.GC.K.derivative_eval_eq_sum_of_coeff _ _ hbar0]
    exact h1

/-- `fPS` is the curve polynomial at `x(t)`, composed with `yPS + t^N·Z` (`fPS_ramSeed`'s form, any witness). -/
lemma fPS_eq_comp (C : Curve K) (w : PlaceWK K W) :
    Risch.GC.K.fPS C w = (C.toPoly.map (Polynomial.aeval (Risch.GC.K.xPS w)).toRingHom).comp
      (Polynomial.C (Risch.GC.K.yPS w) + Polynomial.C (PowerSeries.X ^ w.ys.length) * X) := by
  rw [Risch.GC.K.fPS, Risch.GC.K.yZ, Risch.GC.list_sum_range, ← Risch.G5.K.sum_coefA C,
    Polynomial.map_sum, Polynomial.sum_comp]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, Polynomial.mul_comp,
    Polynomial.pow_comp, Polynomial.C_comp, Polynomial.X_comp]
  rfl

end Hensel

section Vals

variable {μ : Poly K} [Fact (Irreducible (tp μ))] (hμ : (tp μ).Monic) (C : Curve K) (α η : Poly K)

lemma mk_single (a : Poly K) : (PowerSeries.mk fun k => ev μ (lget [a] k)) = PowerSeries.C (ev μ a) := by
  ext k; rcases k with _ | k <;> simp [lget]

lemma mk_pair (a : Poly K) :
    (PowerSeries.mk fun k => ev μ (lget [a, 1] k)) = PowerSeries.C (ev μ a) + PowerSeries.X := by
  ext k; rcases k with _ | _ | k <;> simp [lget, PowerSeries.coeff_X]

omit [CharZero K] in
lemma evalSerL_C_right {E : Type} [Field E] (F : E[X][X]) (x : PowerSeries E) (b : E) :
    evalSerL F x (PowerSeries.C b) = (gH F b 0).eval₂ PowerSeries.C x := by
  rw [evalSerL, gH, hasseDeriv_zero, LinearMap.id_apply,
    show (PowerSeries.C b : PowerSeries E) = eval₂RingHom PowerSeries.C x (Polynomial.C b) by simp, eval_map,
    eval₂_at_apply]
  rfl

omit [CharZero K] in
lemma eval_C_add_X {E : Type} [Field E] (f : E[X]) (b : E) :
    (f.map PowerSeries.C).eval (PowerSeries.C b + PowerSeries.X) = ((taylor b f : E[X]) : PowerSeries E) := by
  rw [← Polynomial.eval₂_C_X_eq_coe, taylor_apply, eval₂_comp, eval_map]
  simp [add_comm]

include hμ in
/-- `a10P`'s value: `g₀′(α)` with `g₀ = F(·, η)`, when `F(α, η) = 0`. -/
lemma ev_a10P (h : (gH (Fμ C μ) (ev μ η) 0).eval (ev μ α) = 0) :
    ev μ (a10P C μ α η) = (derivative (gH (Fμ C μ) (ev μ η) 0)).eval (ev μ α) := by
  have : CharZero (Kμ μ) := charZero_of_injective_algebraMap (algebraMap K (Kμ μ)).injective
  rw [a10P, ev_coefF hμ, mk_single, map_one, evalSerL_C_right]
  obtain ⟨G, hG, hG0⟩ := eval₂_ram_split (ev μ α) 1 le_rfl _ h
  rw [hG, pow_one, show (1 : ℕ) = 0 + 1 from rfl, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, hG0, mul_one]

include hμ in
/-- `a0eP`'s value: the `e`-th Taylor coefficient of `F(α, ·)` at `η`. -/
lemma ev_a0eP (e : ℕ) :
    ev μ (a0eP C μ α η e) = (taylor (ev μ η) ((Fμ C μ).map (evalRingHom (ev μ α)))).coeff e := by
  rw [a0eP, ev_coefF hμ, mk_pair, map_zero, map_zero, zero_mul, add_zero, evalSerL_C_left, eval_C_add_X,
    Polynomial.coeff_coe]

end Vals

/-- The bivariate polynomial with coordinates `u` (`Σ_{i<n} uᵢ(x)·yⁱ`). -/
noncomputable def bivCoordP (n : ℕ) (u : List (Poly K)) : K[X][X] :=
  ∑ i ∈ Finset.range n, Polynomial.monomial i (tp (lget u i))

lemma evalSerL_bivCoordP {L : Type} [Field L] [Algebra K L] (n : ℕ) (u : List (Poly K)) (x Y : PowerSeries L) :
    evalSerL ((bivCoordP n u).map (mapRingHom (algebraMap K L))) x Y =
      ∑ i ∈ Finset.range n, Polynomial.aeval x (tp (lget u i)) * Y ^ i := by
  simp only [bivCoordP, evalSerL, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.eval_finsetSum,
    Polynomial.eval_monomial, coe_mapRingHom, coe_eval₂RingHom]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [aeval_eq_eval₂_map]

end Risch.AlgC.M4.P6
