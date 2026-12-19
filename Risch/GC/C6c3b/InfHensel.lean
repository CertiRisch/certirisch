import Risch.GC.C6c3b.PowTrick
import Risch.AlgC.M4.P6.Branch

/-!
# ADR 0065 C6c-3b D3a: Hensel with integral data (the true `y`-series is integral and reduces)

At a checked witness `w` over `K` with `q`-integral data, and a witness `wb` over `Fk` whose data are the reductions
(`μ̄ = wb.μ` a factor of `rc μ`, `ModRed`), the whole `y`-series of every expansion at `w` has coefficients in the
integral subring `O = S[θ] ⊆ K(θ)`, and its reduction `O → Fk[z]/(wb.μ)` is the `y`-series of every expansion at
`wb` on the reduced curve (`exists_intY`). The witness only fixes `N` coefficients; the rest comes from Hensel.

* `psiS`, `psiF`, `Oμ`: `S[z] → K(θ)` and its range `O`; `S[z] → Fk[z]/(μ̄)`.
* `ker_psiS_le`, `redO`, `redO_rr`: the reduction `O → Fk[z]/(μ̄)` is well defined (division by the monic lift of
  `μ`, and `μ̄ ∣ rc μ`).
* `liftS`, `elemO`, `redO_elemO`: integral polynomials as elements of `O`; their reductions.
* `rhoS`, `map_sub_rhoS`, `map_red_rhoS`: `a(x(t))` over `O`, against `rhoW` on both sides.
* `sigma_y_root` (any field): the `y`-series of an expansion splits as `Y_N + t^N Z` with `Z` a root of `fPS`.
* `hensel_vals`: the check's two Hensel conjuncts read on any `F̃` with `fPS = t^M F̃`.
* **`exists_intY`**: Mathlib's Hensel (the project's non-monic copy `exists_isRoot_of_isAdicComplete`, on
  `O⟦t⟧` at `(t)`, complete by `inferInstance`) gives the integral root; `root_unique` over `K(θ)` and over
  `Fk[z]/(μ̄)` identifies its two images with the expansions' series.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CompPoly Risch Risch.GC Polynomial
open Risch.GC.C6 (RedData PI rc rcL IL rcC rcB rcMC IC IB IMC)
open Risch.GC.C6c.Gate (ModRed)
open Risch.AlgC (IrrCertSystem)

namespace Risch.GC.C6c3b

local notation "tp" => CPolynomial.toPoly

/-! ## Power series helpers -/

section PSH

lemma cc_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (φ : PowerSeries A) :
    PowerSeries.constantCoeff (PowerSeries.map f φ) = f (PowerSeries.constantCoeff φ) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

lemma map_cc_comm {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (G : (PowerSeries A)[X]) :
    (G.map (PowerSeries.map f)).map PowerSeries.constantCoeff = (G.map PowerSeries.constantCoeff).map f := by
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1

lemma eval_map_hom {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (p : A[X]) (a : A) :
    (p.map f).eval (f a) = f (p.eval a) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]

/-- An injective map on coefficients reflects `t^k ∣ ·`. -/
lemma X_pow_dvd_of_map {A B : Type*} [CommRing A] [CommRing B] {f : A →+* B} (hf : Function.Injective f)
    {φ : PowerSeries A} {k : ℕ} (h : PowerSeries.X ^ k ∣ PowerSeries.map f φ) : PowerSeries.X ^ k ∣ φ := by
  rw [PowerSeries.X_pow_dvd_iff] at h ⊢
  intro m hm
  have := h m hm
  rw [PowerSeries.coeff_map] at this
  exact hf (this.trans (map_zero f).symm)

lemma X_pow_dvd_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) {φ : PowerSeries A} {k : ℕ}
    (h : PowerSeries.X ^ k ∣ φ) : PowerSeries.X ^ k ∣ PowerSeries.map f φ := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨PowerSeries.map f c, by rw [map_mul, map_pow, PowerSeries.map_X]⟩

lemma map_injective_ps {A B : Type*} [CommRing A] [CommRing B] {f : A →+* B} (hf : Function.Injective f) :
    Function.Injective (PowerSeries.map f) := by
  intro a b h
  ext n
  have := congrArg (PowerSeries.coeff n) h
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at this
  exact hf this

end PSH

/-! ## The integral subring `O = S[θ]` and its reduction -/

section Ring

variable {K Fk : Type} [Field K] [DecidableEq K] [Field Fk] [DecidableEq Fk] (q : RedData K Fk)

/-- `S[z] → K[z]/(μ)`. -/
noncomputable def psiS (μ : Poly K) : (q.S)[X] →+* Risch.GC.K.Kμ μ :=
  (AdjoinRoot.mk (tp μ)).comp (Polynomial.mapRingHom q.S.subtype)

/-- `S[z] → Fk[z]/(μ̄)`. -/
noncomputable def psiF (μk : Poly Fk) : (q.S)[X] →+* Risch.GC.K.Kμ μk :=
  (AdjoinRoot.mk (tp μk)).comp (Polynomial.mapRingHom q.φ)

/-- The integral subring `O = S[θ] ⊆ K(θ)`. -/
noncomputable abbrev Oμ (μ : Poly K) : Subring (Risch.GC.K.Kμ μ) := (psiS q μ).range

variable {q}

lemma ker_psiS_le {μ : Poly K} {μk : Poly Fk} (hm : ModRed q μ μk) :
    RingHom.ker (psiS q μ) ≤ RingHom.ker (psiF q μk) := by
  intro g hg
  rw [RingHom.mem_ker] at hg ⊢
  obtain ⟨μ', hμ'⟩ := (Risch.GC.C6.mem_PI q).1 hm.int
  have hμm : μ'.Monic := by
    refine Polynomial.monic_of_injective (f := q.S.subtype) Subtype.val_injective ?_
    rw [← hμ']; exact hm.monic
  have hdvd : tp μ ∣ g.map q.S.subtype := AdjoinRoot.mk_eq_zero.1 hg
  have hmod : g %ₘ μ' = 0 := by
    apply Polynomial.map_injective q.S.subtype Subtype.val_injective
    rw [Polynomial.map_modByMonic _ hμm, ← hμ', Polynomial.map_zero]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd hm.monic).2 hdvd
  have hg' : g = μ' * (g /ₘ μ') := by
    have := Polynomial.modByMonic_add_div g μ'
    rw [hmod, zero_add] at this
    exact this.symm
  show AdjoinRoot.mk (tp μk) (g.map q.φ) = 0
  rw [hg', Polynomial.map_mul, map_mul, ← Risch.GC.C6.rc_eq_map q hμ', AdjoinRoot.mk_eq_zero.2 hm.dvd, zero_mul]

/-- **The reduction `O → Fk[z]/(μ̄)`.** -/
noncomputable def redO {μ : Poly K} {μk : Poly Fk} (hm : ModRed q μ μk) : Oμ q μ →+* Risch.GC.K.Kμ μk :=
  (Ideal.Quotient.lift (RingHom.ker (psiS q μ).rangeRestrict) (psiF q μk) (fun g hg => by
      rw [RingHom.ker_rangeRestrict] at hg
      exact ker_psiS_le hm hg)).comp
    (RingHom.quotientKerEquivOfSurjective (psiS q μ).rangeRestrict_surjective).symm.toRingHom

lemma redO_rr {μ : Poly K} {μk : Poly Fk} (hm : ModRed q μ μk) (g : (q.S)[X]) :
    redO hm ((psiS q μ).rangeRestrict g) = psiF q μk g := by
  simp only [redO, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingHom.quotientKerEquivOfSurjective_symm_apply]
  exact Ideal.Quotient.lift_mk _ _ _

open Classical in
variable (q) in
/-- A lift to `S[z]` of an integral polynomial (`0` otherwise). -/
noncomputable def liftS (a : Poly K) : (q.S)[X] :=
  if h : a ∈ PI q then Classical.choose ((Risch.GC.C6.mem_PI q).1 h) else 0

lemma liftS_spec {a : Poly K} (ha : a ∈ PI q) : tp a = (liftS q a).map q.S.subtype := by
  rw [liftS, dite_eq_left_of_eq_true (eq_true ha)]
  exact Classical.choose_spec ((Risch.GC.C6.mem_PI q).1 ha)

lemma liftS_red {a : Poly K} (ha : a ∈ PI q) : (liftS q a).map q.φ = tp (rc q a) :=
  (Risch.GC.C6.rc_eq_map q (liftS_spec ha)).symm

variable (q) in
/-- An integral polynomial in `θ` as an element of `O`. -/
noncomputable def elemO (μ : Poly K) (a : Poly K) : Oμ q μ := (psiS q μ).rangeRestrict (liftS q a)

lemma elemO_coe {μ : Poly K} {a : Poly K} (ha : a ∈ PI q) : (elemO q μ a : Risch.GC.K.Kμ μ) = Risch.GC.K.ev μ a := by
  show AdjoinRoot.mk (tp μ) ((liftS q a).map q.S.subtype) = _
  rw [← liftS_spec ha]; rfl

lemma redO_elemO {μ : Poly K} {μk : Poly Fk} (hm : ModRed q μ μk) {a : Poly K} (ha : a ∈ PI q) :
    redO hm (elemO q μ a) = Risch.GC.K.ev μk (rc q a) := by
  rw [elemO, redO_rr]
  show AdjoinRoot.mk (tp μk) ((liftS q a).map q.φ) = _
  rw [liftS_red ha]; rfl

/-- The constants `S → O`. -/
noncomputable def constO (μ : Poly K) : q.S →+* Oμ q μ := (psiS q μ).rangeRestrict.comp Polynomial.C

/-- **`a(x(t))` over `O`**, for `x(t) = α + c tᵉ` with `α, c ∈ O`. -/
noncomputable def rhoS {μ : Poly K} (xO : PowerSeries (Oμ q μ)) : (q.S)[X] →+* PowerSeries (Oμ q μ) :=
  Polynomial.eval₂RingHom ((PowerSeries.C).comp (constO μ)) xO

lemma map_sub_rhoS {μ : Poly K} (xO : PowerSeries (Oμ q μ)) (g : (q.S)[X]) :
    PowerSeries.map (Oμ q μ).subtype (rhoS xO g) =
      Polynomial.aeval (PowerSeries.map (Oμ q μ).subtype xO) (g.map q.S.subtype) := by
  have h : (PowerSeries.map (Oμ q μ).subtype).comp (rhoS xO) =
      ((Polynomial.aeval (PowerSeries.map (Oμ q μ).subtype xO)).toRingHom).comp
        (Polynomial.mapRingHom q.S.subtype) := by
    refine Polynomial.ringHom_ext (fun s => ?_) ?_
    · simp only [rhoS, RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, PowerSeries.map_C,
        Polynomial.coe_mapRingHom, Polynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C]
      rw [PowerSeries.algebraMap_apply]
      congr 1
      show AdjoinRoot.mk (tp μ) ((Polynomial.C s).map q.S.subtype) = _
      rw [Polynomial.map_C]; rfl
    · simp only [rhoS, RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
        Polynomial.coe_mapRingHom, Polynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X]
  exact RingHom.congr_fun h g

lemma map_red_rhoS {μ : Poly K} {μk : Poly Fk} (hm : ModRed q μ μk) (xO : PowerSeries (Oμ q μ)) (g : (q.S)[X]) :
    PowerSeries.map (redO hm) (rhoS xO g) = Polynomial.aeval (PowerSeries.map (redO hm) xO) (g.map q.φ) := by
  have h : (PowerSeries.map (redO hm)).comp (rhoS xO) =
      ((Polynomial.aeval (PowerSeries.map (redO hm) xO)).toRingHom).comp (Polynomial.mapRingHom q.φ) := by
    refine Polynomial.ringHom_ext (fun s => ?_) ?_
    · simp only [rhoS, RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, PowerSeries.map_C,
        Polynomial.coe_mapRingHom, Polynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C]
      rw [PowerSeries.algebraMap_apply]
      congr 1
      rw [constO, RingHom.comp_apply, redO_rr]
      show AdjoinRoot.mk (tp μk) ((Polynomial.C s).map q.φ) = _
      rw [Polynomial.map_C]; rfl
    · simp only [rhoS, RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
        Polynomial.coe_mapRingHom, Polynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X]
  exact RingHom.congr_fun h g

end Ring

/-! ## The `y`-series of an expansion: `Y_N + t^N Z` with `Z` a root of `fPS` (any field) -/

section YRoot

variable {F : Type} [Field F] [DecidableEq F] {W' : Type} [Inhabited W'] {D : Curve F} [Fact (Irreducible D.toPolyK)]
  [Algebra.IsSeparable (RatFunc F) (FF D)] {w : Risch.GC.K.PlaceWK F W'} [Fact (Irreducible (tp w.μ))]
  {ε : FF D →+* LaurentSeries (Risch.GC.K.Kμ w.μ)} (hε : Risch.GC.K.IsExpansion D w (RingEquiv.refl _) ε)

/-- The tail of `y`'s series past the witnessed `N` coefficients. -/
noncomputable def ytail : PowerSeries (Risch.GC.K.Kμ w.μ) :=
  PowerSeries.mk fun k => PowerSeries.coeff (k + w.ys.length) (Risch.GC.K.sigmaW hε (Risch.GC.K.yOC D))

lemma sigma_y_split : Risch.GC.K.sigmaW hε (Risch.GC.K.yOC D) =
    Risch.GC.K.yPS w + PowerSeries.X ^ w.ys.length * ytail hε := by
  ext k
  rw [map_add, PowerSeries.coeff_X_pow_mul', Risch.GC.K.yPS, PowerSeries.coeff_mk]
  by_cases hk : k < w.ys.length
  · rw [if_neg (by omega), add_zero, Risch.GC.K.coeff_sigma_yOC hε k hk]
  · rw [if_pos (by omega), Risch.GC.K.lget_eq_zero (by omega), map_zero, zero_add, ytail, PowerSeries.coeff_mk,
      Nat.sub_add_cancel (by omega)]

lemma ytail_cc : PowerSeries.constantCoeff (ytail hε) = Risch.GC.K.ev w.μ w.z0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ytail, PowerSeries.coeff_mk, zero_add]
  have h1 := hε.2.2.1
  rw [show yF D = (Risch.GC.K.yOC D).1 from rfl, ← Risch.GC.K.ofPS_sigma ε (Risch.GC.K.rhoW w)
    (Risch.GC.K.eps_algebraMap hε), HahnSeries.ofPowerSeries_apply_coeff] at h1
  exact h1

/-- The curve's coefficients in the order `fPS` sums them. -/
lemma sum_coefA_yF : ∑ i ∈ Finset.range (D.n + 1), algebraMap F[X] (FF D) (tp (Risch.GC.K.coefA D i)) * yF D ^ i =
    0 := by
  have h := Risch.GC.K.eval₂_curve_yF D
  rw [Curve.toPoly] at h
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
    Polynomial.eval₂_C] at h
  rw [Finset.sum_range_succ, ← h, add_comm]
  congr 1
  · rw [Risch.GC.K.coefA, if_pos rfl, CPolynomial.toPoly_one, map_one, one_mul]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Risch.GC.K.coefA, if_neg (Finset.mem_range.1 hi).ne]

set_option synthInstance.maxHeartbeats 200000 in
lemma ytail_root : (Risch.GC.K.fPS D w).eval (ytail hε) = 0 := by
  rw [Risch.GC.K.fPS, Risch.GC.list_sum_range, Polynomial.eval_finsetSum]
  simp only [Risch.GC.K.yZ, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X]
  rw [← sigma_y_split hε]
  have h0 : ∑ i ∈ Finset.range (D.n + 1), algebraMap F[X] (Risch.GC.K.OC D) (tp (Risch.GC.K.coefA D i)) *
      Risch.GC.K.yOC D ^ i = 0 := by
    apply Subtype.ext
    push_cast
    rw [← sum_coefA_yF]
    exact Finset.sum_congr rfl fun i _ => rfl
  have h1 := congrArg (Risch.GC.K.sigmaW hε) h0
  rw [map_zero, map_sum (Risch.GC.K.sigmaW hε)] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, Risch.GC.K.sigma_algebraMap]
  rfl

end YRoot

/-! ## The check's Hensel conjuncts on any `F̃` with `fPS = t^M F̃` -/

section HVals

variable {F : Type} [Field F] [DecidableEq F] {W' : Type} [Inhabited W'] {D : Curve F} {w : Risch.GC.K.PlaceWK F W'}

lemma hensel_vals (hμ : (tp w.μ).Monic) {T : ℕ} (hT : w.M < T)
    (hv : nred w.μ ((List.range ((w.G D T).map fun s => lget s w.M).length).foldl
      (fun a i => a + lget ((w.G D T).map fun s => lget s w.M) i * w.z0 ^ i) 0) = 0)
    (hd : nred w.μ ((List.range ((w.G D T).map fun s => lget s w.M).length).foldl
      (fun a (i : ℕ) => a + pCK (i : F) * lget ((w.G D T).map fun s => lget s w.M) i * w.z0 ^ (i - 1)) 0 *
        w.dinv) = 1)
    (Ft : (PowerSeries (Risch.GC.K.Kμ w.μ))[X]) (hFt : Risch.GC.K.fPS D w = Polynomial.C (PowerSeries.X ^ w.M) * Ft) :
    (Ft.map PowerSeries.constantCoeff).eval (Risch.GC.K.ev w.μ w.z0) = 0 ∧
      (Ft.map PowerSeries.constantCoeff).derivative.eval (Risch.GC.K.ev w.μ w.z0) * Risch.GC.K.ev w.μ w.dinv = 1 := by
  set hZ := (w.G D T).map fun s => lget s w.M with hZdef
  have hbar : ∀ i, (Ft.map PowerSeries.constantCoeff).coeff i = Risch.GC.K.ev w.μ (lget hZ i) := by
    intro i
    rw [Polynomial.coeff_map, hZdef, Risch.GC.K.lget_map_lget, Risch.GC.K.zapprox_G D w hμ T i w.M hT, hFt,
      Polynomial.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    simp only [le_refl, ite_true, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff]
  have hbar0 : ∀ i, hZ.length ≤ i → (Ft.map PowerSeries.constantCoeff).coeff i = 0 := fun i hi => by
    rw [hbar, Risch.GC.K.lget_eq_zero hi, map_zero]
  refine ⟨?_, ?_⟩
  · rw [Risch.GC.K.eval_eq_sum_of_coeff _ _ hbar0, ← map_zero (Risch.GC.K.ev w.μ), ← hv, Risch.GC.K.ev_nred hμ,
      Risch.GC.K.foldl_add_range, zero_add, map_sum]
    simp only [hbar, map_mul, map_pow]
  · have h1 : Risch.GC.K.ev w.μ (nred w.μ ((List.range hZ.length).foldl (fun a (i : ℕ) =>
        a + pCK (i : F) * lget hZ i * w.z0 ^ (i - 1)) 0 * w.dinv)) = 1 := by rw [hd, map_one]
    rw [Risch.GC.K.ev_nred hμ, map_mul, Risch.GC.K.foldl_add_range, zero_add, map_sum] at h1
    rw [Risch.GC.K.derivative_eval_eq_sum_of_coeff _ _ hbar0, ← h1]
    simp only [hbar, map_mul, map_pow, Risch.GC.K.ev_pC, map_natCast]
    exact congrArg (· * Risch.GC.K.ev w.μ w.dinv) (Finset.sum_congr rfl fun i _ => by ring)

end HVals

/-! ## The integral `y`-series -/

section IntY

variable {K Fk : Type} [Field K] [DecidableEq K] [Field Fk] [DecidableEq Fk] {q : RedData K Fk}
  {W W' : Type} [Inhabited W] [Inhabited W']

/-- **What the reduced witness needs**: `wb`'s data are the reductions of `w`'s (integral), and `wb.μ` is a factor
of `rc μ` (`ModRed`). Untrusted bookkeeping (not a definition of S10's statement). -/
structure RedWit (q : RedData K Fk) (w : Risch.GC.K.PlaceWK K W) (wb : Risch.GC.K.PlaceWK Fk W') : Prop where
  mod : ModRed q w.μ wb.μ
  iα : w.α ∈ PI q
  ic : w.c ∈ PI q
  iz0 : w.z0 ∈ PI q
  idinv : w.dinv ∈ PI q
  iys : IL q w.ys
  α : wb.α = rc q w.α
  c : wb.c = rc q w.c
  e : wb.e = w.e
  ys : wb.ys = rcL q w.ys
  z0 : wb.z0 = rc q w.z0

variable {w : Risch.GC.K.PlaceWK K W} {wb : Risch.GC.K.PlaceWK Fk W'}

/-- `x(t) = α + c tᵉ` over `O`. -/
noncomputable def xO (q : RedData K Fk) (w : Risch.GC.K.PlaceWK K W) : PowerSeries (Oμ q w.μ) :=
  PowerSeries.C (elemO q w.μ w.α) + PowerSeries.C (elemO q w.μ w.c) * PowerSeries.X ^ w.e

/-- `Y_N(t)` over `O`. -/
noncomputable def yO (q : RedData K Fk) (w : Risch.GC.K.PlaceWK K W) : PowerSeries (Oμ q w.μ) :=
  PowerSeries.mk fun k => elemO q w.μ (lget w.ys k)

lemma map_sub_xO (h : RedWit q w wb) : PowerSeries.map (Oμ q w.μ).subtype (xO q w) = Risch.GC.K.xPS w := by
  rw [xO, Risch.GC.K.xPS, map_add, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_C, PowerSeries.map_X]
  simp only [Subring.coe_subtype, elemO_coe h.iα, elemO_coe h.ic]

lemma map_red_xO (h : RedWit q w wb) : PowerSeries.map (redO h.mod) (xO q w) = Risch.GC.K.xPS wb := by
  rw [xO, Risch.GC.K.xPS, map_add, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_C, PowerSeries.map_X,
    redO_elemO h.mod h.iα, redO_elemO h.mod h.ic, h.α, h.c, h.e]

lemma map_sub_yO (h : RedWit q w wb) : PowerSeries.map (Oμ q w.μ).subtype (yO q w) = Risch.GC.K.yPS w := by
  ext k
  rw [yO, PowerSeries.coeff_map, PowerSeries.coeff_mk, Risch.GC.K.yPS, PowerSeries.coeff_mk, Subring.coe_subtype,
    elemO_coe (Risch.GC.C6.lget_mem q h.iys k)]

lemma map_red_yO (h : RedWit q w wb) : PowerSeries.map (redO h.mod) (yO q w) = Risch.GC.K.yPS wb := by
  ext k
  rw [yO, PowerSeries.coeff_map, PowerSeries.coeff_mk, Risch.GC.K.yPS, PowerSeries.coeff_mk,
    redO_elemO h.mod (Risch.GC.C6.lget_mem q h.iys k), h.ys, Risch.GC.C6.lget_rcL]

lemma len_ys (h : RedWit q w wb) : wb.ys.length = w.ys.length := by rw [h.ys, List.length_map]

/-- `a(x(t))` over `O`, against `rhoW` on both sides. -/
lemma rhoW_eq_sub (h : RedWit q w wb) {a : Poly K} (ha : a ∈ PI q) :
    Risch.GC.K.rhoW w (tp a) = PowerSeries.map (Oμ q w.μ).subtype (rhoS (xO q w) (liftS q a)) := by
  rw [map_sub_rhoS, map_sub_xO h, ← liftS_spec ha]; rfl

lemma rhoW_eq_red (h : RedWit q w wb) {a : Poly K} (ha : a ∈ PI q) :
    Risch.GC.K.rhoW wb (tp (rc q a)) = PowerSeries.map (redO h.mod) (rhoS (xO q w) (liftS q a)) := by
  rw [map_red_rhoS, map_red_xO h, liftS_red ha]; rfl

lemma coefA_mem {D : Curve K} (hD : IC q D) (i : ℕ) : Risch.GC.K.coefA D i ∈ PI q := by
  unfold Risch.GC.K.coefA
  split_ifs
  · exact (PI q).one_mem
  · exact Risch.GC.C6.lget_mem q hD i

lemma coefA_rc (D : Curve K) (i : ℕ) : Risch.GC.K.coefA (rcC q D) i = rc q (Risch.GC.K.coefA D i) := by
  unfold Risch.GC.K.coefA
  rw [show (rcC q D).n = D.n from rfl]
  split_ifs
  · exact (Risch.GC.C6.rc_one q).symm
  · exact Risch.GC.C6.lget_rcL q D.low i

/-- `f(x(t), Y_N + t^N Z)` over `O`. -/
noncomputable def fO (q : RedData K Fk) (D : Curve K) (w : Risch.GC.K.PlaceWK K W) : (PowerSeries (Oμ q w.μ))[X] :=
  ((List.range (D.n + 1)).map fun i => Polynomial.C (rhoS (xO q w) (liftS q (Risch.GC.K.coefA D i))) *
    (Polynomial.C (yO q w) + Polynomial.C (PowerSeries.X ^ w.ys.length) * Polynomial.X) ^ i).sum

lemma map_sub_fO (h : RedWit q w wb) {D : Curve K} (hD : IC q D) :
    (fO q D w).map (PowerSeries.map (Oμ q w.μ).subtype) = Risch.GC.K.fPS D w := by
  rw [fO, ← Polynomial.coe_mapRingHom, map_list_sum, List.map_map, Risch.GC.K.fPS]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_add, Polynomial.map_C, Polynomial.map_X, map_pow, PowerSeries.map_X, map_sub_yO h]
  rw [← rhoW_eq_sub h (coefA_mem hD i)]
  simp only [Risch.GC.K.yZ, Risch.GC.K.rhoW, map_pow]
  rfl

lemma map_red_fO (h : RedWit q w wb) {D : Curve K} (hD : IC q D) :
    (fO q D w).map (PowerSeries.map (redO h.mod)) = Risch.GC.K.fPS (rcC q D) wb := by
  rw [fO, ← Polynomial.coe_mapRingHom, map_list_sum, List.map_map, Risch.GC.K.fPS]
  rw [show (rcC q D).n = D.n from rfl]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_add, Polynomial.map_C, Polynomial.map_X, map_pow, PowerSeries.map_X, map_red_yO h]
  rw [← rhoW_eq_red h (coefA_mem hD i), ← coefA_rc, Risch.GC.K.yZ, len_ys h]
  simp only [Risch.GC.K.rhoW, map_pow]
  rfl

variable [Fact (Irreducible (tp w.μ))] [Fact (Irreducible (tp wb.μ))]

/-- **D3a `exists_intY`. The whole `y`-series is integral and reduces.** For a checked witness `w` (any basis)
with integral data, on an integral curve `D`, and any expansions `ε` at `w` and `ε₀` at `wb` on `rcC q D`: one
`Y ∈ O⟦t⟧` maps to `σ(y)` in `K(θ)⟦t⟧` and to `σ₀(ȳ)` in `(Fk[z]/μ̄)⟦t⟧`. -/
theorem exists_intY (h : RedWit q w wb) (S : IrrCertSystem K W) {D : Curve K} [Fact (Irreducible D.toPolyK)]
    [Algebra.IsSeparable (RatFunc K) (FF D)] (hD : IC q D) {Bw : OrderBasis K} {π : Poly K}
    (hw : Risch.GC.K.checkPlaceK S D Bw π w = true)
    [Fact (Irreducible (rcC q D).toPolyK)] [Algebra.IsSeparable (RatFunc Fk) (FF (rcC q D))]
    {ε : FF D →+* LaurentSeries (Risch.GC.K.Kμ w.μ)} (hε : Risch.GC.K.IsExpansion D w (RingEquiv.refl _) ε)
    {ε0 : FF (rcC q D) →+* LaurentSeries (Risch.GC.K.Kμ wb.μ)}
    (hε0 : Risch.GC.K.IsExpansion (rcC q D) wb (RingEquiv.refl _) ε0) :
    ∃ Y : PowerSeries (Oμ q w.μ),
      PowerSeries.map (Oμ q w.μ).subtype Y = Risch.GC.K.sigmaW hε (Risch.GC.K.yOC D) ∧
      PowerSeries.map (redO h.mod) Y = Risch.GC.K.sigmaW hε0 (Risch.GC.K.yOC (rcC q D)) := by
  -- the check's Hensel conjuncts
  have hw' := hw
  simp only [Risch.GC.K.checkPlaceK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hw'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, -⟩, _⟩, -⟩, -⟩, _⟩, -⟩, _⟩, ⟨hz, hv, hd⟩⟩, _⟩, _⟩ := hw'
  have hμm : (tp w.μ).Monic := h.mod.monic
  set M := w.M
  set N := w.ys.length
  set ιO := (Oμ q w.μ).subtype
  have hιO : Function.Injective ιO := Subtype.val_injective
  -- the low coefficients of `fO` vanish, so `fO = t^M F̃`
  have hlow : ∀ i, ∀ j < M, PowerSeries.coeff j ((fO q D w).coeff i) = 0 := by
    intro i j hj
    have h1 := Risch.GC.K.fPS_coeff_low (C := D) hμm (by omega) hz i j hj
    rw [← map_sub_fO h hD, Polynomial.coeff_map, PowerSeries.coeff_map] at h1
    exact hιO (h1.trans (map_zero ιO).symm)
  obtain ⟨Ft, hFt⟩ : Polynomial.C (PowerSeries.X ^ M) ∣ fO q D w :=
    (Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun i => PowerSeries.X_pow_dvd_iff.2 fun j hj => hlow i j hj
  have hFtK : Risch.GC.K.fPS D w = Polynomial.C (PowerSeries.X ^ M) * Ft.map (PowerSeries.map ιO) := by
    rw [← map_sub_fO h hD, hFt, Polynomial.map_mul, Polynomial.map_C, map_pow, PowerSeries.map_X]
  have hFtF : Risch.GC.K.fPS (rcC q D) wb = Polynomial.C (PowerSeries.X ^ M) * Ft.map (PowerSeries.map (redO h.mod)) := by
    rw [← map_red_fO h hD, hFt, Polynomial.map_mul, Polynomial.map_C, map_pow, PowerSeries.map_X]
  obtain ⟨hK1, hK2⟩ := hensel_vals hμm (lt_max_of_lt_left (Nat.lt_succ_self M)) hv hd _ hFtK
  -- the same over `O`
  set z0O := elemO q w.μ w.z0
  set dO := elemO q w.μ w.dinv
  have hz0 : ιO z0O = Risch.GC.K.ev w.μ w.z0 := elemO_coe h.iz0
  have hdO : ιO dO = Risch.GC.K.ev w.μ w.dinv := elemO_coe h.idinv
  have hO1 : (Ft.map PowerSeries.constantCoeff).eval z0O = 0 := by
    apply hιO
    rw [← eval_map_hom, ← map_cc_comm, hz0, hK1, map_zero]
  have hO2 : (Ft.map PowerSeries.constantCoeff).derivative.eval z0O * dO = 1 := by
    apply hιO
    rw [map_mul, ← eval_map_hom, ← Polynomial.derivative_map, ← map_cc_comm, hz0, hdO, hK2, map_one]
  -- Hensel in `O⟦t⟧` (Mathlib's argument, no monicity)
  have hev : ∀ (G : (PowerSeries (Oμ q w.μ))[X]) (a : Oμ q w.μ),
      PowerSeries.constantCoeff (G.eval (PowerSeries.C a)) = (G.map PowerSeries.constantCoeff).eval a := by
    intro G a
    have := eval_map_hom PowerSeries.constantCoeff G (PowerSeries.C a)
    rw [PowerSeries.constantCoeff_C] at this
    exact this.symm
  obtain ⟨Z, hZ, hZ0⟩ := Risch.GC.exists_isRoot_of_isAdicComplete (Ideal.span {PowerSeries.X}) Ft
    (PowerSeries.C z0O) (by rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, hev, hO1]) (by
      apply IsUnit.map
      rw [PowerSeries.isUnit_iff_constantCoeff, hev, ← Polynomial.derivative_map]
      exact ⟨⟨_, dO, hO2, by rw [mul_comm]; exact hO2⟩, rfl⟩)
  have hZc : PowerSeries.constantCoeff Z = z0O := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_eq_zero] at hZ0
    exact hZ0
  have hXM : ∀ {E : Type} [Field E], (PowerSeries.X ^ M : PowerSeries E) ≠ 0 :=
    fun {E} _ => pow_ne_zero _ PowerSeries.X_ne_zero
  refine ⟨yO q w + PowerSeries.X ^ N * Z, ?_, ?_⟩
  · -- over `K(θ)`: uniqueness of the Hensel root
    have hroot1 : (Ft.map (PowerSeries.map ιO)).IsRoot (ytail hε) := by
      have := ytail_root hε
      rw [hFtK, Polynomial.eval_mul, Polynomial.eval_C] at this
      exact (mul_eq_zero.1 this).resolve_left hXM
    have hroot2 : (Ft.map (PowerSeries.map ιO)).IsRoot (PowerSeries.map ιO Z) := by
      show Polynomial.eval _ _ = 0
      rw [eval_map_hom, hZ.eq_zero, map_zero]
    have hder : ((Ft.map (PowerSeries.map ιO)).map PowerSeries.constantCoeff).derivative.eval
        (Risch.GC.K.ev w.μ w.z0) ≠ 0 := fun h0 => by
      have h1 : ιO ((Ft.map PowerSeries.constantCoeff).derivative.eval z0O) = 0 := by
        rw [← eval_map_hom, ← Polynomial.derivative_map, ← map_cc_comm, hz0]; exact h0
      have := hO2
      rw [hιO (h1.trans (map_zero ιO).symm), zero_mul] at this
      exact zero_ne_one this
    have huniq := Risch.AlgC.M4.P6.root_unique _ _ hder _ _ hroot1 hroot2 (ytail_cc hε)
      (by rw [cc_map, hZc, hz0])
    rw [map_add, map_mul, map_pow, PowerSeries.map_X, map_sub_yO h, ← huniq, ← sigma_y_split hε]
  · -- over `Fk[z]/μ̄`: the same
    have hroot1 : (Ft.map (PowerSeries.map (redO h.mod))).IsRoot (ytail hε0) := by
      have := ytail_root hε0
      rw [hFtF, Polynomial.eval_mul, Polynomial.eval_C] at this
      exact (mul_eq_zero.1 this).resolve_left hXM
    have hroot2 : (Ft.map (PowerSeries.map (redO h.mod))).IsRoot (PowerSeries.map (redO h.mod) Z) := by
      show Polynomial.eval _ _ = 0
      rw [eval_map_hom, hZ.eq_zero, map_zero]
    have hz0F : redO h.mod z0O = Risch.GC.K.ev wb.μ wb.z0 := by rw [redO_elemO h.mod h.iz0, h.z0]
    have hder : ((Ft.map (PowerSeries.map (redO h.mod))).map PowerSeries.constantCoeff).derivative.eval
        (Risch.GC.K.ev wb.μ wb.z0) ≠ 0 := fun h0 => by
      have h1 : redO h.mod ((Ft.map PowerSeries.constantCoeff).derivative.eval z0O) = 0 := by
        rw [← eval_map_hom, ← Polynomial.derivative_map, ← map_cc_comm, hz0F]; exact h0
      have := congrArg (redO h.mod) hO2
      rw [map_mul, h1, zero_mul, map_one] at this
      exact zero_ne_one this
    have huniq := Risch.AlgC.M4.P6.root_unique _ _ hder _ _ hroot1 hroot2 (ytail_cc hε0)
      (by rw [cc_map, hZc, hz0F])
    rw [map_add, map_mul, map_pow, PowerSeries.map_X, map_red_yO h, ← huniq, sigma_y_split hε0, len_ys h]

end IntY

end Risch.GC.C6c3b
