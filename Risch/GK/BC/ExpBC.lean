import Risch.GK.BC.Data
import Risch.GK.BC.DivBC
import Risch.GC.K.Bridge
/-!
# ADR 0058 part A, S3: a ℚ place's expansion over `K` (for bridges B2, B3)

* `ebc_rho`: `ℚ[z]/(μ) → K[z]/(μk)` for a `K`-factor `μk` of `μ` (`z ↦ z`), injective.
* `ebc_exists_expansion`: a witnessed expansion `ε` of a ℚ place, mapped by `ebc_rho` and extended to
  `FF (CM.mapC φ C)` (`RatFunc.liftRingHom` at `α + c·tᵉ`, then `AdjoinRoot.lift` at `ρ(ε y)`), is an
  expansion of the base-changed witness `(PlaceWK.bcAt φ)` and agrees with `ε` along `bcMap`.
* `ebc_liesOver`: the places of the two expansions correspond with index 1 (orders are kept by the
  injective `ρ`), so `LiesOver C K Q P 1`.
-/

/-!
# ADR 0058 part A, S3, bridge B2: expansions of a place, base-changed

Untrusted helpers.
-/

set_option linter.unusedSectionVars false

namespace Risch.GK.BC

open Polynomial CompPoly Risch.GC IsDedekindDomain
open Risch.AlgC (IrrCertSystem)

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K] [CharZero K]
variable (φ : K₀ →+* K)

/-! ### `ρ : ℚ(θ) → K(θₖ)` -/

section Rho

variable (μ : Poly K₀) (μk : Poly K)

lemma ebc_toPoly_mapP (p : Poly K₀) :
    CPolynomial.toPoly ((CM.pm φ) p) = (CPolynomial.toPoly p).map φ :=
  CPolynomial.toPoly_mapRingHom _ _

lemma ebc_eval₂_root (q : K₀[X]) :
    q.eval₂ ((AdjoinRoot.of (CPolynomial.toPoly μk)).comp φ) (AdjoinRoot.root _) =
      AdjoinRoot.mk (CPolynomial.toPoly μk) (q.map φ) := by
  rw [← Polynomial.eval₂_map, ← AdjoinRoot.aeval_eq]
  rfl

variable {μ μk} in
lemma ebc_rho_ok (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly ((CM.pm φ) μ)) :
    (CPolynomial.toPoly μ).eval₂ ((AdjoinRoot.of (CPolynomial.toPoly μk)).comp φ)
      (AdjoinRoot.root _) = 0 := by
  rw [ebc_eval₂_root, AdjoinRoot.mk_eq_zero, ← ebc_toPoly_mapP]
  exact hdvd

/-- `ρ : ℚ[θ]/(μ) → K[θ]/(μk)`, `θ ↦ θ`, for a factor `μk` of `μ` over `K`. -/
noncomputable def ebc_rho (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly ((CM.pm φ) μ)) :
    AdjoinRoot (CPolynomial.toPoly μ) →+* AdjoinRoot (CPolynomial.toPoly μk) :=
  AdjoinRoot.lift ((AdjoinRoot.of (CPolynomial.toPoly μk)).comp φ)
    (AdjoinRoot.root _) (ebc_rho_ok φ hdvd)

variable {μ μk}

lemma ebc_rho_mk (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly ((CM.pm φ) μ)) (q : K₀[X]) :
    ebc_rho φ μ μk hdvd (AdjoinRoot.mk _ q) = AdjoinRoot.mk _ (q.map φ) := by
  rw [ebc_rho, AdjoinRoot.lift_mk, ebc_eval₂_root]

lemma ebc_rho_mk_toPoly (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly ((CM.pm φ) μ)) (p : Poly K₀) :
    ebc_rho φ μ μk hdvd (AdjoinRoot.mk _ (CPolynomial.toPoly p)) =
      AdjoinRoot.mk _ (CPolynomial.toPoly ((CM.pm φ) p)) := by
  rw [ebc_rho_mk, ebc_toPoly_mapP]

lemma ebc_rho_injective [Fact (Irreducible (CPolynomial.toPoly μ))]
    [Fact (Irreducible (CPolynomial.toPoly μk))]
    (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly ((CM.pm φ) μ)) :
    Function.Injective (ebc_rho φ μ μk hdvd) :=
  (ebc_rho φ μ μk hdvd).injective

/-- `hc` of the expansion lemmas from its ℚ form (`c` a unit mod `μ`). -/
lemma ebc_hc_of [Fact (Irreducible (CPolynomial.toPoly μ))] [Fact (Irreducible (CPolynomial.toPoly μk))]
    (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly ((CM.pm φ) μ)) {c : Poly K₀}
    (h : AdjoinRoot.mk (CPolynomial.toPoly μ) (CPolynomial.toPoly c) ≠ 0) :
    AdjoinRoot.mk (CPolynomial.toPoly μk) (CPolynomial.toPoly ((CM.pm φ) c)) ≠ 0 := by
  rw [← ebc_rho_mk_toPoly φ hdvd]
  exact (map_ne_zero_iff _ (ebc_rho_injective φ hdvd)).2 h

end Rho

/-! ### Coefficientwise maps of Laurent series -/

section MapL

variable {A B : Type} [CommRing A] [CommRing B]

/-- `HahnSeries.map` as a ring hom of Laurent series. -/
noncomputable def ebc_mapL (f : A →+* B) : LaurentSeries A →+* LaurentSeries B where
  toFun x := x.map f
  map_one' := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_mul' x y := HahnSeries.map_mul (f : A →ₙ+* B)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

lemma ebc_mapL_apply (f : A →+* B) (x : LaurentSeries A) : ebc_mapL f x = x.map f := rfl

lemma ebc_mapL_coeff (f : A →+* B) (x : LaurentSeries A) (n : ℤ) :
    (ebc_mapL f x).coeff n = f (x.coeff n) := rfl

lemma ebc_mapL_C (f : A →+* B) (a : A) : ebc_mapL f (HahnSeries.C a) = HahnSeries.C (f a) :=
  HahnSeries.map_C a f

lemma ebc_mapL_single (f : A →+* B) : ebc_mapL f (HahnSeries.single 1 1) = HahnSeries.single 1 1 := by
  ext n
  rw [ebc_mapL_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

lemma ebc_orderTop_mapL (f : A →+* B) (hf : Function.Injective f) (x : LaurentSeries A) :
    (ebc_mapL f x).orderTop = x.orderTop := by
  by_cases hx : x = 0
  · rw [hx, map_zero]; simp
  have hne : x.orderTop ≠ ⊤ := HahnSeries.orderTop_ne_top.2 hx
  obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.1 hne
  rw [← hg]
  refine HahnSeries.orderTop_eq_of_le ?_ ?_
  · rw [HahnSeries.mem_support, ebc_mapL_coeff]
    intro h
    exact HahnSeries.coeff_orderTop_ne hg.symm (hf (h.trans (map_zero f).symm))
  · intro g' hg'
    rw [HahnSeries.mem_support, ebc_mapL_coeff] at hg'
    have h0 : x.coeff g' ≠ 0 := fun h => hg' (by rw [h, map_zero])
    have := HahnSeries.orderTop_le_of_coeff_ne_zero h0
    rw [← hg] at this
    exact_mod_cast this

end MapL

/-! ### Valuations from their closed balls -/

lemma ebc_eq_of_forall_le_exp {a b : WithZero (Multiplicative ℤ)}
    (h : ∀ k : ℤ, a ≤ WithZero.exp k ↔ b ≤ WithZero.exp k) : a = b := by
  have key : ∀ a b : WithZero (Multiplicative ℤ),
      (∀ k : ℤ, a ≤ WithZero.exp k ↔ b ≤ WithZero.exp k) → a ≤ b := by
    intro a b h
    by_cases hb : b = 0
    · subst hb
      by_contra hne
      have ha : a ≠ 0 := fun h0 => hne (by rw [h0])
      have h1 := (h (WithZero.log a - 1)).2 zero_le
      have h3 : WithZero.exp (WithZero.log a) ≤ WithZero.exp (WithZero.log a - 1) := by
        rwa [WithZero.exp_log ha]
      rw [WithZero.exp_le_exp] at h3
      omega
    · rw [← WithZero.exp_log hb]
      exact (h _).2 (by rw [WithZero.exp_log hb])
  exact le_antisymm (key a b h) (key b a fun k => (h k).symm)

lemma ebc_map_refl {R : Type} [CommRing R] (x : LaurentSeries R) :
    HahnSeries.map x (RingEquiv.refl R).toRingHom = x := by
  ext; rfl

lemma ebc_lget_map (l : List (Poly K₀)) (i : ℕ) :
    lget (l.map ((CM.pm φ))) i = (CM.pm φ) (lget l i) := by
  unfold lget
  have h0 : (0 : Poly K) = (CM.pm φ) 0 := (map_zero _).symm
  rw [h0, List.getD_map]

/-! ### The base-changed expansion -/

section Exp

variable {W₀ W : Type} [Inhabited W₀] [Inhabited W]
variable (C : Curve K₀) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CM.mapC φ C).toPolyK)]
variable (S : IrrCertSystem K W) (w : Risch.GC.K.PlaceWK K₀ W₀)
  [Fact (Irreducible (CPolynomial.toPoly w.μ))]
variable (μk πj : Poly K) [Fact (Irreducible (CPolynomial.toPoly μk))]

/-- `x(t) = α + c tᵉ` over `K(θₖ)`. -/
noncomputable def ebc_xP : PowerSeries (AdjoinRoot (CPolynomial.toPoly μk)) :=
  PowerSeries.C (AdjoinRoot.mk _ (CPolynomial.toPoly ((CM.pm φ) w.α))) +
    PowerSeries.C (AdjoinRoot.mk _ (CPolynomial.toPoly ((CM.pm φ) w.c))) * PowerSeries.X ^ w.e

lemma ebc_xSeries_bc :
    ((PlaceWK.bcAt φ) S w μk πj).xSeries = HahnSeries.ofPowerSeries ℤ _ (ebc_xP φ w μk) := rfl

variable {w μk} in
lemma ebc_mapL_xSeries (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly ((CM.pm φ) w.μ)) :
    ebc_mapL (ebc_rho φ w.μ μk hdvd) w.xSeries = HahnSeries.ofPowerSeries ℤ _ (ebc_xP φ w μk) := by
  simp only [Risch.GC.K.PlaceWK.xSeries, ebc_xP, map_add, map_mul, map_pow,
    HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X, ebc_mapL_C, ebc_mapL_single,
    ebc_rho_mk_toPoly]

/-- `ψ : K[x] → K(θₖ)((t))`, `x ↦ α + c tᵉ`. -/
noncomputable def ebc_psi : K[X] →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly μk)) :=
  (HahnSeries.ofPowerSeries ℤ _).comp
    (Polynomial.eval₂RingHom (PowerSeries.C.comp (algebraMap K _)) (ebc_xP φ w μk))

instance ebc_factBC : Fact (Irreducible (CPolynomial.toPoly ((PlaceWK.bcAt φ) S w μk πj).μ)) :=
  ‹Fact (Irreducible (CPolynomial.toPoly μk))›

variable {w μk}

lemma ebc_psi_ne_zero (hc : AdjoinRoot.mk (CPolynomial.toPoly μk) (CPolynomial.toPoly ((CM.pm φ) w.c)) ≠ 0)
    (he : 1 ≤ w.e) {p : K[X]} (hp : p ≠ 0) : ebc_psi φ w μk p ≠ 0 := by
  intro h
  have h1 : p.eval₂ (PowerSeries.C.comp (algebraMap K _)) (ebc_xP φ w μk) = 0 :=
    HahnSeries.ofPowerSeries_injective (h.trans (map_zero _).symm)
  rw [← Polynomial.eval₂_map] at h1
  set a' := AdjoinRoot.mk (CPolynomial.toPoly μk) (CPolynomial.toPoly ((CM.pm φ) w.α))
  set c' := AdjoinRoot.mk (CPolynomial.toPoly μk) (CPolynomial.toPoly ((CM.pm φ) w.c))
  have hq : p.map (algebraMap K (AdjoinRoot (CPolynomial.toPoly μk))) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap K _).injective).2 hp
  obtain ⟨r, hr, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hq a'
  rw [hr, eval₂_mul, eval₂_pow, eval₂_sub, eval₂_X, eval₂_C] at h1
  have hsub : ebc_xP φ w μk - PowerSeries.C a' = PowerSeries.C c' * PowerSeries.X ^ w.e := by
    simp only [ebc_xP, a', c', add_sub_cancel_left]
  rw [hsub] at h1
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact absurd h2 (pow_ne_zero _ (mul_ne_zero
      (fun h3 => hc (PowerSeries.C_injective (h3.trans (map_zero _).symm)))
      (pow_ne_zero _ PowerSeries.X_ne_zero)))
  · apply hndvd
    rw [dvd_iff_isRoot]
    have h3 := congrArg PowerSeries.constantCoeff h2
    rw [Polynomial.hom_eval₂, map_zero] at h3
    have hcc : PowerSeries.constantCoeff (ebc_xP φ w μk) = a' := by
      simp [ebc_xP, a', zero_pow (show w.e ≠ 0 by omega)]
    have hid : (PowerSeries.constantCoeff).comp PowerSeries.C =
        RingHom.id (AdjoinRoot (CPolynomial.toPoly μk)) :=
      RingHom.ext fun x => PowerSeries.constantCoeff_C x
    rw [hcc, hid] at h3
    exact h3

variable (w μk) in
/-- `φ : K(x) → K(θₖ)((t))`, `x ↦ α + c tᵉ`. -/
noncomputable def ebc_phi
    (hc : AdjoinRoot.mk (CPolynomial.toPoly μk) (CPolynomial.toPoly ((CM.pm φ) w.c)) ≠ 0) (he : 1 ≤ w.e) :
    RatFunc K →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly μk)) :=
  RatFunc.liftRingHom (ebc_psi φ w μk) fun _ hp =>
    mem_nonZeroDivisors_of_ne_zero (ebc_psi_ne_zero φ hc he (nonZeroDivisors.ne_zero hp))

lemma ebc_phi_algebraMap
    (hc : AdjoinRoot.mk (CPolynomial.toPoly μk) (CPolynomial.toPoly ((CM.pm φ) w.c)) ≠ 0) (he : 1 ≤ w.e)
    (p : K[X]) : ebc_phi φ w μk hc he (algebraMap K[X] (RatFunc K) p) = ebc_psi φ w μk p := by
  have := RatFunc.liftRingHom_apply_div (ebc_psi φ w μk) (fun _ hp =>
    mem_nonZeroDivisors_of_ne_zero (ebc_psi_ne_zero φ hc he (nonZeroDivisors.ne_zero hp))) p 1
  rw [map_one, div_one, map_one, div_one] at this
  exact this

lemma ebc_phi_X
    (hc : AdjoinRoot.mk (CPolynomial.toPoly μk) (CPolynomial.toPoly ((CM.pm φ) w.c)) ≠ 0) (he : 1 ≤ w.e) :
    ebc_phi φ w μk hc he RatFunc.X = HahnSeries.ofPowerSeries ℤ _ (ebc_xP φ w μk) := by
  rw [← RatFunc.algebraMap_X, ebc_phi_algebraMap]
  simp [ebc_psi]

/-- `φ` restricted to `ℚ(x)` is `ρ ∘ ε`. -/
lemma ebc_phi_ratBC (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly ((CM.pm φ) w.μ))
    (hc : AdjoinRoot.mk (CPolynomial.toPoly μk) (CPolynomial.toPoly ((CM.pm φ) w.c)) ≠ 0) (he : 1 ≤ w.e)
    {ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ))}
    (hε : Risch.GC.K.IsExpansion C w (RingEquiv.refl _) ε) :
    (ebc_phi φ w μk hc he).comp (ratBC φ) =
      (ebc_mapL (ebc_rho φ w.μ μk hdvd)).comp (ε.comp (algebraMap (RatFunc K₀) (FF C))) := by
  refine IsLocalization.ringHom_ext (nonZeroDivisors K₀[X]) (Polynomial.ringHom_ext (fun a => ?_) ?_)
  · show (ebc_phi φ w μk hc he) (ratBC φ (algebraMap K₀[X] (RatFunc K₀) (Polynomial.C a))) =
      ebc_mapL (ebc_rho φ w.μ μk hdvd)
        (ε (algebraMap (RatFunc K₀) (FF C) (algebraMap K₀[X] (RatFunc K₀) (Polynomial.C a))))
    rw [ratBC_algebraMap, Polynomial.map_C, ebc_phi_algebraMap, const_eq, hε.2.2.2, ebc_mapL_C]
    simp only [ebc_psi, RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      HahnSeries.ofPowerSeries_C, RingEquiv.refl_apply, ebc_rho, AdjoinRoot.algebraMap_eq,
      AdjoinRoot.lift_of]
  · simp only [RingHom.comp_apply, RatFunc.algebraMap_X, ratBC_X, ebc_phi_X]
    change _ = ebc_mapL (ebc_rho φ w.μ μk hdvd) (ε (xF C))
    rw [hε.1, ebc_map_refl, ebc_mapL_xSeries]

lemma ebc_epsK_ok (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly ((CM.pm φ) w.μ))
    (hc : AdjoinRoot.mk (CPolynomial.toPoly μk) (CPolynomial.toPoly ((CM.pm φ) w.c)) ≠ 0) (he : 1 ≤ w.e)
    {ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ))}
    (hε : Risch.GC.K.IsExpansion C w (RingEquiv.refl _) ε) :
    (CM.mapC φ C).toPolyK.eval₂ (ebc_phi φ w μk hc he)
      (ebc_mapL (ebc_rho φ w.μ μk hdvd) (ε (yF C))) = 0 := by
  rw [← toPolyK_mapC φ, Polynomial.eval₂_map, ebc_phi_ratBC φ C hdvd hc he hε,
    ← Polynomial.hom_eval₂, ← Polynomial.hom_eval₂, AdjoinRoot.algebraMap_eq]
  rw [show yF C = AdjoinRoot.root C.toPolyK from rfl, AdjoinRoot.eval₂_root, map_zero, map_zero]

/-- **The base-changed expansion** `εK : K(C) → K(θₖ)((t))`: `x ↦ α + c tᵉ`, `y ↦ ρ(ε y)`. -/
noncomputable def ebc_epsK (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly ((CM.pm φ) w.μ))
    (hc : AdjoinRoot.mk (CPolynomial.toPoly μk) (CPolynomial.toPoly ((CM.pm φ) w.c)) ≠ 0) (he : 1 ≤ w.e)
    {ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ))}
    (hε : Risch.GC.K.IsExpansion C w (RingEquiv.refl _) ε) :
    FF (CM.mapC φ C) →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly μk)) :=
  AdjoinRoot.lift (ebc_phi φ w μk hc he) (ebc_mapL (ebc_rho φ w.μ μk hdvd) (ε (yF C)))
    (ebc_epsK_ok φ C hdvd hc he hε)

lemma ebc_epsK_bcMap (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly ((CM.pm φ) w.μ))
    (hc : AdjoinRoot.mk (CPolynomial.toPoly μk) (CPolynomial.toPoly ((CM.pm φ) w.c)) ≠ 0) (he : 1 ≤ w.e)
    {ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ))}
    (hε : Risch.GC.K.IsExpansion C w (RingEquiv.refl _) ε) (z : FF C) :
    ebc_epsK φ C hdvd hc he hε (bcMap φ C z) = ebc_mapL (ebc_rho φ w.μ μk hdvd) (ε z) := by
  have := ffHom_ext C ((ebc_epsK φ C hdvd hc he hε).comp (bcMap φ C))
    ((ebc_mapL (ebc_rho φ w.μ μk hdvd)).comp ε) (fun a => ?_) ?_ ?_
  · exact RingHom.congr_fun this z
  · simp only [RingHom.comp_apply, bcMap_algebraMap]
    exact (AdjoinRoot.lift_of _).trans (RingHom.congr_fun (ebc_phi_ratBC φ C hdvd hc he hε) _)
  · simp only [RingHom.comp_apply, bcMap_x]
    have h := RingHom.congr_fun (ebc_phi_ratBC φ C hdvd hc he hε) RatFunc.X
    simp only [RingHom.comp_apply, ratBC_X] at h
    exact (AdjoinRoot.lift_of _).trans h
  · simp only [RingHom.comp_apply, bcMap_y]
    exact AdjoinRoot.lift_root _

lemma ebc_isExpansion (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly ((CM.pm φ) w.μ))
    (hc : AdjoinRoot.mk (CPolynomial.toPoly μk) (CPolynomial.toPoly ((CM.pm φ) w.c)) ≠ 0) (he : 1 ≤ w.e)
    {ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ))}
    (hε : Risch.GC.K.IsExpansion C w (RingEquiv.refl _) ε) :
    Risch.GC.K.IsExpansion (CM.mapC φ C) ((PlaceWK.bcAt φ) S w μk πj) (RingEquiv.refl _)
      (ebc_epsK φ C hdvd hc he hε) := by
  have hy : ebc_epsK φ C hdvd hc he hε (yF (CM.mapC φ C)) =
      ebc_mapL (ebc_rho φ w.μ μk hdvd) (ε (yF C)) := AdjoinRoot.lift_root _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ebc_map_refl, ebc_xSeries_bc]
    exact (AdjoinRoot.lift_of _).trans (ebc_phi_X φ hc he)
  · intro i hi
    have hi' : i < w.ys.length := by simpa [PlaceWK.bcAt] using hi
    erw [hy]
    rw [ebc_mapL_coeff, hε.2.1 i hi']
    simp only [RingEquiv.refl_apply, PlaceWK.bcAt, ebc_lget_map, ebc_rho_mk_toPoly]
    rfl
  · have hl : ((PlaceWK.bcAt φ) S w μk πj).ys.length = w.ys.length := by simp [PlaceWK.bcAt]
    rw [hl]
    erw [hy]
    rw [ebc_mapL_coeff, hε.2.2.1]
    simp only [RingEquiv.refl_apply, PlaceWK.bcAt, ebc_rho_mk_toPoly]
    rfl
  · intro a
    show ebc_epsK φ C hdvd hc he hε (algebraMap K _ a) =
      HahnSeries.C (algebraMap K (AdjoinRoot (CPolynomial.toPoly μk)) a)
    rw [AdjoinRoot.algebraMap_eq', RingHom.comp_apply]
    refine (AdjoinRoot.lift_of _).trans ?_
    rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, ebc_phi_algebraMap]
    simp [ebc_psi]

/-- **Target 2.** `ε`'s base change: an expansion of the base-changed witness, `ρ ∘ ε` on `ℚ(C)`. -/
theorem ebc_exists_expansion (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly ((CM.pm φ) w.μ))
    (hc : AdjoinRoot.mk (CPolynomial.toPoly μk) (CPolynomial.toPoly ((CM.pm φ) w.c)) ≠ 0) (he : 1 ≤ w.e)
    {ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ))}
    (hε : Risch.GC.K.IsExpansion C w (RingEquiv.refl _) ε) :
    ∃ εK : FF (CM.mapC φ C) →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly μk)),
      (∀ z, εK (bcMap φ C z) = HahnSeries.map (ε z) (ebc_rho φ w.μ μk hdvd)) ∧
      Risch.GC.K.IsExpansion (CM.mapC φ C) ((PlaceWK.bcAt φ) S w μk πj) (RingEquiv.refl _) εK :=
  ⟨ebc_epsK φ C hdvd hc he hε, ebc_epsK_bcMap φ C hdvd hc he hε, ebc_isExpansion φ C S πj hdvd hc he hε⟩

/-- **Target 3.** Places with these expansions' valuations: `Q` lies over `P` with index 1. -/
theorem ebc_liesOver (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly ((CM.pm φ) w.μ))
    {ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ))}
    (hε : Risch.GC.K.IsExpansion C w (RingEquiv.refl _) ε)
    {εK : FF (CM.mapC φ C) →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly μk))}
    (hmap : ∀ z, εK (bcMap φ C z) = HahnSeries.map (ε z) (ebc_rho φ w.μ μk hdvd))
    (hεK : Risch.GC.K.IsExpansion (CM.mapC φ C) ((PlaceWK.bcAt φ) S w μk πj) (RingEquiv.refl _) εK)
    (P : HeightOneSpectrum (Risch.GC.K.OC C)) (hP : Risch.GC.K.IsPlaceValuation C ε P.asIdeal)
    (Q : HeightOneSpectrum (Risch.GC.K.OC (CM.mapC φ C)))
    (hQ : Risch.GC.K.IsPlaceValuation (CM.mapC φ C) εK Q.asIdeal) :
    LiesOver C φ (.inl Q) (.inl P) 1 := by
  refine ⟨le_rfl, fun z => ?_⟩
  rw [pow_one]
  refine ebc_eq_of_forall_le_exp fun k => ?_
  have h0 := Risch.GC.K.orderTop_nonneg hεK
  have h1 := Risch.GC.K.valuation_le_iff Q hQ h0 (bcMap φ C z) k
  have h3 := Risch.GC.K.orderTop_nonneg (K := K₀) hε
  have h2 := Risch.GC.K.valuation_le_iff (K := K₀) (C := C) P hP h3 z k
  simp only [Risch.GC.K.Place.val]
  rw [h1, hmap, ← ebc_mapL_apply, ebc_orderTop_mapL _ (ebc_rho_injective φ hdvd)]
  exact h2.symm

end Exp

end Risch.GK.BC
