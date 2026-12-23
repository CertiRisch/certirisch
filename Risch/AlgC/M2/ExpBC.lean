import Risch.AlgC.M2.BCData
import Risch.AlgC.M2.DivBC
import Risch.GC.K.Bridge
import Risch.GK.BC.ExpBC

/-!
# ADR 0058 part A, S3: a ℚ place's expansion over `K` (for bridges B2, B3)

* `ebc_rho`: `ℚ[z]/(μ) → K[z]/(μk)` for a `K`-factor `μk` of `μ` (`z ↦ z`), injective.
* `ebc_exists_expansion`: a witnessed expansion `ε` of a ℚ place, mapped by `ebc_rho` and extended to
  `FF (C.baseChange K)` (`RatFunc.liftRingHom` at `α + c·tᵉ`, then `AdjoinRoot.lift` at `ρ(ε y)`), is an
  expansion of the base-changed witness `PlaceWK.bcAt` and agrees with `ε` along `bcMap`.
* `ebc_liesOver`: the places of the two expansions correspond with index 1 (orders are kept by the
  injective `ρ`), so `LiesOver C K Q P 1`.
-/

/-!
# ADR 0058 part A, S3, bridge B2: expansions of a place, base-changed

Untrusted helpers.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC IsDedekindDomain
open scoped Risch.GK.BC.RatInst

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-! ### `ρ : ℚ(θ) → K(θₖ)` -/

section Rho

variable (μ : Poly ℚ) (μk : Poly K)

lemma ebc_toPoly_mapP (p : Poly ℚ) :
    CPolynomial.toPoly (mapP (K := K) p) = (CPolynomial.toPoly p).map (Rat.castHom K) :=
  Risch.GK.BC.ebc_toPoly_mapP (Rat.castHom K) p

lemma ebc_eval₂_root (q : ℚ[X]) :
    q.eval₂ ((AdjoinRoot.of (CPolynomial.toPoly μk)).comp (Rat.castHom K)) (AdjoinRoot.root _) =
      AdjoinRoot.mk (CPolynomial.toPoly μk) (q.map (Rat.castHom K)) :=
  Risch.GK.BC.ebc_eval₂_root (Rat.castHom K) μk q

variable {μ μk} in
lemma ebc_rho_ok (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly (mapP μ)) :
    (CPolynomial.toPoly μ).eval₂ ((AdjoinRoot.of (CPolynomial.toPoly μk)).comp (Rat.castHom K))
      (AdjoinRoot.root _) = 0 :=
  Risch.GK.BC.ebc_rho_ok (Rat.castHom K) hdvd

/-- `ρ : ℚ[θ]/(μ) → K[θ]/(μk)`, `θ ↦ θ`, for a factor `μk` of `μ` over `K`. -/
noncomputable def ebc_rho (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly (mapP μ)) :
    AdjoinRoot (CPolynomial.toPoly μ) →+* AdjoinRoot (CPolynomial.toPoly μk) :=
  AdjoinRoot.lift ((AdjoinRoot.of (CPolynomial.toPoly μk)).comp (Rat.castHom K))
    (AdjoinRoot.root _) (ebc_rho_ok hdvd)

variable {μ μk}

lemma ebc_rho_mk (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly (mapP μ)) (q : ℚ[X]) :
    ebc_rho μ μk hdvd (AdjoinRoot.mk _ q) = AdjoinRoot.mk _ (q.map (Rat.castHom K)) :=
  Risch.GK.BC.ebc_rho_mk (Rat.castHom K) hdvd q

lemma ebc_rho_mk_toPoly (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly (mapP μ)) (p : Poly ℚ) :
    ebc_rho μ μk hdvd (AdjoinRoot.mk _ (CPolynomial.toPoly p)) =
      AdjoinRoot.mk _ (CPolynomial.toPoly (mapP p)) :=
  Risch.GK.BC.ebc_rho_mk_toPoly (Rat.castHom K) hdvd p

lemma ebc_rho_injective [Fact (Irreducible (CPolynomial.toPoly μ))]
    [Fact (Irreducible (CPolynomial.toPoly μk))]
    (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly (mapP μ)) :
    Function.Injective (ebc_rho μ μk hdvd) :=
  Risch.GK.BC.ebc_rho_injective (Rat.castHom K) hdvd

/-- `hc` of the expansion lemmas from its ℚ form (`c` a unit mod `μ`). -/
lemma ebc_hc_of [Fact (Irreducible (CPolynomial.toPoly μ))] [Fact (Irreducible (CPolynomial.toPoly μk))]
    (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly (mapP μ)) {c : Poly ℚ}
    (h : AdjoinRoot.mk (CPolynomial.toPoly μ) (CPolynomial.toPoly c) ≠ 0) :
    AdjoinRoot.mk (CPolynomial.toPoly μk) (CPolynomial.toPoly (mapP c)) ≠ 0 :=
  Risch.GK.BC.ebc_hc_of (Rat.castHom K) hdvd h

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

lemma ebc_mapL_apply (f : A →+* B) (x : LaurentSeries A) : ebc_mapL f x = x.map f :=
  Risch.GK.BC.ebc_mapL_apply f x

lemma ebc_mapL_coeff (f : A →+* B) (x : LaurentSeries A) (n : ℤ) :
    (ebc_mapL f x).coeff n = f (x.coeff n) :=
  Risch.GK.BC.ebc_mapL_coeff f x n

lemma ebc_mapL_C (f : A →+* B) (a : A) : ebc_mapL f (HahnSeries.C a) = HahnSeries.C (f a) :=
  Risch.GK.BC.ebc_mapL_C f a

lemma ebc_mapL_single (f : A →+* B) : ebc_mapL f (HahnSeries.single 1 1) = HahnSeries.single 1 1 :=
  Risch.GK.BC.ebc_mapL_single f

lemma ebc_orderTop_mapL (f : A →+* B) (hf : Function.Injective f) (x : LaurentSeries A) :
    (ebc_mapL f x).orderTop = x.orderTop :=
  Risch.GK.BC.ebc_orderTop_mapL f hf x

end MapL

/-! ### Valuations from their closed balls -/

lemma ebc_eq_of_forall_le_exp {a b : WithZero (Multiplicative ℤ)}
    (h : ∀ k : ℤ, a ≤ WithZero.exp k ↔ b ≤ WithZero.exp k) : a = b :=
  Risch.GK.BC.ebc_eq_of_forall_le_exp h

lemma ebc_map_refl {R : Type} [CommRing R] (x : LaurentSeries R) :
    HahnSeries.map x (RingEquiv.refl R).toRingHom = x :=
  Risch.GK.BC.ebc_map_refl x

lemma ebc_lget_map (l : List (Poly ℚ)) (i : ℕ) :
    lget (l.map (mapP (K := K))) i = mapP (lget l i) :=
  Risch.GK.BC.ebc_lget_map (Rat.castHom K) l i

/-! ### The base-changed expansion -/

section Exp

variable {W₀ W : Type} [Inhabited W₀] [Inhabited W]
variable (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
variable (S : IrrCertSystem K W) (w : Risch.GC.K.PlaceWK ℚ W₀)
  [Fact (Irreducible (CPolynomial.toPoly w.μ))]
variable (μk πj : Poly K) [Fact (Irreducible (CPolynomial.toPoly μk))]

/-- `x(t) = α + c tᵉ` over `K(θₖ)`. -/
noncomputable def ebc_xP : PowerSeries (AdjoinRoot (CPolynomial.toPoly μk)) :=
  PowerSeries.C (AdjoinRoot.mk _ (CPolynomial.toPoly (mapP (K := K) w.α))) +
    PowerSeries.C (AdjoinRoot.mk _ (CPolynomial.toPoly (mapP (K := K) w.c))) * PowerSeries.X ^ w.e

lemma ebc_xSeries_bc :
    (PlaceWK.bcAt S w μk πj).xSeries = HahnSeries.ofPowerSeries ℤ _ (ebc_xP w μk) :=
  Risch.GK.BC.ebc_xSeries_bc (Rat.castHom K) S w μk πj

variable {w μk} in
lemma ebc_mapL_xSeries (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly (mapP w.μ)) :
    ebc_mapL (ebc_rho w.μ μk hdvd) w.xSeries = HahnSeries.ofPowerSeries ℤ _ (ebc_xP w μk) :=
  Risch.GK.BC.ebc_mapL_xSeries (Rat.castHom K) hdvd

/-- `ψ : K[x] → K(θₖ)((t))`, `x ↦ α + c tᵉ`. -/
noncomputable def ebc_psi : K[X] →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly μk)) :=
  (HahnSeries.ofPowerSeries ℤ _).comp
    (Polynomial.eval₂RingHom (PowerSeries.C.comp (algebraMap K _)) (ebc_xP w μk))

instance ebc_factBC : Fact (Irreducible (CPolynomial.toPoly (PlaceWK.bcAt S w μk πj).μ)) :=
  ‹Fact (Irreducible (CPolynomial.toPoly μk))›

variable {w μk}

lemma ebc_psi_ne_zero (hc : AdjoinRoot.mk (CPolynomial.toPoly μk) (CPolynomial.toPoly (mapP w.c)) ≠ 0)
    (he : 1 ≤ w.e) {p : K[X]} (hp : p ≠ 0) : ebc_psi w μk p ≠ 0 :=
  Risch.GK.BC.ebc_psi_ne_zero (Rat.castHom K) hc he hp

variable (w μk) in
/-- `φ : K(x) → K(θₖ)((t))`, `x ↦ α + c tᵉ`. -/
noncomputable def ebc_phi
    (hc : AdjoinRoot.mk (CPolynomial.toPoly μk) (CPolynomial.toPoly (mapP w.c)) ≠ 0) (he : 1 ≤ w.e) :
    RatFunc K →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly μk)) :=
  RatFunc.liftRingHom (ebc_psi w μk) fun _ hp =>
    mem_nonZeroDivisors_of_ne_zero (ebc_psi_ne_zero hc he (nonZeroDivisors.ne_zero hp))

lemma ebc_phi_algebraMap
    (hc : AdjoinRoot.mk (CPolynomial.toPoly μk) (CPolynomial.toPoly (mapP w.c)) ≠ 0) (he : 1 ≤ w.e)
    (p : K[X]) : ebc_phi w μk hc he (algebraMap K[X] (RatFunc K) p) = ebc_psi w μk p :=
  Risch.GK.BC.ebc_phi_algebraMap (Rat.castHom K) hc he p

lemma ebc_phi_X
    (hc : AdjoinRoot.mk (CPolynomial.toPoly μk) (CPolynomial.toPoly (mapP w.c)) ≠ 0) (he : 1 ≤ w.e) :
    ebc_phi w μk hc he RatFunc.X = HahnSeries.ofPowerSeries ℤ _ (ebc_xP w μk) :=
  Risch.GK.BC.ebc_phi_X (Rat.castHom K) hc he

/-- `φ` restricted to `ℚ(x)` is `ρ ∘ ε`. -/
lemma ebc_phi_ratBC (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly (mapP w.μ))
    (hc : AdjoinRoot.mk (CPolynomial.toPoly μk) (CPolynomial.toPoly (mapP w.c)) ≠ 0) (he : 1 ≤ w.e)
    {ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ))}
    (hε : Risch.GC.K.IsExpansion C w (RingEquiv.refl _) ε) :
    (ebc_phi w μk hc he).comp (ratBC K) =
      (ebc_mapL (ebc_rho w.μ μk hdvd)).comp (ε.comp (algebraMap (RatFunc ℚ) (FF C))) :=
  Risch.GK.BC.ebc_phi_ratBC (Rat.castHom K) C hdvd hc he hε

lemma ebc_epsK_ok (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly (mapP w.μ))
    (hc : AdjoinRoot.mk (CPolynomial.toPoly μk) (CPolynomial.toPoly (mapP w.c)) ≠ 0) (he : 1 ≤ w.e)
    {ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ))}
    (hε : Risch.GC.K.IsExpansion C w (RingEquiv.refl _) ε) :
    (C.baseChange K).toPolyK.eval₂ (ebc_phi w μk hc he)
      (ebc_mapL (ebc_rho w.μ μk hdvd) (ε (yF C))) = 0 :=
  Risch.GK.BC.ebc_epsK_ok (Rat.castHom K) C hdvd hc he hε

/-- **The base-changed expansion** `εK : K(C) → K(θₖ)((t))`: `x ↦ α + c tᵉ`, `y ↦ ρ(ε y)`. -/
noncomputable def ebc_epsK (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly (mapP w.μ))
    (hc : AdjoinRoot.mk (CPolynomial.toPoly μk) (CPolynomial.toPoly (mapP w.c)) ≠ 0) (he : 1 ≤ w.e)
    {ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ))}
    (hε : Risch.GC.K.IsExpansion C w (RingEquiv.refl _) ε) :
    FF (C.baseChange K) →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly μk)) :=
  AdjoinRoot.lift (ebc_phi w μk hc he) (ebc_mapL (ebc_rho w.μ μk hdvd) (ε (yF C)))
    (ebc_epsK_ok C hdvd hc he hε)

lemma ebc_epsK_bcMap (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly (mapP w.μ))
    (hc : AdjoinRoot.mk (CPolynomial.toPoly μk) (CPolynomial.toPoly (mapP w.c)) ≠ 0) (he : 1 ≤ w.e)
    {ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ))}
    (hε : Risch.GC.K.IsExpansion C w (RingEquiv.refl _) ε) (z : FF C) :
    ebc_epsK C hdvd hc he hε (bcMap K C z) = ebc_mapL (ebc_rho w.μ μk hdvd) (ε z) :=
  Risch.GK.BC.ebc_epsK_bcMap (Rat.castHom K) C hdvd hc he hε z

lemma ebc_isExpansion (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly (mapP w.μ))
    (hc : AdjoinRoot.mk (CPolynomial.toPoly μk) (CPolynomial.toPoly (mapP w.c)) ≠ 0) (he : 1 ≤ w.e)
    {ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ))}
    (hε : Risch.GC.K.IsExpansion C w (RingEquiv.refl _) ε) :
    Risch.GC.K.IsExpansion (C.baseChange K) (PlaceWK.bcAt S w μk πj) (RingEquiv.refl _)
      (ebc_epsK C hdvd hc he hε) :=
  Risch.GK.BC.ebc_isExpansion (Rat.castHom K) C S πj hdvd hc he hε

/-- **Target 2.** `ε`'s base change: an expansion of the base-changed witness, `ρ ∘ ε` on `ℚ(C)`. -/
theorem ebc_exists_expansion (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly (mapP w.μ))
    (hc : AdjoinRoot.mk (CPolynomial.toPoly μk) (CPolynomial.toPoly (mapP w.c)) ≠ 0) (he : 1 ≤ w.e)
    {ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ))}
    (hε : Risch.GC.K.IsExpansion C w (RingEquiv.refl _) ε) :
    ∃ εK : FF (C.baseChange K) →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly μk)),
      (∀ z, εK (bcMap K C z) = HahnSeries.map (ε z) (ebc_rho w.μ μk hdvd)) ∧
      Risch.GC.K.IsExpansion (C.baseChange K) (PlaceWK.bcAt S w μk πj) (RingEquiv.refl _) εK :=
  Risch.GK.BC.ebc_exists_expansion (Rat.castHom K) C S πj hdvd hc he hε

/-- **Target 3.** Places with these expansions' valuations: `Q` lies over `P` with index 1. -/
theorem ebc_liesOver (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly (mapP w.μ))
    {ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ))}
    (hε : Risch.GC.K.IsExpansion C w (RingEquiv.refl _) ε)
    {εK : FF (C.baseChange K) →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly μk))}
    (hmap : ∀ z, εK (bcMap K C z) = HahnSeries.map (ε z) (ebc_rho w.μ μk hdvd))
    (hεK : Risch.GC.K.IsExpansion (C.baseChange K) (PlaceWK.bcAt S w μk πj) (RingEquiv.refl _) εK)
    (P : HeightOneSpectrum (OC C)) (hP : Risch.GC.K.IsPlaceValuation C ε P.asIdeal)
    (Q : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K)))
    (hQ : Risch.GC.K.IsPlaceValuation (C.baseChange K) εK Q.asIdeal) :
    LiesOver C K (.inl Q) (.inl P) 1 :=
  by
  have h := Risch.GK.BC.ebc_liesOver (Rat.castHom K) C S πj hdvd hε hmap hεK P hP Q hQ
  exact ⟨h.1, fun z => by rw [← Risch.K0.Wrap.placeVal_eq]; exact h.2 z⟩

end Exp

end Risch.AlgC.M2
