import Risch.AlgC.M4.P7.PrimeP
import Risch.AlgC.M4.P6.ELink
import Risch.AlgC.M4.P6.WitPts
import Risch.AlgC.M4.P6.RedDivP
import Risch.AlgC.M4.P6.InfLink

/-!
# ADR 0062 P7 (C, step 5): the witness rows' facts over `K`

For the cofiniteness of the point-test rows (§2.28.19), each listed witness `w` (finite, or at infinity as a finite
place of `C.atInf`) needs, over `K`: `μ ∣ F(α, y₀)`; `μ ∣ F_y(α, y₀)` when `e ≠ 1`; `μ` coprime to `(∂_y^e F)(α, y₀)`;
and `μ` coprime to `F_x(α, y₀)` when `e ≠ 1`. `witK` reads all four at one root `θ ∈ ℂ_p` of `μ`, through any `σ` at
which `F` is integral and smooth over `ℂ_p` (`SmoothCp`): the point `(α(θ), y₀(θ))` lies over `w`'s place
(`overPlσP_iff_root`), has multiplicity `e` (`mult_eq_e_C`), and `F` is smooth there.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P7

open Polynomial CompPoly Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K Risch.AlgC.M4 Risch.AlgC.M4.P2
  Risch.AlgC.M4.P6 Risch.AlgC.M2
open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

section Roots

variable {T : Type} [Field T] (τ : K →+* T)

/-- An irreducible `μ` sharing a root with `H` divides `H`. -/
lemma dvd_of_common_root {μ H : K[X]} (hμ : Irreducible μ) (θ : T) (h1 : μ.eval₂ τ θ = 0)
    (h2 : H.eval₂ τ θ = 0) : μ ∣ H := by
  by_contra hnd
  obtain ⟨a, b, hab⟩ := (Irreducible.coprime_iff_not_dvd hμ).2 hnd
  have := congrArg (eval₂ τ θ) hab
  rw [eval₂_add, eval₂_mul, eval₂_mul, h1, h2, eval₂_one] at this
  simp at this

/-- An irreducible `μ` with a root at which `H` does not vanish is coprime to `H`. -/
lemma coprime_of_root_ne {μ H : K[X]} (hμ : Irreducible μ) (θ : T) (h1 : μ.eval₂ τ θ = 0)
    (h2 : H.eval₂ τ θ ≠ 0) : IsCoprime μ H :=
  (Irreducible.coprime_iff_not_dvd hμ).2 fun ⟨c, hc⟩ => h2 (by rw [hc, eval₂_mul, h1, zero_mul])

end Roots

section Val

/-- `ord_v π = e_w` at a place witnessed by `w` (`val_piHat_ofK`'s proof, from the place check alone). -/
theorem val_pi_pc (C : Curve K) [Fact (Irreducible C.toPolyK)] (B : OrderBasis K) (π : Poly K) (w : PlaceWK K W)
    (pc : PlaceCheck S C B π w) (v : HeightOneSpectrum (OC C)) (hw : PlaceIs C w v.asIdeal) :
    Place.val C (.inl v) (algebraMap (RatFunc K) (FF C) (algebraMap K[X] (RatFunc K) (CPolynomial.toPoly π))) =
      WithZero.exp (-(w.e : ℤ)) := by
  have : Fact (Irreducible (CPolynomial.toPoly w.μ)) := ⟨S.sound _ _ pc.μIrr⟩
  obtain ⟨ε, hε, hv⟩ := hw
  set a : OC C := algebraMap K[X] (OC C) (CPolynomial.toPoly π)
  have ha1 : (a : FF C) = algebraMap (RatFunc K) (FF C) (algebraMap K[X] (RatFunc K) (CPolynomial.toPoly π)) := by
    rw [← IsScalarTower.algebraMap_apply]; rfl
  have hπ0 : CPolynomial.toPoly π ≠ 0 := (S.sound _ _ pc.πIrr).ne_zero
  have ha0 : a ≠ 0 := by
    intro h
    exact hπ0 (FaithfulSMul.algebraMap_injective K[X] (OC C) (by rw [map_zero]; exact h))
  have hεa : ε (a : FF C) = HahnSeries.ofPowerSeries ℤ _ (Risch.GC.K.rhoW w (CPolynomial.toPoly π)) := by
    rw [← Risch.GC.K.eps_algebraMap hε]; rfl
  have hord : (ε (a : FF C)).order = w.e := by
    rw [hεa]
    have h1 := (Risch.GC.K.ofPS_order_iff (Risch.GC.K.rhoW w (CPolynomial.toPoly π)) w.e).2 ((Risch.GC.K.X_pow_dvd_rho_pi pc w.e).2 le_rfl)
    have h2 := mt (Risch.GC.K.ofPS_order_iff (Risch.GC.K.rhoW w (CPolynomial.toPoly π)) (w.e + 1)).1
      (fun h => absurd ((Risch.GC.K.X_pow_dvd_rho_pi pc (w.e + 1)).1 h) (by omega))
    push Not at h2
    rcases h1 with h | h
    · exact absurd h h2.1
    · have := h2.2; push_cast at this ⊢; omega
  show v.valuation (FF C) _ = _
  rw [← ha1]
  show v.valuation (FF C) (algebraMap (OC C) (FF C) a) = _
  rw [HeightOneSpectrum.valuation_of_algebraMap, Risch.GC.K.intValuation_eq v hv (Risch.GC.K.orderTop_nonneg hε) a ha0, hord]

end Val

section Wit

variable {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p])

/-- **The witness facts over `K`**, read at one root of `μ` in `ℂ_p`. The last conjunct (a point over the place with
`π(ξ) = 0`, on `F`, and `F_y = 0` there, when `e ≠ 1`) is what the rows at infinity need for `e = 1`. -/
theorem witK (D : Curve K) [Fact (Irreducible D.toPolyK)] (hn : 1 ≤ D.n)
    (hsm : SmoothProjP D.n (D.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (B : OrderBasis K) (mc : MaxCert K) (hmax : BasisFacts D B mc) (fw : FibreWK K W)
    (hfib : checkFibreK S D B fw = true) (w : PlaceWK K W) (hw : w ∈ fw.places)
    (hint : ∀ i j, ‖σ ((D.toPoly.coeff i).coeff j)‖ ≤ 1) (hsmCp : SmoothCp (bivσ σ D.toPoly))
    (hπi : ∀ j, ‖σ ((CPolynomial.toPoly fw.π).coeff j)‖ ≤ 1) :
    CPolynomial.toPoly w.μ ∣ CPolynomial.toPoly (evalPtK (csC D) w.α (lget w.ys 0)) ∧
    (w.e ≠ 1 → CPolynomial.toPoly w.μ ∣ CPolynomial.toPoly (evalPtK (csD (csC D)) w.α (lget w.ys 0))) ∧
    IsCoprime (CPolynomial.toPoly w.μ) (CPolynomial.toPoly (evalPtK (csDn w.e (csC D)) w.α (lget w.ys 0))) ∧
    (w.e ≠ 1 → IsCoprime (CPolynomial.toPoly w.μ) (CPolynomial.toPoly (evalPtK (dxL (csC D)) w.α (lget w.ys 0)))) ∧
    (w.e ≠ 1 → ∃ ξ η : ℂ_[p], (CPolynomial.toPoly fw.π).eval₂ (embC σ) ξ = 0 ∧
      evalAt (D.toPoly.map (mapRingHom (embC σ))) ξ η = 0 ∧
      evalAt ((derivative D.toPoly).map (mapRingHom (embC σ))) ξ η = 0) := by
  classical
  set τ := embC σ with hτ
  have pc : PlaceCheck S D B fw.π w := Risch.GC.K.placeCheck_of (S := S) (C := D) (B := B) (π := fw.π) (w := w)
    ((Risch.GC.K.checkFibre_spec hfib).1 w hw)
  have hμirr : Irreducible (CPolynomial.toPoly w.μ) := S.sound _ _ pc.μIrr
  have hπirr : Irreducible (CPolynomial.toPoly fw.π) := S.sound _ _ pc.πIrr
  obtain ⟨i, hi, hwi⟩ := List.getElem_of_mem hw
  obtain ⟨v, hv⟩ := exists_place_listedK D B mc hmax fw hfib hπirr.ne_zero ⟨i, hi⟩
  have hv' : PlaceIs D w v.asIdeal := by rw [← hwi]; exact hv
  obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_eval₂_eq_zero τ (CPolynomial.toPoly w.μ)
    (degree_pos_of_irreducible hμirr).ne'
  set ξ := (CPolynomial.toPoly w.α).eval₂ τ θ with hξ
  set η := (CPolynomial.toPoly (lget w.ys 0)).eval₂ τ θ with hη
  have hP : OverPlσP τ D (.inl v) (.inl (ξ, η)) :=
    (overPlσP_iff_root τ D hsm B mc hmax fw.π w pc v hv' ξ η).2 ⟨θ, hθ, rfl, rfl⟩
  have hval := val_pi_pc D B fw.π w pc v hv'
  have hm := mult_eq_e_C σ D hn hint hsmCp v ξ η hP (CPolynomial.toPoly fw.π) hπi hπirr.separable w.e pc.e_pos hval
  set F := D.toPoly
  set Gf := (F.map (mapRingHom τ)).map (evalRingHom ξ) with hGf
  have hGf0 : Gf ≠ 0 := (((Risch.GC.K.toPoly_monic D).map _).map _).ne_zero
  have hev : ∀ G : List (Poly K), (CPolynomial.toPoly (evalPtK G w.α (lget w.ys 0))).eval₂ τ θ =
      evalAt ((bivL G).map (mapRingHom τ)) ξ η := fun G => eval₂_evalPtK τ G w.α (lget w.ys 0) θ
  have hiter : ∀ k, evalAt ((derivative^[k] F).map (mapRingHom τ)) ξ η = (derivative^[k] Gf).eval η := fun k => by
    rw [evalAt, ← iterate_derivative_map, ← iterate_derivative_map]
  have hder : evalAt ((derivative F).map (mapRingHom τ)) ξ η = (derivative Gf).eval η := by
    have := hiter 1; simpa using this
  have hFy0 : w.e ≠ 1 → evalAt ((derivative F).map (mapRingHom τ)) ξ η = 0 := fun he1 => by
    rw [hder]
    have := isRoot_iterate_derivative_of_lt_rootMultiplicity (p := Gf) (t := η) (n := 1)
      (by rw [hm]; have := pc.e_pos; omega)
    simpa using this
  have hsmP : evalAt ((dXL F).map (mapRingHom τ)) ξ η ≠ 0 ∨ evalAt ((derivative F).map (mapRingHom τ)) ξ η ≠ 0 := by
    have h := hsmCp ξ η (by rw [evalPt_eq_evalAt, bivσ_map σ F hint]; exact hP.1)
    rw [evalPt_eq_evalAt, evalPt_eq_evalAt, derivX_bivσ_map σ F hint, derivative_bivσ_map σ F hint] at h
    exact h
  refine ⟨dvd_of_common_root τ hμirr θ hθ (by rw [hev, bivL_csC]; exact hP.1), fun he1 => ?_, ?_, fun he1 => ?_,
    fun he1 => ⟨ξ, η, ?_, hP.1, hFy0 he1⟩⟩
  · exact dvd_of_common_root τ hμirr θ hθ (by rw [hev, bivL_csD, bivL_csC]; exact hFy0 he1)
  · refine coprime_of_root_ne τ hμirr θ hθ ?_
    rw [hev, bivL_csDn, bivL_csC, hiter]
    intro hroot
    have hlt : w.e < Gf.rootMultiplicity η := by
      refine (lt_rootMultiplicity_iff_isRoot_iterate_derivative_of_mem_nonZeroDivisors hGf0
        (mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)))).2 fun m hm' => ?_
      rcases hm'.lt_or_eq with hlt | rfl
      · exact isRoot_iterate_derivative_of_lt_rootMultiplicity (by rw [hm]; exact hlt)
      · exact hroot
    omega
  · refine coprime_of_root_ne τ hμirr θ hθ ?_
    rw [hev, bivL_dxL, bivL_csC]
    rcases hsmP with h | h
    · exact h
    · exact absurd (hFy0 he1) h
  · have hlt : Place.val D (.inl v) (algebraMap (RatFunc K) (FF D)
        (algebraMap K[X] (RatFunc K) (CPolynomial.toPoly fw.π))) < 1 := by
      rw [hval, ← WithZero.exp_zero, WithZero.exp_lt_exp]; have := pc.e_pos; omega
    have := hP.2 _ _ (inRK_vecX D hn _) hlt
    rwa [evKσ_vecX _ _ hn] at this

end Wit

end Risch.AlgC.M4.P7
