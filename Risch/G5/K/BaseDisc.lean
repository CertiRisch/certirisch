import Risch.G5.K.SheetZeroDiv
import Risch.G5.K.BasePt
import Risch.G5.Base.RankLeftInv

/-!
# K0-3 step 5: ADR 0038 P6, part 2 over `K`: the base fibre's disc place is `A`

`disc_place_base_ofσ`: `main`'s `disc_place_base_of` at the service prime `R` (`σ₀` through
`R.Realizes σ₀`; class σ (kind 1)). As in `disc_place_unique_ofσ`: a disc place has a point over the
root `embσ σ₀ x_A` of `π` with `y` close to `embσ σ₀ y_A`, through the residue map `sθσ σ₀ θ` (which
restricts to `embσ σ₀` on `K`, `sθσ_comp`); `A`'s point is `(x_A, y_A)` through
`(embσ σ₀).comp (evR …)`, which restricts to `embσ σ₀` on `K` (`evR_compK`). Both kernels are the
kernel of `evPtσ` at the same coefficient map and point. `main`'s `checkMax` form is not reached by (a).
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K Risch.GCInt Polynomial IsDedekindDomain CompPoly
open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

theorem disc_place_base_ofσ (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]}
    (hR : R.Realizes σ₀) (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K) (hp : goodRed5K R C.n f gw = true)
    (B : OrderBasis K) (mc : MaxCert K) (hB : Risch.GC.K.BasisFacts C B mc) (fw : FibreWK K W)
    (hfw : checkFibreK S C B fw = true) (xA yA : K) (hyA : pUnitK R yA = true)
    (hπA : CPolynomial.toPoly fw.π = X - Polynomial.C xA) (j : Fin fw.places.length)
    (hdA : (fw.places.get j).μ.natDegree = 1) (hratA : ratPtK (fw.places.get j) = (xA, yA))
    (i : Fin fw.places.length) (hi : inDiscK R xA yA (fw.places.get i) = true) : i = j := by
  classical
  have hmax := hB
  have hn : 2 ≤ C.n := two_le_n_of_superFK hf
  have hp' := hp
  simp only [goodRed5K, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hp'
  obtain ⟨⟨⟨⟨⟨⟨hp2, hmod⟩, -⟩, -⟩, -⟩, -⟩, hgw⟩ := hp'
  have hpr : R.p.Prime := Fact.out
  have hpn : ‖((C.n : ℕ) : PadicAlgCl R.p)‖ = 1 := by
    have hpn0 : ¬ R.p ∣ C.n := by
      intro hd
      have hle := Nat.le_of_dvd (by omega) hd
      rcases Nat.lt_or_ge R.p C.n with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at hmod; exact hpr.one_lt.ne' hmod
      · have : R.p = C.n := le_antisymm hle hge
        rw [this, Nat.mod_self] at hmod; exact absurd hmod (by omega)
    rw [show ((C.n : ℕ) : PadicAlgCl R.p) = algebraMap ℚ_[R.p] (PadicAlgCl R.p) (C.n : ℚ_[R.p]) by simp,
      norm_algebraMap_Qp]
    have h1 := Padic.norm_int_le_one (p := R.p) (C.n : ℤ)
    have h2 : ¬ ‖((C.n : ℤ) : ℚ_[R.p])‖ < 1 := by
      rw [Padic.norm_intCast_lt_one_iff]; exact_mod_cast hpn0
    push_cast at h1 h2
    exact le_antisymm h1 (not_lt.1 h2)
  obtain ⟨P, hinj, hP, -, -⟩ := Risch.GC.K.fibre_complete_of_basis B mc hB fw hfw
  have hyA1 : ‖embσ σ₀ yA‖ = 1 := norm_eq_one_of_pUnitσ R hR _ hyA
  -- each disc place has a point over every root of `π`, with `y` close to `y_A`
  have hpoint : ∀ k : Fin fw.places.length, inDiscK R xA yA (fw.places.get k) = true →
      ∀ ρ : PadicAlgCl R.p, (CPolynomial.toPoly fw.π).eval₂ (embσ σ₀) ρ = 0 →
      ∃ (ε : FF C →+* LaurentSeries (Risch.GC.K.Kμ (fw.places.get k).μ))
        (hε : Risch.GC.K.IsExpansion C (fw.places.get k) (RingEquiv.refl _) ε)
        (_ : Fact (Irreducible (CPolynomial.toPoly (fw.places.get k).μ)))
        (σ : Risch.GC.K.Kμ (fw.places.get k).μ →+* PadicAlgCl R.p) (he : 1 ≤ (fw.places.get k).e)
        (hys : 0 < (fw.places.get k).ys.length),
        σ (Risch.GC.K.ev _ (fw.places.get k).α) = ρ ∧
        ‖σ (Risch.GC.K.ev _ (lget (fw.places.get k).ys 0)) - embσ σ₀ yA‖ < 1 ∧
        σ.comp (algebraMap K (Risch.GC.K.Kμ (fw.places.get k).μ)) = embσ σ₀ ∧
        RingHom.ker (evPtσ C f hf gw hgw (σ.comp (algebraMap K (Risch.GC.K.Kμ (fw.places.get k).μ)))
          (σ (Risch.GC.K.ev _ (fw.places.get k).α))
          (σ (Risch.GC.K.ev _ (lget (fw.places.get k).ys 0))) (ys_pow_liftK hε f hf he hys σ)) =
          P k := by
    intro k hk ρ hρ
    obtain ⟨ε, hε, hv⟩ := hP k
    have pc : Risch.GC.K.PlaceCheck S C B fw.π (fw.places.get k) :=
      Risch.GC.K.placeCheck_of ((Risch.GC.K.checkFibre_spec hfw).1 _ (List.get_mem _ k))
    have hF : Fact (Irreducible (CPolynomial.toPoly (fw.places.get k).μ)) := ⟨S.sound _ _ pc.μIrr⟩
    have hys : 0 < (fw.places.get k).ys.length := by have := pc.unif.1; omega
    simp only [inDiscK, Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨⟨-, -⟩, hny⟩ := hk
    have hdeq : (CPolynomial.toPoly (fw.places.get k).μ).natDegree =
        (CPolynomial.toPoly fw.π).natDegree :=
      le_antisymm (natDegree_mu_leσ hε R hR f hf gw hgw hmax pc hys yA hyA hpn hny)
        (natDegree_pi_leK pc)
    have hprod := map_pi_eq_prodσ hε R hR f hf gw hgw hmax pc hys yA hyA hpn hny hdeq
    have hρ' : ((CPolynomial.toPoly fw.π).map (embσ σ₀)).eval ρ = 0 := by
      rw [eval_map]; exact hρ
    rw [hprod, eval_prod, Finset.prod_eq_zero_iff] at hρ'
    obtain ⟨θ, hθ, hθ0⟩ := hρ'
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hθ0
    have hθμ := mem_rootsμσ σ₀ hθ
    refine ⟨ε, hε, hF, sθσ σ₀ θ hθμ, pc.e_pos, hys, ?_, ?_, sθσ_comp σ₀ θ hθμ, ?_⟩
    · rw [sθσ_ev]; exact hθ0.symm
    · have := norm_lt_one_of_nilPσ R hR _ _ hny θ hθμ
      rwa [CPolynomial.toPoly_sub, eval₂_sub, pCK, CPolynomial.C_toPoly, eval₂_C,
        ← sθσ_ev σ₀ θ hθμ] at this
    · rw [ker_evPtK hε f hf gw hgw pc.e_pos hys, (Risch.GC.K.eq_placeW hmax pc hε hv).symm]
  -- the root `x_A` of `π`
  have hρ : (CPolynomial.toPoly fw.π).eval₂ (embσ σ₀) (embσ σ₀ xA) = 0 := by
    rw [hπA]; simp
  obtain ⟨εi, hεi, hFi, σi, hei, hysi, hαi, hyi, hτi, hki⟩ := hpoint i hi _ hρ
  -- `A`'s point is `(x_A, y_A)` exactly
  obtain ⟨εj, hεj, hvj⟩ := hP j
  have pcj : Risch.GC.K.PlaceCheck S C B fw.π (fw.places.get j) :=
    Risch.GC.K.placeCheck_of ((Risch.GC.K.checkFibre_spec hfw).1 _ (List.get_mem _ j))
  have hFj : Fact (Irreducible (CPolynomial.toPoly (fw.places.get j).μ)) := ⟨S.sound _ _ pcj.μIrr⟩
  have hμj := mu_eq_of_deg_oneK (monic_of_lc pcj.μlc) hdA
  set σj : Risch.GC.K.Kμ (fw.places.get j).μ →+* PadicAlgCl R.p :=
    (embσ σ₀).comp (evR _ hμj) with hσj
  have hysj : 0 < (fw.places.get j).ys.length := by have := pcj.unif.1; omega
  have hτj : σj.comp (algebraMap K (Risch.GC.K.Kμ (fw.places.get j).μ)) = embσ σ₀ := by
    rw [hσj, RingHom.comp_assoc, evR_compK, RingHom.comp_id]
  have hαj : σj (Risch.GC.K.ev _ (fw.places.get j).α) = embσ σ₀ xA := by
    have h1 : (ratPtK (fw.places.get j)).1 = xA := by rw [hratA]
    rw [hσj, RingHom.comp_apply, evR_evK, ← h1]
    congr 1
    rw [ratPtK, ← CPolynomial.eval_toPoly]
  have hyj : σj (Risch.GC.K.ev _ (lget (fw.places.get j).ys 0)) = embσ σ₀ yA := by
    have h1 : (ratPtK (fw.places.get j)).2 = yA := by rw [hratA]
    rw [hσj, RingHom.comp_apply, evR_evK, ← h1]
    congr 1
    rw [ratPtK, ← CPolynomial.eval_toPoly]
  have hkj : RingHom.ker (evPtσ C f hf gw hgw (σj.comp (algebraMap K (Risch.GC.K.Kμ (fw.places.get j).μ)))
      (σj (Risch.GC.K.ev _ (fw.places.get j).α))
      (σj (Risch.GC.K.ev _ (lget (fw.places.get j).ys 0))) (ys_pow_liftK hεj f hf pcj.e_pos hysj σj)) =
      P j := by
    rw [ker_evPtK hεj f hf gw hgw pcj.e_pos hysj, (Risch.GC.K.eq_placeW hmax pcj hεj hvj).symm]
  -- the two `y`-values agree
  have hηη : σi (Risch.GC.K.ev _ (lget (fw.places.get i).ys 0)) =
      σj (Risch.GC.K.ev _ (lget (fw.places.get j).ys 0)) := by
    refine G5.eq_of_pow_eq_of_norm_sub_lt C.n hpn _ _ ?_ ?_ ?_
    · rw [ys_pow_liftK hεi f hf hei hysi σi, ys_pow_liftK hεj f hf pcj.e_pos hysj σj, hαi, hαj, hτi,
        hτj]
    · rw [← hyA1]; exact Risch.JacK.norm_eq_of_sub_lt (by rw [hyA1]; exact hyi)
    · rw [hyj]; exact hyi
  have hPij : P i = P j := by
    rw [← hki, ← hkj]
    have hcongr : ∀ (τ τ' : K →+* PadicAlgCl R.p) (a a' b b' : PadicAlgCl R.p)
        (h : b ^ C.n = (CPolynomial.toPoly f).eval₂ τ a)
        (h' : b' ^ C.n = (CPolynomial.toPoly f).eval₂ τ' a'), τ = τ' → a = a' → b = b' →
        evPtσ C f hf gw hgw τ a b h = evPtσ C f hf gw hgw τ' a' b' h' := by
      rintro τ _ a _ b _ h h' rfl rfl rfl; rfl
    rw [hcongr _ _ _ _ _ _ _ _ (hτi.trans hτj.symm) (hαi.trans hαj.symm) hηη]
  exact hinj hPij

end Risch.G5.K
