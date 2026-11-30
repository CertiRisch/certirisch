import Risch.G5.K.SheetInt
import Risch.G5.K.DiscFactor
import Risch.G5.K.ValPi
import Risch.G5.K.OrderBranch
import Risch.G5.Base.DivSheet

/-!
# K0-3: ADR 0038 P3c over `K`: a place in `A`'s disc divides the sheet-0 expansion

`div_on_sheet0_ofσ`, `main`'s `div_on_sheet0_of` with `algebraMap ℚ ℚ_[p]` replaced by an embedding
`σ₀ : K →+* ℚ_[p]` (class σ (kind 1)) and the readings (`goodRed5K`, `pUnitK`, `inDiscK`, `pIntK`)
the service's, read through `R.Realizes σ₀`. The roots of `μ` are those of `μ.map (embσ σ₀)`; at each
root `θ` the residue map is `sθσ σ₀ θ` (`AdjoinRoot.lift (embσ σ₀) θ`), so the specialized expansion's
coefficients go through `embσ σ₀` (`sθσ_comp`). `rescale_coe` and `aeval_mk_coe` (over `𝕂`, `ℤ_p`) are
`main`'s, reused. `main`'s `div_on_sheet0` (the `checkSupp` form) is not reached by scope (a).
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open Risch.GCInt Polynomial IsDedekindDomain CompPoly

section Padic

variable {p : ℕ} [Fact p.Prime]

lemma embσ_eq (σ₀ : K →+* ℚ_[p]) : (algebraMap ℚ_[p] (PadicAlgCl p)).comp σ₀ = embσ σ₀ := rfl

lemma embσ_apply (σ₀ : K →+* ℚ_[p]) (a : K) : algebraMap ℚ_[p] (PadicAlgCl p) (σ₀ a) = embσ σ₀ a := rfl

end Padic

theorem div_on_sheet0_ofσ (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]}
    (hR : R.Realizes σ₀) (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K) (hp : goodRed5K R C.n f gw = true)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hsupp : Risch.GC.K.SuppFacts S C B mc Bi mci s)
    (v : HeightOneSpectrum (Risch.GC.K.OC C)) (fw : FibreWK K W) (hfw : fw ∈ s.fins) (w : PlaceWK K W)
    (hwf : w ∈ fw.places) (hw : Risch.GC.K.PlaceIs C w v.asIdeal) (xA yA : K)
    (hyA : pUnitK R yA = true) (hdisc : inDiscK R xA yA w = true)
    (Y₀ : PowerSeries ℚ_[R.p]) (hY : Y₀ ^ C.n = shiftQpσ σ₀ f xA)
    (hY0 : PowerSeries.constantCoeff Y₀ = σ₀ yA)
    (b : Fin C.n → Polynomial K) (hb : ∀ j i, pIntK R ((b j).coeff i) = true)
    (z : FF C) (hz : InRK C z b) (k : ℕ)
    (hk : Risch.GC.K.Place.val C (.inl v) z ≤ WithZero.exp (-(k : ℤ))) :
    ∃ q : PowerSeries ℚ_[R.p], IntPS q ∧
      sheetExpσ σ₀ xA Y₀ b = (PowerSeries.C ((σ₀ (fw.π.coeff fw.π.natDegree))⁻¹) *
        shiftQpσ σ₀ fw.π xA) ^ (k * (w.μ.natDegree / fw.π.natDegree)) * q := by
  obtain ⟨hx, hY₀, hS⟩ := intPS_sheetExpσ R hR C f hf gw hp xA yA hyA Y₀ hY hY0 b hb
  by_cases hex : k * (w.μ.natDegree / fw.π.natDegree) = 0
  · exact ⟨_, hS, by rw [hex, pow_zero, one_mul]⟩
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, zero_mul] at hex; exact absurd rfl hex
    · exact h
  have hq1 : 1 ≤ w.μ.natDegree / fw.π.natDegree := by
    rcases Nat.eq_zero_or_pos (w.μ.natDegree / fw.π.natDegree) with h | h
    · rw [h, mul_zero] at hex; exact absurd rfl hex
    · exact h
  -- the checks
  obtain ⟨hB, -, pc⟩ := placeCheck_of_supp_ofK C B mc Bi mci s hsupp fw hfw w hwf
  have hmax := hB
  have : Fact (Irreducible (CPolynomial.toPoly w.μ)) := ⟨S.sound _ _ pc.μIrr⟩
  have hπirr := S.sound _ _ pc.πIrr
  have hπm := Risch.GC.K.monic_of_lc pc.πlc
  simp only [inDiscK, Bool.and_eq_true, beq_iff_eq] at hdisc
  obtain ⟨⟨he, hnα⟩, hny⟩ := hdisc
  have hn : 2 ≤ C.n := two_le_n_of_superFK hf
  have hp' := hp
  simp only [goodRed5K, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hp'
  obtain ⟨⟨⟨⟨⟨⟨hp2, hmod⟩, hfi⟩, -⟩, -⟩, -⟩, hgw⟩ := hp'
  have hpr : R.p.Prime := Fact.out
  have hpn0 : ¬ R.p ∣ C.n := by
    intro hd
    have hle := Nat.le_of_dvd (by omega) hd
    rcases Nat.lt_or_ge R.p C.n with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hmod; exact hpr.one_lt.ne' hmod
    · have : R.p = C.n := le_antisymm hle hge
      rw [this, Nat.mod_self] at hmod; exact absurd hmod (by omega)
  have hpn : ‖((C.n : ℕ) : (PadicAlgCl R.p))‖ = 1 := by
    rw [show ((C.n : ℕ) : (PadicAlgCl R.p)) = algebraMap ℚ_[R.p] (PadicAlgCl R.p) (C.n : ℚ_[R.p]) by simp, norm_algebraMap_Qp]
    have h1 := Padic.norm_int_le_one (p := R.p) (C.n : ℤ)
    have h2 : ¬ ‖((C.n : ℤ) : ℚ_[R.p])‖ < 1 := by
      rw [Padic.norm_intCast_lt_one_iff]; exact_mod_cast hpn0
    push_cast at h1 h2
    exact le_antisymm h1 (not_lt.1 h2)
  obtain ⟨ε, hε, hvε⟩ := hw
  -- `ys` is nonempty (else `−y_A` would be topologically nilpotent)
  have hμdeg : 1 ≤ (CPolynomial.toPoly w.μ).natDegree :=
    Irreducible.natDegree_pos (Fact.out : Irreducible (CPolynomial.toPoly w.μ))
  obtain ⟨θ₁, hθ₁⟩ : (rootsμσ σ₀ w).Nonempty := by
    rw [← Finset.card_pos, card_rootsμσ σ₀]; omega
  have hys : 0 < w.ys.length := by
    by_contra h0
    have hnil := norm_lt_one_of_nilPσ R hR _ _ hny θ₁ (mem_rootsμσ σ₀ hθ₁)
    have hl : lget w.ys 0 = 0 := by simp [lget, List.length_eq_zero_iff.1 (by omega : w.ys.length = 0)]
    rw [hl, zero_sub, CPolynomial.toPoly_neg, eval₂_neg, norm_neg, pCK, CPolynomial.C_toPoly, eval₂_C,
      norm_eq_one_of_pUnitσ R hR _ hyA] at hnil
    exact lt_irrefl _ hnil
  -- `deg μ = deg π`
  have hle := natDegree_mu_leσ hε R hR f hf gw hgw hmax pc hys yA hyA hpn hny
  have hdeq : (CPolynomial.toPoly w.μ).natDegree = (CPolynomial.toPoly fw.π).natDegree := by
    refine le_antisymm hle ?_
    rw [← CPolynomial.natDegree_toPoly, ← CPolynomial.natDegree_toPoly]
    have hπpos : 0 < fw.π.natDegree := by
      rw [CPolynomial.natDegree_toPoly]; exact Irreducible.natDegree_pos hπirr
    have := (Nat.le_div_iff_mul_le hπpos).1 hq1
    omega
  have hexp : w.μ.natDegree / fw.π.natDegree = 1 := by
    rw [CPolynomial.natDegree_toPoly, CPolynomial.natDegree_toPoly, hdeq,
      Nat.div_self (Irreducible.natDegree_pos hπirr)]
  have hlc1 : fw.π.coeff fw.π.natDegree = 1 := by
    rw [CPolynomial.coeff_toPoly, CPolynomial.natDegree_toPoly]; exact hπm.coeff_natDegree
  rw [hexp, mul_one, hlc1, map_one, inv_one, map_one, one_mul]
  -- the roots `β_θ = α(θ) − x_A`
  set β : (PadicAlgCl R.p) → (PadicAlgCl R.p) := fun θ => (CPolynomial.toPoly w.α).eval₂ (embσ σ₀) θ - embσ σ₀ xA with hβdef
  have hβ1 : ∀ θ ∈ rootsμσ σ₀ w, ‖β θ‖ < 1 := by
    intro θ hθ
    have := norm_lt_one_of_nilPσ R hR _ _ hnα θ (mem_rootsμσ σ₀ hθ)
    rwa [CPolynomial.toPoly_sub, eval₂_sub, pCK, CPolynomial.C_toPoly, eval₂_C] at this
  have hβinj : Set.InjOn β (rootsμσ σ₀ w) := by
    intro θ hθ θ' hθ' h
    exact alpha_injOnσ hε R hR f hf gw hgw hmax pc hys yA hyA hpn hny hθ hθ' (sub_left_injective h)
  -- `Π = π(x_A + s)` over `ℚ_p`, and its image over `(PadicAlgCl R.p)`
  set Pq : ℚ_[R.p][X] := (qpPolyσ σ₀ fw.π).comp (X + Polynomial.C (σ₀ xA)) with hPqdef
  have hPK : Pq.map (algebraMap ℚ_[R.p] (PadicAlgCl R.p)) = ∏ θ ∈ rootsμσ σ₀ w, (X - Polynomial.C (β θ)) := by
    have h1 := map_pi_eq_prodσ hε R hR f hf gw hgw hmax pc hys yA hyA hpn hny hdeq
    rw [hPqdef, Polynomial.map_comp, qpPolyσ, Polynomial.map_map, embσ_eq, h1, Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun θ _ => ?_
    simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, sub_comp, X_comp, C_comp,
      hβdef, embσ_apply]
    rw [map_sub]
    ring
  have hPdisc : DiscPoly (Pq.map (algebraMap ℚ_[R.p] (PadicAlgCl R.p))) := by
    rw [hPK]; exact prod_X_sub_C_disc _ _ hβ1
  set PZ := liftZP Pq (int_of_disc Pq hPdisc) with hPZdef
  have hPZ : PZ.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[R.p]) :=
    isDistinguishedAt_liftZP Pq hPdisc
  have hm := isDistinguishedAt_pow hPZ k
  set SZ := liftZ (sheetExpσ σ₀ xA Y₀ b) hS with hSZdef
  obtain ⟨q, r, hrdeg, hqr⟩ := exists_div_dist (PZ ^ k) hm SZ
  have hι : Function.Injective (algebraMap ℤ_[R.p] (PadicAlgCl R.p)) := by
    rw [IsScalarTower.algebraMap_eq ℤ_[R.p] ℚ_[R.p] (PadicAlgCl R.p)]
    exact (algebraMap ℚ_[R.p] (PadicAlgCl R.p)).injective.comp (FaithfulSMul.algebraMap_injective ℤ_[R.p] ℚ_[R.p])
  have hPKdeg : (Pq.map (algebraMap ℚ_[R.p] (PadicAlgCl R.p))).natDegree = PZ.natDegree := by
    rw [← map_liftZP Pq (int_of_disc Pq hPdisc), Polynomial.map_map, ← IsScalarTower.algebraMap_eq,
      natDegree_map_eq_of_injective hι]
  -- the core: `(X − β_θ)ᵏ` divides `r` at every root
  have hdvd : ∀ θ ∈ rootsμσ σ₀ w, (X - Polynomial.C (β θ)) ^ k ∣
      r.map (algebraMap ℤ_[R.p] (PadicAlgCl R.p)) := by
    intro θ hθ
    have hθμ := mem_rootsμσ σ₀ hθ
    set σ := sθσ σ₀ θ hθμ with hσdef
    have hμm : (CPolynomial.toPoly w.μ).Monic := Risch.GC.K.monic_of_lc pc.μlc
    set c₀ : (PadicAlgCl R.p) := σ (ev w.μ w.c) with hc₀def
    have hc₀ : c₀ ≠ 0 := by
      intro h0
      have h1 : ev w.μ (w.c * w.cinv) = 1 := by rw [← Risch.GC.K.ev_nred hμm, pc.c_unit, map_one]
      have h2 := congrArg σ h1
      rw [map_mul, map_mul, ← hc₀def, h0, zero_mul, map_one] at h2
      exact zero_ne_one h2
    set αθ : (PadicAlgCl R.p) := σ (ev w.μ w.α) with hαθdef
    have hαβ : αθ = β θ + embσ σ₀ xA := by
      rw [hβdef]; simp only [hαθdef, hσdef, sθσ_ev]; ring
    set ε' := (lmap σ).comp ε with hε'def
    -- the specialized expansion of `a(x)`
    let shK : K[X] → PowerSeries (PadicAlgCl R.p) := fun a =>
      PowerSeries.rescale c₀ (((a.map (embσ σ₀)).comp (X + Polynomial.C αθ) : (PadicAlgCl R.p)[X]) : PowerSeries (PadicAlgCl R.p))
    have hεa : ∀ a : K[X], ε' (algebraMap K[X] (FF C) a) = HahnSeries.ofPowerSeries ℤ (PadicAlgCl R.p) (shK a) := by
      intro a
      simp only [ε', RingHom.comp_apply]
      rw [Risch.GC.K.eps_algebraMap hε, lmap_ofPS, map_rhoWK w he σ αθ c₀ rfl rfl a, hσdef, sθσ_comp]
    -- `y`: a power series `T` with `Tⁿ = f(αθ + c₀t)` and `T(0) = η`
    have hy0 : ((0 : ℤ) : WithTop ℤ) ≤ (ε' (yF C)).orderTop := spec_nonnegK hvε σ (Risch.GC.K.yOC C)
    set T := PowerSeries.mk fun n => (ε' (yF C)).coeff n with hTdef
    have hyT : ε' (yF C) = HahnSeries.ofPowerSeries ℤ (PadicAlgCl R.p) T := eq_ofPS_of_nonneg _ hy0
    have hyn : yF C ^ C.n = algebraMap K[X] (FF C) (CPolynomial.toPoly f) := by
      have h := aeval_yF_toPolyK C
      rw [toPoly_of_superFK C hf, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h
      exact h
    have hTn : T ^ C.n = shK (CPolynomial.toPoly f) := by
      have h := congrArg ε' hyn
      rw [map_pow, hyT, hεa, ← map_pow] at h
      exact HahnSeries.ofPowerSeries_injective h
    set η : (PadicAlgCl R.p) := σ (ev w.μ (lget w.ys 0)) with hηdef
    have hT0 : PowerSeries.constantCoeff T = η := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hTdef, PowerSeries.coeff_mk]
      simp only [ε', RingHom.comp_apply]
      rw [lmap_coeff]
      have h1 := hε.2.1 0 hys
      simp only [Nat.cast_zero, RingEquiv.refl_apply] at h1
      rw [Nat.cast_zero, h1, ← Risch.GC.K.ev_apply]
    -- `z`: its specialized expansion `Zθ` vanishes to order `k`
    set zOC : Risch.GC.K.OC C := ∑ j, algebraMap K[X] (Risch.GC.K.OC C) (b j) * Risch.GC.K.yOC C ^ (j : ℕ) with hzOCdef
    have hzOC : (zOC : FF C) = z := by
      rw [hz]
      simp only [zOC]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF C)]
      rfl
    set Zθ : PowerSeries (PadicAlgCl R.p) := ∑ j : Fin C.n, shK (b j) * T ^ (j : ℕ) with hZθdef
    have hεz : ε' z = HahnSeries.ofPowerSeries ℤ (PadicAlgCl R.p) Zθ := by
      rw [hz, map_sum, hZθdef, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, hyT, ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF C), hεa,
        map_mul, map_pow]
    have hzk : zOC ∈ v.asIdeal ^ k := by
      rw [← HeightOneSpectrum.intValuation_le_pow_iff_mem]
      have : Risch.GC.K.Place.val C (.inl v) z = v.intValuation zOC := by
        show v.valuation (FF C) z = _
        rw [← hzOC]
        exact HeightOneSpectrum.valuation_of_algebraMap v zOC
      rwa [this] at hk
    have hZk : ∀ i < k, PowerSeries.coeff i Zθ = 0 := by
      have h := spec_ge_of_memK hvε σ zOC k hzk
      rw [hzOC] at h
      change (((k : ℕ) : ℤ) : WithTop ℤ) ≤ (ε' z).orderTop at h
      rwa [hεz, le_orderTop_ofPS_iff] at h
    -- the truncated ring `(PadicAlgCl R.p)⟦t⟧⧸(tᵏ)` and the point `β_θ + c₀ t`
    set I : Ideal (PowerSeries (PadicAlgCl R.p)) := Ideal.span {(PowerSeries.X : PowerSeries (PadicAlgCl R.p)) ^ k} with hIdef
    set G : (PadicAlgCl R.p)[X] := Polynomial.C (β θ) + Polynomial.C c₀ * X with hGdef
    set a := Ideal.Quotient.mk I (G : PowerSeries (PadicAlgCl R.p)) with hadef
    have hPZK : PZ.map (algebraMap ℤ_[R.p] (PadicAlgCl R.p)) = Pq.map (algebraMap ℚ_[R.p] (PadicAlgCl R.p)) := by
      rw [IsScalarTower.algebraMap_eq ℤ_[R.p] ℚ_[R.p] (PadicAlgCl R.p), ← Polynomial.map_map, hPZdef, map_liftZP]
    have hXdvd : (X : (PadicAlgCl R.p)[X]) ∣ (PZ.map (algebraMap ℤ_[R.p] (PadicAlgCl R.p))).comp G := by
      rw [hPZK, hPK, prod_comp]
      refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hθ)
      rw [sub_comp, X_comp, C_comp, hGdef]
      exact ⟨Polynomial.C c₀, by ring⟩
    have hmemI : ∀ F : PowerSeries (PadicAlgCl R.p), (∀ i < k, PowerSeries.coeff i F = 0) → Ideal.Quotient.mk I F = 0 := by
      intro F hF
      rw [Ideal.Quotient.eq_zero_iff_mem, hIdef, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
      exact hF
    have ha : aeval a (PZ ^ k) = 0 := by
      rw [map_pow, hadef, aeval_mk_coe, ← map_pow, ← Polynomial.coe_pow]
      apply hmemI
      intro i hi
      obtain ⟨Q, hQ⟩ := hXdvd
      rw [hQ, mul_pow, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, PowerSeries.coeff_X_pow_mul']
      simp [show ¬ k ≤ i by omega]
    set ev := evQ (PZ ^ k) hm a ha with hevdef
    -- `ev` on the shifted polynomials is the specialized expansion
    have hevP : ∀ (P : K[X]) (hP : IntP ((P.map σ₀).comp
        (X + Polynomial.C (σ₀ xA)))),
        ev (liftZP _ hP : PowerSeries ℤ_[R.p]) = Ideal.Quotient.mk I (shK P) := by
      intro P hP
      rw [hevdef, evQ_coe, hadef, aeval_mk_coe]
      congr 1
      simp only [shK]
      rw [rescale_coe]
      congr 1
      rw [IsScalarTower.algebraMap_eq ℤ_[R.p] ℚ_[R.p] (PadicAlgCl R.p), ← Polynomial.map_map, map_liftZP,
        Polynomial.map_comp, Polynomial.map_map, embσ_eq, comp_assoc,
        comp_assoc, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, add_comp, X_comp, C_comp,
        add_comp, X_comp, C_comp, hGdef, hαβ]
      have hxA : algebraMap ℚ_[R.p] (PadicAlgCl R.p) (σ₀ xA) = embσ σ₀ xA := rfl
      rw [hxA]
      congr 1
      simp only [map_add]
      ring
    -- `Y₀` and `Y₀ⁿ = f(x_A + s)`, lifted to `ℤ_p`
    have hFint : IntP (((CPolynomial.toPoly f).map σ₀).comp
        (X + Polynomial.C (σ₀ xA))) := intP_shift _ (norm_coeff_map_leσ R hR f hfi) _ hx
    set YZ := liftZ Y₀ hY₀ with hYZdef
    have hYZn : YZ ^ C.n = (liftZP _ hFint : PowerSeries ℤ_[R.p]) := by
      apply map_ι_injective
      rw [map_pow, hYZdef, map_liftZ, hY, ← Polynomial.polynomial_map_coe, map_liftZP]
      rfl
    -- the constant coefficient on `(PadicAlgCl R.p)⟦t⟧⧸(tᵏ)`, as an algebra hom
    let resTA : (PowerSeries (PadicAlgCl R.p) ⧸ I) →ₐ[ℤ_[R.p]] (PadicAlgCl R.p) :=
      { resT k hk1 with
        commutes' := fun r => by
          rw [← Ideal.Quotient.mk_algebraMap]
          show resT k hk1 (Ideal.Quotient.mk I (algebraMap ℤ_[R.p] (PowerSeries (PadicAlgCl R.p)) r)) = _
          rw [resT_mk, PowerSeries.algebraMap_apply, PowerSeries.constantCoeff_C] }
    have hresTA : ∀ F, resTA (Ideal.Quotient.mk I F) = PowerSeries.constantCoeff F := fun F => rfl
    have hresa : resTA a = β θ := by
      rw [hadef, hresTA, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, hGdef]
      simp
    have hβroot : aeval (β θ) (PZ ^ k) = 0 := by
      rw [← hresa, aeval_algHom_apply, ha, map_zero]
    have hdegm : 1 ≤ (PZ ^ k).natDegree := by
      rw [natDegree_pow, ← hPKdeg, hPK, natDegree_prod_of_monic _ _ fun θ' _ => monic_X_sub_C _]
      simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
      rw [card_rootsμσ σ₀]
      have := Nat.mul_le_mul hk1 hμdeg
      omega
    have hv₀ : resTA (ev YZ) = Risch.JacK.evAt (PZ ^ k) hm (β θ) hβroot YZ := by
      rw [hevdef, evQ_comp]
      have : ∀ (β' : (PadicAlgCl R.p)) (h' : aeval β' (PZ ^ k) = 0), β' = β θ →
          evQ (PZ ^ k) hm β' h' YZ = Risch.JacK.evAt (PZ ^ k) hm (β θ) hβroot YZ := by
        rintro _ _ rfl; rfl
      exact this _ _ hresa
    obtain ⟨hv1, hvrd⟩ := Risch.JacK.evAt_integral hm hβroot (hβ1 θ hθ) hdegm YZ
    have hYZ0 : algebraMap ℤ_[R.p] (PadicAlgCl R.p) (PowerSeries.constantCoeff YZ) = embσ σ₀ yA := by
      rw [IsScalarTower.algebraMap_apply ℤ_[R.p] ℚ_[R.p] (PadicAlgCl R.p), ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        ← PowerSeries.coeff_map, hYZdef, map_liftZ, PowerSeries.coeff_zero_eq_constantCoeff_apply, hY0,
        embσ_apply]
    have hyA1 : ‖embσ σ₀ yA‖ = 1 := norm_eq_one_of_pUnitσ R hR _ hyA
    rw [hYZ0, Risch.JacK.rd_eq_iff hv1 hyA1.le, ← hv₀] at hvrd
    -- `η` is close to `y_A`
    have hηy : ‖η - embσ σ₀ yA‖ < 1 := by
      have := norm_lt_one_of_nilPσ R hR _ _ hny θ hθμ
      rwa [CPolynomial.toPoly_sub, eval₂_sub, pCK, CPolynomial.C_toPoly, eval₂_C, ← sθσ_ev σ₀ θ hθμ] at this
    have hη1 : ‖η‖ = 1 := by
      rw [← hyA1]; exact Risch.JacK.norm_eq_of_sub_lt (by rw [hyA1]; exact hηy)
    -- both are `n`-th roots of `f(αθ)`
    have hηn : η ^ C.n = (CPolynomial.toPoly f).eval₂ (embσ σ₀) αθ := by
      have := congrArg σ (ev_ys_powK hε f hf pc.e_pos hys)
      rwa [map_pow, lift_ev2K, hσdef, sθσ_comp] at this
    have hevF : ev (liftZP _ hFint : PowerSeries ℤ_[R.p]) = Ideal.Quotient.mk I (shK (CPolynomial.toPoly f)) :=
      hevP _ hFint
    have hv₀n : (resTA (ev YZ)) ^ C.n = (CPolynomial.toPoly f).eval₂ (embσ σ₀) αθ := by
      rw [← map_pow, ← map_pow, hYZn, hevF, hresTA]
      simp only [shK]
      rw [rescale_coe, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
        coeff_zero_eq_eval_zero, eval_comp, eval_comp, eval_mul, eval_C, eval_X, mul_zero, eval_add,
        eval_X, eval_C, zero_add, eval_map]
    have hηv : η = resTA (ev YZ) := by
      refine eq_of_pow_eq_of_norm_sub_lt C.n hpn η _ (by rw [hηn, hv₀n]) hη1 ?_
      rw [← dist_eq_norm]
      refine lt_of_le_of_lt (dist_triangle_max _ (embσ σ₀ yA) _) (max_lt ?_ ?_)
      · rw [dist_eq_norm]; exact hηy
      · rw [dist_comm, dist_eq_norm]; exact hvrd
    -- so `ev Y₀ = T` in `𝕂⟦t⟧⧸(tᵏ)`
    have hnK : ((C.n : ℕ) : (PadicAlgCl R.p)) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hpn; exact zero_ne_one hpn
    have hevY : ev YZ = Ideal.Quotient.mk I T := by
      refine eq_of_pow_eq_trunc k hk1 C.n hnK _ _ ?_ ?_ ?_
      · rw [← map_pow, hYZn, hevF, ← hTn, map_pow]
      · show resTA (ev YZ) = resT k hk1 (Ideal.Quotient.mk I T)
        rw [resT_mk, hT0, ← hηv]
      · show resTA (ev YZ) ≠ 0
        rw [← hηv]; intro h0; rw [h0, norm_zero] at hη1; exact zero_ne_one hη1
    -- `ev` of the sheet expansion is `Zθ`, which vanishes mod `tᵏ`
    have hbint : ∀ j : Fin C.n, IntP (((b j).map σ₀).comp
        (X + Polynomial.C (σ₀ xA))) := fun j =>
      intP_shift _ (fun i => by rw [coeff_map]; exact norm_rat_le_one_of_pIntσ R hR _ (hb j i)) _ hx
    have hSZsum : SZ = ∑ j : Fin C.n, (liftZP _ (hbint j) : PowerSeries ℤ_[R.p]) * YZ ^ (j : ℕ) := by
      apply map_ι_injective
      rw [hSZdef, map_liftZ, map_sum, sheetExpσ]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, ← Polynomial.polynomial_map_coe, map_liftZP, hYZdef, map_liftZ]
    have hevS : ev SZ = 0 := by
      rw [hSZsum, map_sum]
      have : ∑ j : Fin C.n, ev ((liftZP _ (hbint j) : PowerSeries ℤ_[R.p]) * YZ ^ (j : ℕ)) =
          Ideal.Quotient.mk I Zθ := by
        rw [hZθdef, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, map_pow, hevP, hevY, ← map_pow, ← map_mul]
      rw [this]
      exact hmemI _ hZk
    -- so `aeval a r = 0`
    have hr0 : aeval a r = 0 := by
      have := hevS
      rw [hqr, map_add, map_mul, hevdef, evQ_coe, evQ_coe, ha, zero_mul, zero_add] at this
      exact this
    rw [hadef, aeval_mk_coe, Ideal.Quotient.eq_zero_iff_mem, hIdef, Ideal.mem_span_singleton,
      PowerSeries.X_pow_dvd_iff] at hr0
    rw [X_sub_C_pow_dvd_iff (β θ) c₀ hc₀]
    intro i hi
    have := hr0 i hi
    rwa [Polynomial.coeff_coe, hGdef] at this
  -- so `r = 0`
  have hr : r = 0 := by
    have hall : (Pq.map (algebraMap ℚ_[R.p] (PadicAlgCl R.p))) ^ k ∣ r.map (algebraMap ℤ_[R.p] (PadicAlgCl R.p)) := by
      rw [hPK, ← Finset.prod_pow]
      refine Finset.prod_dvd_of_coprime (fun θ hθ θ' hθ' hne => ?_) hdvd
      exact (isCoprime_X_sub_C_of_isUnit_sub
        (sub_ne_zero_of_ne fun h => hne (hβinj hθ hθ' h)).isUnit).pow
    by_contra hr0
    have hr0' : r.map (algebraMap ℤ_[R.p] (PadicAlgCl R.p)) ≠ 0 := (Polynomial.map_ne_zero_iff hι).2 hr0
    have h1 := natDegree_le_of_dvd hall hr0'
    rw [natDegree_pow, hPKdeg, natDegree_map_eq_of_injective hι] at h1
    have h2 : r.degree < (PZ ^ k).natDegree := hrdeg
    rw [natDegree_pow] at h2
    have h3 : r.natDegree < k * PZ.natDegree := by
      rw [Polynomial.degree_eq_natDegree hr0] at h2; exact_mod_cast h2
    omega
  -- conclude
  refine ⟨PowerSeries.map (algebraMap ℤ_[R.p] ℚ_[R.p]) q, intPS_map q, ?_⟩
  have h := congrArg (PowerSeries.map (algebraMap ℤ_[R.p] ℚ_[R.p])) hqr
  rw [hSZdef, map_liftZ, hr, Polynomial.coe_zero, add_zero, map_mul, Polynomial.coe_pow, map_pow,
    ← Polynomial.polynomial_map_coe, hPZdef, map_liftZP] at h
  rw [h]
  rfl

end Risch.G5.K
