import Risch.G5.SheetInt
import Risch.G5.ValPi

/-!
# ADR 0038 P3c: a place in `A`'s disc divides the sheet-0 expansion

`div_on_sheet0`. With `Π = π(x_A + s)` (distinguished over `ℤ_p`: its roots are `α(θ) − x_A` for the
roots `θ` of `μ`, all in the open disc, and `deg μ = deg π` by `natDegree_mu_le`), Weierstrass
division `S = Πᵏ q + r` of the sheet expansion `S`; at each root `θ`, evaluating `S` modulo
`(s − β_θ)ᵏ` (`evQ` into `𝕂⟦t⟧⧸(tᵏ)` at `β_θ + c_θ t`) gives the place's expansion of `z` modulo
`tᵏ`, which is `0` because `ord_v z ≥ k`; so `(X − β_θ)ᵏ ∣ r` for every `θ`, and `r = 0`.
-/

namespace Risch.G5

open Risch.GC Risch.GCInt Polynomial IsDedekindDomain CompPoly

/-- `rescale c` of a polynomial is the polynomial composed with `c·X`. -/
lemma rescale_coe {K : Type*} [CommRing K] (c : K) (Q : K[X]) :
    PowerSeries.rescale c (Q : PowerSeries K) = ((Q.comp (Polynomial.C c * X) : K[X]) : PowerSeries K) := by
  have key : (PowerSeries.rescale c).comp (Polynomial.coeToPowerSeries.ringHom (R := K)) =
      (Polynomial.coeToPowerSeries.ringHom (R := K)).comp (Polynomial.compRingHom (Polynomial.C c * X)) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp [rescale_C']
    · simp [PowerSeries.rescale_X]
  exact congrArg (fun φ => φ Q) key

section Internal

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- `aeval` at the image of a polynomial in `𝕂⟦t⟧⧸I` is the image of the composite. -/
lemma aeval_mk_coe (I : Ideal (PowerSeries 𝕂)) (G : 𝕂[X]) (P : ℤ_[p][X]) :
    aeval (Ideal.Quotient.mk I (G : PowerSeries 𝕂)) P =
      Ideal.Quotient.mk I (((P.map (algebraMap ℤ_[p] 𝕂)).comp G : 𝕂[X]) : PowerSeries 𝕂) := by
  have key : (aeval (Ideal.Quotient.mk I (G : PowerSeries 𝕂))).toRingHom =
      (Ideal.Quotient.mk I).comp ((Polynomial.coeToPowerSeries.ringHom (R := 𝕂)).comp
        ((Polynomial.compRingHom G).comp (Polynomial.mapRingHom (algebraMap ℤ_[p] 𝕂)))) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, RingHom.comp_apply,
        Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.coe_compRingHom, C_comp,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
      rw [← PowerSeries.algebraMap_apply, Ideal.Quotient.mk_algebraMap]
    · simp
  exact congrArg (fun φ => φ P) key

/-- **P3c (the bridge: a place in `A`'s disc).** Let `fw` be a fibre of a checked support
(`fw ∈ s.fins`, `checkSupp … s = true`: ADR 0029's fibre check, so `π` is certified irreducible and
`π(α) ≡ 0 mod μ`; v3, re-review H-1), `w ∈ fw.places` a witness of `v`, passing `inDisc p x_A y_A`;
`Y₀` the sheet-0 branch (`Y₀(0) = y_A`, a `p`-unit); and `z ∈ R` with `p`-integral coordinates and
`ord_v z ≥ k`. Then `π̂(x_A + t)^{k·(deg μ / deg π)}` (`π̂ = π/lc π`) divides `z`'s sheet-0 expansion
in `ℤ_p⟦t⟧` (the factor `W` of step 3). The exponent `k·(deg μ/deg π)` is right only because
`inDisc` forces residue degree 1 over the fibre on sheet 0: two points of `v` over one root of `π`
would lie on different sheets (re-review H-1). Without the fibre hypothesis the statement is false
(`RevP3c.lean`: `π = x` for the place `(7, 1)` of `C_g5f`). -/
theorem div_on_sheet0_of (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ)
    (hf : superF C = some f) (gw : GoodW) (hp : goodRed5 p C.n f gw = true)
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hsupp : SuppFacts C B mc Bi mci s)
    (v : HeightOneSpectrum (OC C)) (fw : FibreW) (hfw : fw ∈ s.fins) (w : PlaceW) (hwf : w ∈ fw.places)
    (hw : PlaceIs C w v.asIdeal) (xA yA : ℚ) (hyA : pUnit p yA = true)
    (hdisc : inDisc p xA yA w = true)
    (Y₀ : PowerSeries ℚ_[p]) (hY : Y₀ ^ C.n = shiftQp p f xA)
    (hY0 : PowerSeries.constantCoeff Y₀ = (yA : ℚ_[p]))
    (b : Fin C.n → Polynomial ℚ) (hb : ∀ j i, pInt p ((b j).coeff i) = true)
    (z : FF C) (hz : InR C z b) (k : ℕ) (hk : Place.val C (.inl v) z ≤ WithZero.exp (-(k : ℤ))) :
    ∃ q : PowerSeries ℚ_[p], IntPS q ∧
      sheetExp xA Y₀ b = (PowerSeries.C ((fw.π.coeff fw.π.natDegree : ℚ_[p])⁻¹) * shiftQp p fw.π xA) ^
        (k * (w.μ.natDegree / fw.π.natDegree)) * q := by
  obtain ⟨hx, hY₀, hS⟩ := intPS_sheetExp C f hf gw hp xA yA hyA Y₀ hY hY0 b hb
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
  obtain ⟨hB, -, pc⟩ := placeCheck_of_supp_of C B mc Bi mci s hsupp fw hfw w hwf
  have hmax := hB
  have : Fact (Irreducible (CPolynomial.toPoly w.μ)) := ⟨irreducible_of_checkIrrQZ _ _ _ pc.μIrr⟩
  have hπirr := irreducible_of_checkIrrQZ _ _ _ pc.πIrr
  have hπm := monic_of_checkIrrQZ pc.πIrr
  simp only [inDisc, Bool.and_eq_true, beq_iff_eq] at hdisc
  obtain ⟨⟨he, hnα⟩, hny⟩ := hdisc
  have hn : 2 ≤ C.n := two_le_n_of_superF hf
  have hp' := hp
  simp only [goodRed5, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at hp'
  obtain ⟨⟨⟨⟨⟨⟨⟨hpr, hp2⟩, hmod⟩, hfi⟩, -⟩, -⟩, -⟩, hgw⟩ := hp'
  have hpn0 : ¬ p ∣ C.n := by
    intro hd
    have hle := Nat.le_of_dvd (by omega) hd
    rcases Nat.lt_or_ge p C.n with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hmod; exact hpr.one_lt.ne' hmod
    · have : p = C.n := le_antisymm hle hge
      rw [this, Nat.mod_self] at hmod; exact absurd hmod (by omega)
  have hpn : ‖((C.n : ℕ) : 𝕂)‖ = 1 := by
    rw [show ((C.n : ℕ) : 𝕂) = algebraMap ℚ_[p] 𝕂 (C.n : ℚ_[p]) by simp, norm_algebraMap_Qp]
    have h1 := Padic.norm_int_le_one (p := p) (C.n : ℤ)
    have h2 : ¬ ‖((C.n : ℤ) : ℚ_[p])‖ < 1 := by
      rw [Padic.norm_intCast_lt_one_iff]; exact_mod_cast hpn0
    push_cast at h1 h2
    exact le_antisymm h1 (not_lt.1 h2)
  obtain ⟨ε, hε, hvε⟩ := hw
  -- `ys` is nonempty (else `−y_A` would be topologically nilpotent)
  have hμdeg : 1 ≤ (CPolynomial.toPoly w.μ).natDegree :=
    Irreducible.natDegree_pos (Fact.out : Irreducible (CPolynomial.toPoly w.μ))
  obtain ⟨θ₁, hθ₁⟩ : (rootsμ (p := p) w).Nonempty := by
    rw [← Finset.card_pos, card_rootsμ]; omega
  have hys : 0 < w.ys.length := by
    by_contra h0
    have hnil := norm_lt_one_of_nilP _ _ hny θ₁ (mem_rootsμ hθ₁)
    have hl : lget w.ys 0 = 0 := by simp [lget, List.length_eq_zero_iff.1 (by omega : w.ys.length = 0)]
    rw [hl, zero_sub, CPolynomial.toPoly_neg, map_neg, norm_neg, pC, CPolynomial.C_toPoly, aeval_C,
      norm_eq_one_of_pUnit _ hyA] at hnil
    exact lt_irrefl _ hnil
  -- `deg μ = deg π`
  have hle := natDegree_mu_le hε f hf gw hgw hmax pc hys yA hyA hpn hny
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
  rw [hexp, mul_one, hlc1, Rat.cast_one, inv_one, map_one, one_mul]
  -- the roots `β_θ = α(θ) − x_A`
  set β : 𝕂 → 𝕂 := fun θ => aeval θ (CPolynomial.toPoly w.α) - algebraMap ℚ 𝕂 xA with hβdef
  have hβ1 : ∀ θ ∈ rootsμ (p := p) w, ‖β θ‖ < 1 := by
    intro θ hθ
    have := norm_lt_one_of_nilP _ _ hnα θ (mem_rootsμ hθ)
    rwa [CPolynomial.toPoly_sub, map_sub, pC, CPolynomial.C_toPoly, aeval_C] at this
  have hβinj : Set.InjOn β (rootsμ (p := p) w) := by
    intro θ hθ θ' hθ' h
    exact alpha_injOn hε f hf gw hgw hmax pc hys yA hyA hpn hny hθ hθ' (sub_left_injective h)
  -- `Π = π(x_A + s)` over `ℚ_p`, and its image over `𝕂`
  set Pq : ℚ_[p][X] := (qpPoly p fw.π).comp (X + Polynomial.C ((xA : ℚ) : ℚ_[p])) with hPqdef
  have hPK : Pq.map (algebraMap ℚ_[p] 𝕂) = ∏ θ ∈ rootsμ (p := p) w, (X - Polynomial.C (β θ)) := by
    have h1 := map_pi_eq_prod hε f hf gw hgw hmax pc hys yA hyA hpn hny hdeq
    rw [hPqdef, Polynomial.map_comp, qpPoly, Polynomial.map_map,
      ← IsScalarTower.algebraMap_eq, h1, Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun θ _ => ?_
    simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, sub_comp, X_comp, C_comp,
      hβdef, eq_ratCast, map_ratCast]
    rw [map_sub]
    ring
  have hPdisc : DiscPoly (Pq.map (algebraMap ℚ_[p] 𝕂)) := by
    rw [hPK]; exact prod_X_sub_C_disc _ _ hβ1
  set PZ := liftZP Pq (int_of_disc Pq hPdisc) with hPZdef
  have hPZ : PZ.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) :=
    isDistinguishedAt_liftZP Pq hPdisc
  have hm := isDistinguishedAt_pow hPZ k
  set SZ := liftZ (sheetExp xA Y₀ b) hS with hSZdef
  obtain ⟨q, r, hrdeg, hqr⟩ := exists_div_dist (PZ ^ k) hm SZ
  have hι : Function.Injective (algebraMap ℤ_[p] 𝕂) := by
    rw [IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] 𝕂]
    exact (algebraMap ℚ_[p] 𝕂).injective.comp (FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p])
  have hPKdeg : (Pq.map (algebraMap ℚ_[p] 𝕂)).natDegree = PZ.natDegree := by
    rw [← map_liftZP Pq (int_of_disc Pq hPdisc), Polynomial.map_map, ← IsScalarTower.algebraMap_eq,
      natDegree_map_eq_of_injective hι]
  -- the core: `(X − β_θ)ᵏ` divides `r` at every root
  have hdvd : ∀ θ ∈ rootsμ (p := p) w, (X - Polynomial.C (β θ)) ^ k ∣
      r.map (algebraMap ℤ_[p] 𝕂) := by
    intro θ hθ
    have hθμ := mem_rootsμ hθ
    set σ := sθ θ hθμ with hσdef
    have hμm : (CPolynomial.toPoly w.μ).Monic := monic_of_checkIrrQZ pc.μIrr
    set c₀ : 𝕂 := σ (ev w.μ w.c) with hc₀def
    have hc₀ : c₀ ≠ 0 := by
      intro h0
      have h1 : ev w.μ (w.c * w.cinv) = 1 := by rw [← ev_nred hμm, pc.c_unit, map_one]
      have h2 := congrArg σ h1
      rw [map_mul, map_mul, ← hc₀def, h0, zero_mul, map_one] at h2
      exact zero_ne_one h2
    set αθ : 𝕂 := σ (ev w.μ w.α) with hαθdef
    have hαβ : αθ = β θ + algebraMap ℚ 𝕂 xA := by
      rw [hβdef]; simp only [hαθdef, hσdef, sθ_ev]; ring
    set ε' := (lmap σ).comp ε with hε'def
    -- the specialized expansion of `a(x)`
    let shK : ℚ[X] → PowerSeries 𝕂 := fun a =>
      PowerSeries.rescale c₀ (((a.map (algebraMap ℚ 𝕂)).comp (X + Polynomial.C αθ) : 𝕂[X]) : PowerSeries 𝕂)
    have hεa : ∀ a : ℚ[X], ε' (algebraMap ℚ[X] (FF C) a) = HahnSeries.ofPowerSeries ℤ 𝕂 (shK a) := by
      intro a
      simp only [ε', RingHom.comp_apply]
      rw [eps_algebraMap hε, lmap_ofPS, map_rhoW w he σ αθ c₀ rfl rfl a]
    -- `y`: a power series `T` with `Tⁿ = f(αθ + c₀t)` and `T(0) = η`
    have hy0 : ((0 : ℤ) : WithTop ℤ) ≤ (ε' (yF C)).orderTop := spec_nonneg hvε σ (yOC C)
    set T := PowerSeries.mk fun n => (ε' (yF C)).coeff n with hTdef
    have hyT : ε' (yF C) = HahnSeries.ofPowerSeries ℤ 𝕂 T := eq_ofPS_of_nonneg _ hy0
    have hyn : yF C ^ C.n = algebraMap ℚ[X] (FF C) (CPolynomial.toPoly f) := by
      have h := aeval_yF_toPoly C
      rw [toPoly_of_superF C hf, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h
      exact h
    have hTn : T ^ C.n = shK (CPolynomial.toPoly f) := by
      have h := congrArg ε' hyn
      rw [map_pow, hyT, hεa, ← map_pow] at h
      exact HahnSeries.ofPowerSeries_injective h
    set η : 𝕂 := σ (ev w.μ (lget w.ys 0)) with hηdef
    have hT0 : PowerSeries.constantCoeff T = η := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hTdef, PowerSeries.coeff_mk]
      simp only [ε', RingHom.comp_apply]
      rw [lmap_coeff]
      have h1 := hε.2.1 0 hys
      simp only [Nat.cast_zero, RingEquiv.refl_apply] at h1
      rw [Nat.cast_zero, h1, ← ev_apply]
    -- `z`: its specialized expansion `Zθ` vanishes to order `k`
    set zOC : OC C := ∑ j, algebraMap ℚ[X] (OC C) (b j) * yOC C ^ (j : ℕ) with hzOCdef
    have hzOC : (zOC : FF C) = z := by
      rw [hz]
      simp only [zOC]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) (FF C)]
      rfl
    set Zθ : PowerSeries 𝕂 := ∑ j : Fin C.n, shK (b j) * T ^ (j : ℕ) with hZθdef
    have hεz : ε' z = HahnSeries.ofPowerSeries ℤ 𝕂 Zθ := by
      rw [hz, map_sum, hZθdef, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, hyT, ← IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) (FF C), hεa,
        map_mul, map_pow]
    have hzk : zOC ∈ v.asIdeal ^ k := by
      rw [← HeightOneSpectrum.intValuation_le_pow_iff_mem]
      have : Place.val C (.inl v) z = v.intValuation zOC := by
        show v.valuation (FF C) z = _
        rw [← hzOC]
        exact HeightOneSpectrum.valuation_of_algebraMap v zOC
      rwa [this] at hk
    have hZk : ∀ i < k, PowerSeries.coeff i Zθ = 0 := by
      have h := spec_ge_of_mem hvε σ zOC k hzk
      rw [hzOC] at h
      change (((k : ℕ) : ℤ) : WithTop ℤ) ≤ (ε' z).orderTop at h
      rwa [hεz, le_orderTop_ofPS_iff] at h
    -- the truncated ring `𝕂⟦t⟧⧸(tᵏ)` and the point `β_θ + c₀ t`
    set I : Ideal (PowerSeries 𝕂) := Ideal.span {(PowerSeries.X : PowerSeries 𝕂) ^ k} with hIdef
    set G : 𝕂[X] := Polynomial.C (β θ) + Polynomial.C c₀ * X with hGdef
    set a := Ideal.Quotient.mk I (G : PowerSeries 𝕂) with hadef
    have hPZK : PZ.map (algebraMap ℤ_[p] 𝕂) = Pq.map (algebraMap ℚ_[p] 𝕂) := by
      rw [IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] 𝕂, ← Polynomial.map_map, hPZdef, map_liftZP]
    have hXdvd : (X : 𝕂[X]) ∣ (PZ.map (algebraMap ℤ_[p] 𝕂)).comp G := by
      rw [hPZK, hPK, prod_comp]
      refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hθ)
      rw [sub_comp, X_comp, C_comp, hGdef]
      exact ⟨Polynomial.C c₀, by ring⟩
    have hmemI : ∀ F : PowerSeries 𝕂, (∀ i < k, PowerSeries.coeff i F = 0) → Ideal.Quotient.mk I F = 0 := by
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
    have hevP : ∀ (P : ℚ[X]) (hP : IntP ((P.map (algebraMap ℚ ℚ_[p])).comp
        (X + Polynomial.C ((xA : ℚ) : ℚ_[p])))),
        ev (liftZP _ hP : PowerSeries ℤ_[p]) = Ideal.Quotient.mk I (shK P) := by
      intro P hP
      rw [hevdef, evQ_coe, hadef, aeval_mk_coe]
      congr 1
      simp only [shK]
      rw [rescale_coe]
      congr 1
      rw [IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] 𝕂, ← Polynomial.map_map, map_liftZP,
        Polynomial.map_comp, Polynomial.map_map, ← IsScalarTower.algebraMap_eq, comp_assoc,
        comp_assoc, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, add_comp, X_comp, C_comp,
        add_comp, X_comp, C_comp, hGdef, hαβ]
      have hxA : algebraMap ℚ_[p] 𝕂 ((xA : ℚ) : ℚ_[p]) = algebraMap ℚ 𝕂 xA := by
        rw [← eq_ratCast (algebraMap ℚ ℚ_[p]), ← IsScalarTower.algebraMap_apply]
      rw [hxA]
      congr 1
      simp only [map_add]
      ring
    -- `Y₀` and `Y₀ⁿ = f(x_A + s)`, lifted to `ℤ_p`
    have hFint : IntP (((CPolynomial.toPoly f).map (algebraMap ℚ ℚ_[p])).comp
        (X + Polynomial.C ((xA : ℚ) : ℚ_[p]))) := intP_shift _ (norm_coeff_map_le f hfi) _ hx
    set YZ := liftZ Y₀ hY₀ with hYZdef
    have hYZn : YZ ^ C.n = (liftZP _ hFint : PowerSeries ℤ_[p]) := by
      apply map_ι_injective
      rw [map_pow, hYZdef, map_liftZ, hY, ← Polynomial.polynomial_map_coe, map_liftZP]
      rfl
    -- the constant coefficient on `𝕂⟦t⟧⧸(tᵏ)`, as an algebra hom
    let resTA : (PowerSeries 𝕂 ⧸ I) →ₐ[ℤ_[p]] 𝕂 :=
      { resT k hk1 with
        commutes' := fun r => by
          rw [← Ideal.Quotient.mk_algebraMap]
          show resT k hk1 (Ideal.Quotient.mk I (algebraMap ℤ_[p] (PowerSeries 𝕂) r)) = _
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
      rw [card_rootsμ]
      have := Nat.mul_le_mul hk1 hμdeg
      omega
    have hv₀ : resTA (ev YZ) = Risch.JacK.evAt (PZ ^ k) hm (β θ) hβroot YZ := by
      rw [hevdef, evQ_comp]
      have : ∀ (β' : 𝕂) (h' : aeval β' (PZ ^ k) = 0), β' = β θ →
          evQ (PZ ^ k) hm β' h' YZ = Risch.JacK.evAt (PZ ^ k) hm (β θ) hβroot YZ := by
        rintro _ _ rfl; rfl
      exact this _ _ hresa
    obtain ⟨hv1, hvrd⟩ := Risch.JacK.evAt_integral hm hβroot (hβ1 θ hθ) hdegm YZ
    have hYZ0 : algebraMap ℤ_[p] 𝕂 (PowerSeries.constantCoeff YZ) = algebraMap ℚ 𝕂 yA := by
      rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] 𝕂, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        ← PowerSeries.coeff_map, hYZdef, map_liftZ, PowerSeries.coeff_zero_eq_constantCoeff_apply, hY0,
        ← eq_ratCast (algebraMap ℚ ℚ_[p]), ← IsScalarTower.algebraMap_apply]
    have hyA1 : ‖algebraMap ℚ 𝕂 yA‖ = 1 := norm_eq_one_of_pUnit _ hyA
    rw [hYZ0, Risch.JacK.rd_eq_iff hv1 hyA1.le, ← hv₀] at hvrd
    -- `η` is close to `y_A`
    have hηy : ‖η - algebraMap ℚ 𝕂 yA‖ < 1 := by
      have := norm_lt_one_of_nilP _ _ hny θ hθμ
      rwa [CPolynomial.toPoly_sub, map_sub, pC, CPolynomial.C_toPoly, aeval_C, ← sθ_ev θ hθμ] at this
    have hη1 : ‖η‖ = 1 := by
      rw [← hyA1]; exact Risch.JacK.norm_eq_of_sub_lt (by rw [hyA1]; exact hηy)
    -- both are `n`-th roots of `f(αθ)`
    have hηn : η ^ C.n = aeval αθ (CPolynomial.toPoly f) := by
      have := congrArg σ (ev_ys_pow hε f hf pc.e_pos hys)
      rwa [map_pow, lift_ev2] at this
    have hevF : ev (liftZP _ hFint : PowerSeries ℤ_[p]) = Ideal.Quotient.mk I (shK (CPolynomial.toPoly f)) :=
      hevP _ hFint
    have hv₀n : (resTA (ev YZ)) ^ C.n = aeval αθ (CPolynomial.toPoly f) := by
      rw [← map_pow, ← map_pow, hYZn, hevF, hresTA]
      simp only [shK]
      rw [rescale_coe, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
        coeff_zero_eq_eval_zero, eval_comp, eval_comp, eval_mul, eval_C, eval_X, mul_zero, eval_add,
        eval_X, eval_C, zero_add, eval_map, ← aeval_def]
    have hηv : η = resTA (ev YZ) := by
      refine eq_of_pow_eq_of_norm_sub_lt C.n hpn η _ (by rw [hηn, hv₀n]) hη1 ?_
      rw [← dist_eq_norm]
      refine lt_of_le_of_lt (dist_triangle_max _ (algebraMap ℚ 𝕂 yA) _) (max_lt ?_ ?_)
      · rw [dist_eq_norm]; exact hηy
      · rw [dist_comm, dist_eq_norm]; exact hvrd
    -- so `ev Y₀ = T` in `𝕂⟦t⟧⧸(tᵏ)`
    have hn𝕂 : ((C.n : ℕ) : 𝕂) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hpn; exact zero_ne_one hpn
    have hevY : ev YZ = Ideal.Quotient.mk I T := by
      refine eq_of_pow_eq_trunc k hk1 C.n hn𝕂 _ _ ?_ ?_ ?_
      · rw [← map_pow, hYZn, hevF, ← hTn, map_pow]
      · show resTA (ev YZ) = resT k hk1 (Ideal.Quotient.mk I T)
        rw [resT_mk, hT0, ← hηv]
      · show resTA (ev YZ) ≠ 0
        rw [← hηv]; intro h0; rw [h0, norm_zero] at hη1; exact zero_ne_one hη1
    -- `ev` of the sheet expansion is `Zθ`, which vanishes mod `tᵏ`
    have hbint : ∀ j : Fin C.n, IntP (((b j).map (algebraMap ℚ ℚ_[p])).comp
        (X + Polynomial.C ((xA : ℚ) : ℚ_[p]))) := fun j =>
      intP_shift _ (fun i => by rw [coeff_map, eq_ratCast]; exact norm_rat_le_one_of_pInt _ (hb j i)) _ hx
    have hSZsum : SZ = ∑ j : Fin C.n, (liftZP _ (hbint j) : PowerSeries ℤ_[p]) * YZ ^ (j : ℕ) := by
      apply map_ι_injective
      rw [hSZdef, map_liftZ, map_sum, sheetExp]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, ← Polynomial.polynomial_map_coe, map_liftZP, hYZdef, map_liftZ]
    have hevS : ev SZ = 0 := by
      rw [hSZsum, map_sum]
      have : ∑ j : Fin C.n, ev ((liftZP _ (hbint j) : PowerSeries ℤ_[p]) * YZ ^ (j : ℕ)) =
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
    have hall : (Pq.map (algebraMap ℚ_[p] 𝕂)) ^ k ∣ r.map (algebraMap ℤ_[p] 𝕂) := by
      rw [hPK, ← Finset.prod_pow]
      refine Finset.prod_dvd_of_coprime (fun θ hθ θ' hθ' hne => ?_) hdvd
      exact (isCoprime_X_sub_C_of_isUnit_sub
        (sub_ne_zero_of_ne fun h => hne (hβinj hθ hθ' h)).isUnit).pow
    by_contra hr0
    have hr0' : r.map (algebraMap ℤ_[p] 𝕂) ≠ 0 := (Polynomial.map_ne_zero_iff hι).2 hr0
    have h1 := natDegree_le_of_dvd hall hr0'
    rw [natDegree_pow, hPKdeg, natDegree_map_eq_of_injective hι] at h1
    have h2 : r.degree < (PZ ^ k).natDegree := hrdeg
    rw [natDegree_pow] at h2
    have h3 : r.natDegree < k * PZ.natDegree := by
      rw [Polynomial.degree_eq_natDegree hr0] at h2; exact_mod_cast h2
    omega
  -- conclude
  refine ⟨PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) q, intPS_map q, ?_⟩
  have h := congrArg (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p])) hqr
  rw [hSZdef, map_liftZ, hr, Polynomial.coe_zero, add_zero, map_mul, Polynomial.coe_pow, map_pow,
    ← Polynomial.polynomial_map_coe, hPZdef, map_liftZP] at h
  rw [h]
  rfl

theorem div_on_sheet0 (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ)
    (hf : superF C = some f) (gw : GoodW) (hp : goodRed5 p C.n f gw = true)
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hsupp : checkSupp C B mc Bi mci s = true)
    (v : HeightOneSpectrum (OC C)) (fw : FibreW) (hfw : fw ∈ s.fins) (w : PlaceW) (hwf : w ∈ fw.places)
    (hw : PlaceIs C w v.asIdeal) (xA yA : ℚ) (hyA : pUnit p yA = true)
    (hdisc : inDisc p xA yA w = true)
    (Y₀ : PowerSeries ℚ_[p]) (hY : Y₀ ^ C.n = shiftQp p f xA)
    (hY0 : PowerSeries.constantCoeff Y₀ = (yA : ℚ_[p]))
    (b : Fin C.n → Polynomial ℚ) (hb : ∀ j i, pInt p ((b j).coeff i) = true)
    (z : FF C) (hz : InR C z b) (k : ℕ) (hk : Place.val C (.inl v) z ≤ WithZero.exp (-(k : ℤ))) :
    ∃ q : PowerSeries ℚ_[p], IntPS q ∧
      sheetExp xA Y₀ b = (PowerSeries.C ((fw.π.coeff fw.π.natDegree : ℚ_[p])⁻¹) * shiftQp p fw.π xA) ^
        (k * (w.μ.natDegree / fw.π.natDegree)) * q := by
  classical
  exact div_on_sheet0_of (p := p) (hsupp := checkSupp_facts _ hsupp) (C := C) (f := f) (hf := hf) (gw := gw) (hp := hp) (B := B) (mc := mc) (Bi := Bi) (mci := mci) (s := s) (v := v) (fw := fw) (hfw := hfw) (w := w) (hwf := hwf) (hw := hw) (xA := xA) (yA := yA) (hyA := hyA) (hdisc := hdisc) (Y₀ := Y₀) (hY := hY) (hY0 := hY0) (b := b) (hb := hb) (z := z) (hz := hz) (k := k) (hk := hk)

end Internal

end Risch.G5
