import Risch.G5.K.WAssembly

/-!
# ADR 0060 stage S4: G5's support extension and disc place producer without the unused `gcd` hypothesis

`exists_placeW_disc_of_ofK3` and `witnessExt_holds_Fσ3` are milestone 2's `exists_placeW_disc_of_ofK`
(`Risch/G5/K/PlaceWitDisc.lean`) and `witnessExt_holds_Fσ` (`Risch/G5/K/WAssembly.lean`), copied verbatim
except that their `hgcd : Nat.gcd C.n f.natDegree = 1` binder is dropped: neither proof reads it (`have _ := hgcd`;
a binder only). Copied rather than edited, so milestone 2's texts are unchanged. Used by the K1 TD-S texts
(`torsion_iff_red_*3`), whose curves need not have `gcd = 1`.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K
open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open Polynomial Risch.GC CompPoly IsDedekindDomain Valued

section Disc

set_option synthInstance.maxHeartbeats 200000 in
/-- **G-S4 (W4; ADR 0038 amendment G) over `K`**, at a good service prime `R` realized by `σ₀`, with the
certificate system's completeness on monic irreducibles as `hZ`. A place all of whose points reduce to
`Ā` has a checked unramified witness passing `inDiscK`, at any precision; rational at `(x_A, y_A)` when the
place carries that point. -/
theorem exists_placeW_disc_of_ofK3 (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]}
    (hR : R.Realizes σ₀) (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
    (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1) {B : OrderBasis K} {mc : MaxCert K}
    (hB : BasisFacts C B mc) (hspan : B.span C = (integralClosure (Polynomial K) (FF C)).toSubmodule)
    (hp5 : goodRed5K R C.n f gw = true)
    (xA yA : K) (hA : yA ^ C.n = (CPolynomial.toPoly f).eval xA) (hx : pIntK R xA = true)
    (hy : pUnitK R yA = true) (v : HeightOneSpectrum (OC C))
    (hV : ∀ P, OverPlσ (embσ σ₀) C f (.inl v) P → G5.redPt P = ptBarσ σ₀ xA yA)
    (π : Poly K) (hπm : (CPolynomial.toPoly π).Monic) (hπ : Irreducible (CPolynomial.toPoly π))
    (hv : v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}))
    (hZ : ∀ m : Poly K, (CPolynomial.toPoly m).Monic → Irreducible (CPolynomial.toPoly m) →
      ∃ c : W, S.check m c = true)
    (N₀ : ℕ) :
    ∃ w : PlaceWK K W, checkPlaceK S C B π w = true ∧ PlaceIs C w v.asIdeal ∧ w.e = 1 ∧
      N₀ ≤ w.ys.length ∧ inDiscK R xA yA w = true ∧
      (OverPlσ (embσ σ₀) C f (.inl v) (some (embσ σ₀ xA, embσ σ₀ yA)) →
        w.μ.natDegree = 1 ∧ ratPtK w = (xA, yA)) := by
  classical
  set σ : K →+* PadicAlgCl R.p := embσ σ₀ with hσ
  have : Fact (Irreducible (CPolynomial.toPoly π)) := ⟨hπ⟩
  have hn : 2 ≤ C.n := two_le_n_of_superFK hf
  obtain ⟨hmod, hfP, -, -, -, -⟩ := goodRed5_unpackK R hp5
  have hpr : R.p.Prime := Fact.out
  have hpn0 : ¬ R.p ∣ C.n := by
    intro hd
    have hle := Nat.le_of_dvd (by omega) hd
    rcases Nat.lt_or_ge R.p C.n with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hmod; exact hpr.one_lt.ne' hmod
    · have : R.p = C.n := le_antisymm hle hge
      rw [this, Nat.mod_self] at hmod; exact absurd hmod (by omega)
  have hpn : ‖((C.n : ℕ) : PadicAlgCl R.p)‖ = 1 := by
    rw [show ((C.n : ℕ) : PadicAlgCl R.p) = algebraMap ℚ_[R.p] (PadicAlgCl R.p) (C.n : ℚ_[R.p]) by simp,
      G5.norm_algebraMap_Qp]
    have h1 := Padic.norm_int_le_one (p := R.p) (C.n : ℤ)
    have h2 : ¬ ‖((C.n : ℤ) : ℚ_[R.p])‖ < 1 := by
      rw [Padic.norm_intCast_lt_one_iff]; exact_mod_cast hpn0
    push_cast at h1 h2
    exact le_antisymm h1 (not_lt.1 h2)
  have hfi : ∀ i, ‖σ₀ (f.coeff i)‖ ≤ 1 := fun i => by
    by_cases hi : i ≤ f.natDegree
    · simp only [polyIntK, List.all_eq_true, List.mem_range] at hfP
      exact (hR.isInt_iff _).1 (hfP i (by omega))
    · rw [CPolynomial.coeff_toPoly, coeff_eq_zero_of_natDegree_lt (by rw [← CPolynomial.natDegree_toPoly]; omega),
        map_zero, norm_zero]
      exact zero_le_one
  have hx' : ‖σ₀ xA‖ ≤ 1 := (hR.isInt_iff _).1 hx
  have hy' : ‖σ₀ yA‖ = 1 := by have := norm_eq_one_of_pUnitσ R hR yA hy; rwa [norm_embσ] at this
  have hxA1 : ‖σ xA‖ ≤ 1 := by rw [hσ, norm_embσ]; exact hx'
  have hyA1 : ‖σ yA‖ = 1 := by rw [hσ, norm_embσ]; exact hy'
  have hV' : ∀ P, OverPlσ ((algebraMap ℚ_[R.p] (PadicAlgCl R.p)).comp σ₀) C f (.inl v) P →
      G5.redPt P = some (Risch.JacK.rd (algebraMap ℚ_[R.p] (PadicAlgCl R.p) (σ₀ xA)),
        Risch.JacK.rd (algebraMap ℚ_[R.p] (PadicAlgCl R.p) (σ₀ yA))) := hV
  -- the residue map onto `K[z]/(π)`, `x ↦ z`, `K`-linear (K0-H15, amended)
  obtain ⟨φ, hφs, hker, hφx, hφK⟩ :=
    exists_resMap_piK σ₀ C hf gw hgw hfi hpn xA yA hx' hy' v hV' π hπm hπ hv
  have hπv : algebraMap K[X] (OC C) (CPolynomial.toPoly π) ∈ v.asIdeal := by
    have h := (Ideal.liesOver_iff _ _).1 hv
    have : CPolynomial.toPoly π ∈ Ideal.under K[X] v.asIdeal := by
      rw [← h]; exact Ideal.subset_span rfl
    exact this
  -- the embeddings over `σ` at the roots of `π`
  set Rt := rootsKσ σ (CPolynomial.toPoly π) with hRt
  let τ : ∀ ξ : PadicAlgCl R.p, (CPolynomial.toPoly π).eval₂ σ ξ = 0 → Kμ π →+* PadicAlgCl R.p :=
    fun ξ hξ => AdjoinRoot.lift σ ξ hξ
  have hτx : ∀ ξ (hξ : (CPolynomial.toPoly π).eval₂ σ ξ = 0) (a : K[X]),
      (τ ξ hξ).comp φ (algebraMap K[X] (OC C) a) = a.eval₂ σ ξ := by
    intro ξ hξ a
    have : ((τ ξ hξ).comp φ).comp (algebraMap K[X] (OC C)) = Polynomial.eval₂RingHom σ ξ :=
      Polynomial.ringHom_ext (fun q => by simp [τ, hφK]) (by simp [τ, hφx])
    exact RingHom.congr_fun this a
  have hτker : ∀ ξ (hξ : (CPolynomial.toPoly π).eval₂ σ ξ = 0),
      RingHom.ker ((τ ξ hξ).comp φ) = v.asIdeal := fun ξ hξ => by
    rw [RingHom.ker_comp_of_injective _ (τ ξ hξ).injective, hker]
  have hτev : ∀ ξ (hξ : (CPolynomial.toPoly π).eval₂ σ ξ = 0) (a : Poly K),
      τ ξ hξ (Risch.GC.K.ev π a) = (CPolynomial.toPoly a).eval₂ σ ξ := fun ξ hξ a => by
    rw [Risch.GC.K.ev_apply, AdjoinRoot.lift_mk]
  have hclose := fun ξ (hξ : (CPolynomial.toPoly π).eval₂ σ ξ = 0) =>
    close_of_homK σ₀ C hf gw hgw hfi xA yA hx' hy' v hV' _ (hτker ξ hξ) ξ (hτx ξ hξ)
  have hRne : Rt.Nonempty := by
    rw [← Finset.card_pos, hRt, card_rootsKσ σ hπ]; exact hπ.natDegree_pos
  have hy0 : φ (yOC C) ≠ 0 := by
    obtain ⟨ξ0, hξ0⟩ := hRne
    have hξ0' := (mem_rootsKσ σ hπ.ne_zero).1 hξ0
    obtain ⟨-, -, -, h1, -⟩ := hclose ξ0 hξ0'
    intro h0
    rw [RingHom.comp_apply, h0, map_zero, norm_zero] at h1
    exact zero_ne_one h1
  -- the witness (K0-H6)
  obtain ⟨cπ, hcπ⟩ := hZ π hπm hπ
  have hlc : π.leadingCoeff = 1 := by rw [CPolynomial.leadingCoeff_toPoly]; exact hπm
  set g0 : Poly K := Risch.GC.K.liftK π (φ (yOC C)) with hg0
  have hg0e : Risch.GC.K.ev π g0 = φ (yOC C) := Risch.GC.K.ev_liftK π _
  have hπφ : φ (algebraMap K[X] (OC C) (CPolynomial.toPoly π)) = 0 := by
    rw [← RingHom.mem_ker, hker]; exact hπv
  have hpX : φ (algebraMap K[X] (OC C) X) = Risch.GC.K.ev π pXK := by
    rw [hφx, Risch.GC.K.ev_apply, pXK, CPolynomial.X_toPoly, AdjoinRoot.mk_X]
  obtain ⟨w, hw, hP, he, hN, hwμ, hwα, hwy⟩ := exists_checked_of_resMapK hf gw hgw hB hspan π cπ hcπ hlc
    π cπ hcπ hlc φ hφs hφK hπφ pXK g0 hpX hg0e.symm (by rw [hg0e]; exact hy0) N₀
  -- the reading over `𝕂`: `π = ∏ (X − ξ)`, every `ξ` near `x_A`
  set Pm : (PadicAlgCl R.p)[X] := (CPolynomial.toPoly π).map σ with hPm
  have hPmm : Pm.Monic := hπm.map _
  set d := (CPolynomial.toPoly π).natDegree with hd
  have hRcard : Rt.card = d := card_rootsKσ σ hπ
  have hRprop : ∀ ξ ∈ Rt, ‖ξ‖ ≤ 1 ∧ ‖ξ - σ xA‖ < 1 := fun ξ h => by
    obtain ⟨a, b, -⟩ := hclose ξ ((mem_rootsKσ σ hπ.ne_zero).1 h)
    exact ⟨a, b⟩
  have hPmprod : Pm = ∏ ξ ∈ Rt, (X - Polynomial.C ξ) := by
    have hsep := (hπ.separable).map (f := σ)
    have hroots : Pm.roots.card = Pm.natDegree := (IsAlgClosed.splits Pm).natDegree_eq_card_roots.symm
    conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hPmm hroots]
    rw [Finset.prod_eq_multiset_prod, hRt, rootsKσ, Multiset.toFinset_val,
      Multiset.dedup_eq_self.2 (nodup_roots hsep)]
  have hPmint : Pm ∈ G5.intSR (p := R.p) :=
    hPmprod ▸ G5.prod_X_sub_C_mem_intSR Rt fun ξ h => (hRprop ξ h).1
  set U : (PadicAlgCl R.p)[X] := X - Polynomial.C (σ xA) with hU
  have hUm : U ∈ G5.intSR (p := R.p) := Subring.sub_mem _ G5.X_mem_intSR (G5.C_mem_intSR hxA1)
  have hS0 : G5.SmallP (U ^ d - Pm) := by
    rw [← hRcard, hPmprod]
    exact G5.small_pow_sub_prod _ hxA1 Rt fun ξ h => (hRprop ξ h).2
  -- `x − x_A`
  have hnilx : nilPK R π (pXK - pCK xA) = true := by
    have hmapx : (CPolynomial.toPoly (pXK - pCK xA)).map σ = U := by
      rw [CPolynomial.toPoly_sub, pXK, CPolynomial.X_toPoly, pCK, CPolynomial.C_toPoly,
        Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    obtain ⟨h1, h2⟩ := G5.nil_of_congr d hPmint hPmm hUm hS0 (Subring.one_mem _) G5.smallP_zero
      (c := U) (by rw [mul_one, add_zero, sub_self]; exact dvd_zero _)
    refine nilP_of_mapσ R hR π _ hπm hPmint ?_ ?_
    · rw [hmapx]; exact h1
    · rw [hmapx]; exact h2
  -- `y − y_A`: the truncated branch approximates `ȳ` at every root
  have hnily : nilPK R π (g0 - pCK yA) = true := by
    obtain ⟨ξm, hξm, hmax⟩ := Finset.exists_max_image Rt (fun ξ => ‖ξ - σ xA‖) hRne
    set ρ := ‖ξm - σ xA‖ with hρdef
    have hρ : ρ < 1 := (hRprop ξm hξm).2
    have hL := G5.lagC_nonneg (p := R.p) Rt
    obtain ⟨Kc, hK⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (G5.lagC Rt + 1) by positivity) hρ
    have hKl : ρ ^ Kc * G5.lagC Rt < 1 := by
      have hρK : 0 ≤ ρ ^ Kc := pow_nonneg (norm_nonneg _) _
      calc ρ ^ Kc * G5.lagC Rt ≤ ρ ^ Kc * (G5.lagC Rt + 1) := by nlinarith
        _ < 1 / (G5.lagC Rt + 1) * (G5.lagC Rt + 1) := mul_lt_mul_of_pos_right hK (by linarith)
        _ = 1 := by field_simp
    obtain ⟨G, H, Q, hGm, hHm, hQm, hGQ, hGH⟩ :=
      exists_branch_approxσ σ₀ f hfi C.n (by omega) hpn0 xA yA hx' hy' hA Kc
    set sP := (G.map σ).comp U with hs
    set h := (Q.map σ).comp U with hh
    have hhm : h ∈ G5.intSR (p := R.p) := G5.comp_mem_intSR hQm hUm
    have hsU : sP = Polynomial.C (σ yA) + U * h := by
      rw [hs, hh, hGQ, Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X,
        add_comp, C_comp, mul_comp, X_comp]
    set gh := (CPolynomial.toPoly g0).map σ with hgh
    set r := (gh - sP) %ₘ Pm with hr
    have hmapy : (CPolynomial.toPoly (g0 - pCK yA)).map σ = gh - Polynomial.C (σ yA) := by
      rw [CPolynomial.toPoly_sub, pCK, CPolynomial.C_toPoly, Polynomial.map_sub, Polynomial.map_C]
    have hc : Pm ∣ (gh - Polynomial.C (σ yA)) - (U * h + r) := by
      have := modByMonic_add_div (gh - sP) Pm
      have e : (gh - Polynomial.C (σ yA)) - (U * h + r) = Pm * ((gh - sP) /ₘ Pm) := by
        rw [hr]; linear_combination -this + hsU
      rw [e]; exact dvd_mul_right _ _
    have hrs : G5.SmallP r := by
      intro k
      have hdeg : r.degree < Rt.card := by
        rw [hRcard, hr]
        have := degree_modByMonic_lt (gh - sP) hPmm
        rwa [degree_eq_natDegree hPmm.ne_zero, hPm, natDegree_map] at this
      refine lt_of_le_of_lt (G5.norm_coeff_le_of_eval Rt (fun ξ h => (hRprop ξ h).1) hdeg
        (ε := ρ ^ Kc) ?_ k) hKl
      intro ξ hξ
      have hξ' := (mem_rootsKσ σ hπ.ne_zero).1 hξ
      obtain ⟨hξ1, hξx, hηy, hη1, hηpow, -⟩ := hclose ξ hξ'
      set η := (τ ξ hξ').comp φ (yOC C) with hη
      set t := ξ - σ xA with ht
      have hPmξ : Pm.eval ξ = 0 := by rw [hPm, eval_map]; exact hξ'
      have hgη : gh.eval ξ = η := by
        rw [hη, RingHom.comp_apply, ← hg0e, hτev ξ hξ', hgh, eval_map]
      have hsξ : sP.eval ξ = (G.map σ).eval t := by
        rw [hs, eval_comp, hU, eval_sub, eval_X, eval_C]
      have ht1 : ‖t‖ < 1 := hξx
      have htρ : ‖t‖ ≤ ρ := hmax ξ hξ
      have hGt : (G.map σ).eval t - σ yA = t * (Q.map σ).eval t := by
        rw [hGQ, Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X, eval_add,
          eval_C, eval_mul, eval_X]; ring
      have hQt : ‖(Q.map σ).eval t‖ ≤ 1 := Risch.JacK.norm_eval_le_one hQm ht1.le
      have hHt : ‖(H.map σ).eval t‖ ≤ 1 := Risch.JacK.norm_eval_le_one hHm ht1.le
      have hGy : ‖(G.map σ).eval t - σ yA‖ < 1 := by
        rw [hGt, norm_mul]
        calc ‖t‖ * ‖(Q.map σ).eval t‖ ≤ ‖t‖ * 1 := mul_le_mul_of_nonneg_left hQt (norm_nonneg _)
          _ < 1 := by rw [mul_one]; exact ht1
      have hclose2 : ‖η - (G.map σ).eval t‖ < 1 := by
        have : η - (G.map σ).eval t = (η - σ yA) + -((G.map σ).eval t - σ yA) := by ring
        rw [this]
        refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hηy ?_)
        rw [norm_neg]; exact hGy
      have hkey := G5.norm_sub_le_pow_sub C.n hpn η _ hη1 hclose2
      have hGn : ((G.map σ).eval t) ^ C.n =
          (CPolynomial.toPoly f).eval₂ σ ξ + t ^ Kc * (H.map σ).eval t := by
        have := congrArg (fun P : K[X] => (P.map σ).eval t) hGH
        simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_comp,
          Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, eval_sub, eval_pow, eval_mul,
          eval_comp, eval_add, eval_X, eval_C] at this
        rw [ht, sub_add_cancel] at this
        rw [← eval_map]
        linear_combination this
      rw [eval_modByMonic_of_rootK hPmξ, eval_sub, hgη, hsξ]
      refine hkey.trans ?_
      rw [hηpow, show (algebraMap ℚ_[R.p] (PadicAlgCl R.p)).comp σ₀ = σ from rfl, hGn, sub_add_cancel_left,
        norm_neg, norm_mul, norm_pow]
      calc ‖t‖ ^ Kc * ‖(H.map σ).eval t‖ ≤ ‖t‖ ^ Kc * 1 :=
            mul_le_mul_of_nonneg_left hHt (pow_nonneg (norm_nonneg _) _)
        _ ≤ ρ ^ Kc := by rw [mul_one]; exact pow_le_pow_left₀ (norm_nonneg _) htρ Kc
    obtain ⟨h1, h2⟩ := G5.nil_of_congr d hPmint hPmm hUm hS0 hhm hrs hc
    refine nilP_of_mapσ R hR π _ hπm hPmint ?_ ?_
    · rw [hmapy]; exact h1
    · rw [hmapy]; exact h2
  refine ⟨w, hw, hker ▸ hP, he, hN, ?_, ?_⟩
  · have hny : nred π (lget w.ys 0 - pCK yA) = nred π (g0 - pCK yA) :=
      nred_eq_of_evK hπm (by rw [map_sub, map_sub, hwy])
    simp only [inDiscK, Bool.and_eq_true, beq_iff_eq]
    rw [hwμ, hwα, nilP_congrK R π hny]
    exact ⟨⟨he, hnilx⟩, hnily⟩
  · -- `A`'s place: `π = x − x_A`, and its only point is `(x_A, y_A)`
    intro hA'
    have hv₀ := overPl_inl_eqσ C hf gw hgw σ v (σ xA) (σ yA) hA'
    have hxv : algebraMap K[X] (OC C) (X - Polynomial.C xA) ∈ v.asIdeal := by
      rw [hv₀, mem_evIdealσ, coOC_polyK, evKσ_polyB σ (by omega)]
      simp [toKKσ]
    have hdvd : CPolynomial.toPoly π ∣ X - Polynomial.C xA := by
      have h := (Ideal.liesOver_iff _ _).1 hv
      have : X - Polynomial.C xA ∈ Ideal.under K[X] v.asIdeal := hxv
      rw [← h, Ideal.mem_span_singleton] at this
      exact this
    have hπeq : CPolynomial.toPoly π = X - Polynomial.C xA :=
      (eq_of_monic_of_dvd_of_natDegree_le hπm (monic_X_sub_C xA) hdvd (by
        rw [natDegree_X_sub_C]; exact hπ.natDegree_pos)).symm
    have hξA : (CPolynomial.toPoly π).eval₂ σ (σ xA) = 0 := by
      rw [hπeq]; simp
    obtain ⟨-, -, -, -, -, hover⟩ := hclose (σ xA) hξA
    have hη := overPl_rat_eqσ C hf gw hgw σ v xA yA hA' _ hover
    simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hη
    rw [RingHom.comp_apply, ← hg0e, ← hwy, hτev _ hξA, Polynomial.eval₂_at_apply] at hη
    have hy'' := σ.injective hη
    have hr : -(w.μ.coeff 0) / w.μ.coeff 1 = xA := by
      rw [hwμ, CPolynomial.coeff_toPoly, CPolynomial.coeff_toPoly, hπeq]; simp
    refine ⟨by rw [hwμ, CPolynomial.natDegree_toPoly, hπeq, natDegree_X_sub_C], ?_⟩
    simp only [ratPtK]
    rw [hr, CPolynomial.eval_toPoly, CPolynomial.eval_toPoly, hwα, pXK, CPolynomial.X_toPoly, eval_X,
      hy'']


end Disc

section Assembly

theorem witnessExt_holds_Fσ3 (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
    (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1) (B : OrderBasis K) (mc : MaxCert K)
    (Bi : OrderBasis K) (mci : MaxCert K)
    (xA yA : K) (hyA : yA ≠ 0) (hA : yA ^ C.n = (CPolynomial.toPoly f).eval xA)
    (hS2 : BasisFacts C B mc → B.span C = (integralClosure (Polynomial K) (FF C)).toSubmodule → ∀ (π : Poly K), (CPolynomial.toPoly π).Monic → Irreducible (CPolynomial.toPoly π) →
      IsCoprime (CPolynomial.toPoly π) (CPolynomial.toPoly f) →
      ∀ (v : HeightOneSpectrum (Risch.GC.K.OC C)), v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}) →
      ∀ (N₀ : ℕ),
      ∃ w : PlaceWK K W, checkPlaceK S C B π w = true ∧ PlaceIs C w v.asIdeal ∧ w.e = 1 ∧ N₀ ≤ w.ys.length)
    (hS4 : BasisFacts C B mc → B.span C = (integralClosure (Polynomial K) (FF C)).toSubmodule →
      ∀ (R : DegOnePrime K) [Fact R.p.Prime] (σ₀ : K →+* ℚ_[R.p]), R.Realizes σ₀ →
      ∀ (gw' : GoodWK K), goodRed5K R C.n f gw' = true → ∀ (xA yA : K),
      yA ^ C.n = (CPolynomial.toPoly f).eval xA → pIntK R xA = true → pUnitK R yA = true →
      ∀ (v : HeightOneSpectrum (Risch.GC.K.OC C)),
      (∀ P, OverPlσ (embσ σ₀) C f (.inl v) P → G5.redPt P = ptBarσ σ₀ xA yA) →
      ∀ (π : Poly K), (CPolynomial.toPoly π).Monic → Irreducible (CPolynomial.toPoly π) →
      v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}) → ∀ (N₀ : ℕ),
      ∃ w : PlaceWK K W, checkPlaceK S C B π w = true ∧ PlaceIs C w v.asIdeal ∧ w.e = 1 ∧
        N₀ ≤ w.ys.length ∧ inDiscK R xA yA w = true ∧
        (OverPlσ (embσ σ₀) C f (.inl v) (some (embσ σ₀ xA, embσ σ₀ yA)) →
          w.μ.natDegree = 1 ∧ ratPtK w = (xA, yA))) :
    ∀ (R : DegOnePrime K) [Fact R.p.Prime] (σ₀ : K →+* ℚ_[R.p]), R.Realizes σ₀ →
      ∀ gw' : GoodWK K, goodRed5K R C.n f gw' = true →
      pIntK R xA = true → pUnitK R yA = true →
      WitnessExtFσ S R σ₀ C f B mc Bi mci xA yA := by
  classical
  intro R _ σ₀ hR gw' hgood hxA hyA' s hs V hV
  obtain ⟨hB, hspan, hBi, hfins, hinf, hinfπ, hnd⟩ := (suppFacts_iff (S := S) C B mc Bi mci s).1 hs
  have hmax := hB
  -- G-S4's witnesses, as a function
  have h4 : ∀ (π : Poly K) (v : HeightOneSpectrum (Risch.GC.K.OC C)), ∃ w : PlaceWK K W,
      (CPolynomial.toPoly π).Monic → Irreducible (CPolynomial.toPoly π) →
      v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}) → v ∈ V →
      checkPlaceK S C B π w = true ∧ PlaceIs C w v.asIdeal ∧ w.e = 1 ∧ inDiscK R xA yA w = true ∧
      (OverPlσ (embσ σ₀) C f (.inl v) (some (embσ σ₀ xA, embσ σ₀ yA)) →
        w.μ.natDegree = 1 ∧ ratPtK w = (xA, yA)) := by
    intro π v
    by_cases h : (CPolynomial.toPoly π).Monic ∧ Irreducible (CPolynomial.toPoly π) ∧
        v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}) ∧ v ∈ V
    · obtain ⟨w, h1, h2, h3, -, h5, h6⟩ :=
        hS4 hB hspan R σ₀ hR gw' hgood xA yA hA hxA hyA' v (hV v h.2.2.2) π h.1 h.2.1 h.2.2.1 0
      exact ⟨w, fun _ _ _ _ => ⟨h1, h2, h3, h5, h6⟩⟩
    · exact ⟨default, fun a b c d => absurd ⟨a, b, c, d⟩ h⟩
  choose W4 hW4 using h4
  -- G-S2's witnesses, as a function
  have h2 : ∀ (π : Poly K) (v : HeightOneSpectrum (Risch.GC.K.OC C)), ∃ w : PlaceWK K W,
      (CPolynomial.toPoly π).Monic → Irreducible (CPolynomial.toPoly π) →
      IsCoprime (CPolynomial.toPoly π) (CPolynomial.toPoly f) →
      v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}) →
      checkPlaceK S C B π w = true ∧ PlaceIs C w v.asIdeal := by
    intro π v
    by_cases h : (CPolynomial.toPoly π).Monic ∧ Irreducible (CPolynomial.toPoly π) ∧
        IsCoprime (CPolynomial.toPoly π) (CPolynomial.toPoly f) ∧
        v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π})
    · obtain ⟨w, h1, h2, -, -⟩ := hS2 hB hspan π h.1 h.2.1 h.2.2.1 v h.2.2.2 0
      exact ⟨w, fun _ _ _ _ => ⟨h1, h2⟩⟩
    · exact ⟨default, fun a b c d => absurd ⟨a, b, c, d⟩ h⟩
  choose W2 hW2 using h2
  -- the fibre polynomials
  choose πv hπv using fun v : HeightOneSpectrum (Risch.GC.K.OC C) => exists_fibrePoly (C := C) v
  have hcop : ∀ v ∈ V, IsCoprime (CPolynomial.toPoly (πv v)) (CPolynomial.toPoly f) :=
    fun v hv => coprime_of_redAσ R hR C hf gw hgw hyA' v (hV v hv) (hπv v).2.1 (hπv v).2.2
  -- the places over each `π`
  have hL : ∀ π : Poly K, ∃ L : List (HeightOneSpectrum (Risch.GC.K.OC C)), Irreducible (CPolynomial.toPoly π) →
      L.Nodup ∧ ∀ v, v ∈ L ↔ v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}) := by
    intro π
    by_cases h : Irreducible (CPolynomial.toPoly π)
    · obtain ⟨L, hL⟩ := exists_placeList (C := C) h
      exact ⟨L, fun _ => hL⟩
    · exact ⟨[], fun h' => absurd h' h⟩
  choose L hLs using hL
  -- old fibres: the witnesses of `V`-places replaced
  let g : Poly K → PlaceWK K W → PlaceWK K W := fun π w =>
    if h : ∃ v ∈ V, PlaceIs C w v.asIdeal then W4 π h.choose else w
  have hg : ∀ (π : Poly K) (w : PlaceWK K W) (v : HeightOneSpectrum (Risch.GC.K.OC C)), v ∈ V →
      checkPlaceK S C B π w = true → PlaceIs C w v.asIdeal → g π w = W4 π v := by
    intro π w v hv hw hP
    simp only [g]
    split_ifs with h
    · rw [HeightOneSpectrum.ext (placeIs_eq_of_check_of hB hspan hw h.choose_spec.2 hP)]
    · exact absurd ⟨v, hv, hP⟩ h
  let r : SRepK K W := ⟨s.fins.map fun fw => some (fw.places.map (g fw.π)), none⟩
  have hrep : (Risch.GC.K.repS s r).fins =
      s.fins.map fun fw => (⟨fw.π, fw.places.map (g fw.π), fw.sep⟩ : (FibreWK K W)) := by
    apply List.ext_getElem (by simp [Risch.GC.K.repS])
    intro i h1 h2
    have hi : i < s.fins.length := by simpa [Risch.GC.K.repS] using h1
    simp [Risch.GC.K.repS, r, List.getElem_mapIdx, List.getElem?_eq_getElem hi, Risch.GC.K.repFibre]
  -- new fibres: the `π_v` not among the old fibres
  set ps := s.fins.map (·.π) with hps
  let NP : Finset (Poly K) := (V.image πv).filter (· ∉ ps)
  have hNP : ∀ π ∈ NP, ∃ v ∈ V, πv v = π := by
    intro π hπ
    obtain ⟨h1, -⟩ := Finset.mem_filter.1 hπ
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h1
    exact ⟨v, hv, rfl⟩
  let Wt : Poly K → HeightOneSpectrum (Risch.GC.K.OC C) → PlaceWK K W := fun π v => if v ∈ V then W4 π v else W2 π v
  have hWt : ∀ (π : Poly K) (v : HeightOneSpectrum (Risch.GC.K.OC C)), (CPolynomial.toPoly π).Monic →
      Irreducible (CPolynomial.toPoly π) → IsCoprime (CPolynomial.toPoly π) (CPolynomial.toPoly f) →
      v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}) →
      checkPlaceK S C B π (Wt π v) = true ∧ PlaceIs C (Wt π v) v.asIdeal := by
    intro π v hm hi hc hl
    by_cases hv : v ∈ V
    · simp only [Wt, hv, ↓reduceIte]
      exact ⟨(hW4 π v hm hi hl hv).1, (hW4 π v hm hi hl hv).2.1⟩
    · simp only [Wt, hv, ↓reduceIte]
      exact hW2 π v hm hi hc hl
  have hsep : ∀ π : Poly K, ∃ sep : List (List (Poly K)),
      π ∈ NP → checkFibreK S C B ⟨π, (L π).map (Wt π), sep⟩ = true := by
    intro π
    by_cases hπ : π ∈ NP
    · obtain ⟨v0, hv0, rfl⟩ := hNP π hπ
      obtain ⟨hm, hi, -⟩ := hπv v0
      have hc := hcop v0 hv0
      obtain ⟨hnd, hmem⟩ := hLs (πv v0) hi
      obtain ⟨sep, hsep⟩ := exists_fibreW_of (S := S) C f hf gw hgw B mc hB hspan (πv v0) hm hi hc
        ((L (πv v0)).map (Wt (πv v0))) (fun w hw => by
          obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
          exact (hWt _ v hm hi hc ((hmem v).1 hv)).1) (fun v hv => by
          obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.1 ((hmem v).2 hv)
          refine ⟨⟨k, by simpa using hk⟩, ?_, ?_⟩
          · simp only [List.get_eq_getElem, List.getElem_map, hkv]
            exact (hWt _ v hm hi hc hv).2
          · intro j hj
            simp only [List.get_eq_getElem, List.getElem_map] at hj
            have hj' : j.1 < (L (πv v0)).length := by simpa using j.2
            have hlj := (hmem _).1 (List.getElem_mem hj')
            obtain ⟨hcj, hpj⟩ := hWt _ _ hm hi hc hlj
            have he : (L (πv v0))[j.1] = v :=
              HeightOneSpectrum.ext (placeIs_eq_of_check_of hB hspan hcj hpj hj)
            apply Fin.ext
            simp only
            exact (hnd.getElem_inj_iff).1 (he.trans hkv.symm))
      exact ⟨sep, fun _ => hsep⟩
    · exact ⟨[], fun h => absurd h hπ⟩
  choose sepF hsepF using hsep
  let ext : List (FibreWK K W) := NP.toList.map fun π => ⟨π, (L π).map (Wt π), sepF π⟩
  have hlen : (Risch.GC.K.repS s r).fins.length = s.fins.length := by simp [Risch.GC.K.repS]
  -- every `v ∈ V` is listed, with G-S4's witness
  have hkey : ∀ v ∈ V, ∃ i j, i < (Risch.GC.K.extS (Risch.GC.K.repS s r) ext).fins.length ∧
      j < ((Risch.GC.K.extS (Risch.GC.K.repS s r) ext).fins.getD i default).places.length ∧
      ((Risch.GC.K.extS (Risch.GC.K.repS s r) ext).fins.getD i default).places.getD j default = W4 (πv v) v := by
    intro v hv
    by_cases hold : πv v ∈ ps
    · obtain ⟨k, hk, hkπ⟩ := List.mem_iff_getElem.1 hold
      have hk' : k < s.fins.length := by simpa [ps] using hk
      set fw := s.fins[k] with hfwdef
      have hfwπ : fw.π = πv v := by simpa [ps] using hkπ
      have hfw := hfins fw (List.getElem_mem hk')
      obtain ⟨P, -, hPe, -, hall⟩ := Risch.GC.K.fibre_complete_of_basis B mc hB fw hfw
      obtain ⟨i, hi⟩ := hall v.asIdeal v.isPrime (by rw [hfwπ]; exact (hπv v).2.2)
      have hPl : PlaceIs C (fw.places.get i) v.asIdeal := by rw [hi]; exact hPe i
      have hwc : checkPlaceK S C B fw.π (fw.places.get i) = true :=
        (Risch.GC.K.checkFibre_spec hfw).1 _ (List.get_mem _ _)
      have hgi := hg fw.π (fw.places.get i) v hv hwc hPl
      have hfk : (Risch.GC.K.extS (Risch.GC.K.repS s r) ext).fins.getD k default =
          ⟨fw.π, fw.places.map (g fw.π), fw.sep⟩ := by
        simp only [Risch.GC.K.extS]
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by omega)]
        simp only [hrep, List.getElem_map, fw]
      refine ⟨k, i.1, by simp [Risch.GC.K.extS]; omega, by rw [hfk]; simp, ?_⟩
      rw [hfk]
      simp only
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map]
      rw [← hfwπ]
      exact hgi
    · have hnp : πv v ∈ NP := Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hv, hold⟩
      obtain ⟨m, hm, hmπ⟩ := List.mem_iff_getElem.1 (Finset.mem_toList.2 hnp)
      have hm' : m < NP.card := by simpa using hm
      obtain ⟨hnd, hmem⟩ := hLs (πv v) (hπv v).2.1
      obtain ⟨j, hj, hjv⟩ := List.mem_iff_getElem.1 ((hmem v).2 (hπv v).2.2)
      have hfm : (Risch.GC.K.extS (Risch.GC.K.repS s r) ext).fins.getD (s.fins.length + m) default =
          ⟨πv v, (L (πv v)).map (Wt (πv v)), sepF (πv v)⟩ := by
        simp only [Risch.GC.K.extS]
        rw [List.getD_eq_getElem _ _ (by simp [ext, hlen, Finset.length_toList]; omega),
          List.getElem_append_right (by omega)]
        simp only [ext, List.getElem_map, hlen, Nat.add_sub_cancel_left, hmπ]
      refine ⟨s.fins.length + m, j, by simp [Risch.GC.K.extS, ext, hlen, Finset.length_toList]; omega, by rw [hfm]; simpa using hj, ?_⟩
      rw [hfm]
      simp only
      rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, hjv]
      simp only [Wt, hv, ↓reduceIte]
  refine ⟨r, ext, ?_, fun v hv => ?_, fun v hv hA' => ?_⟩
  · -- `checkSupp` of the assembled support
    rw [suppFacts_iff]
    refine ⟨hB, hspan, hBi, fun fw hfw => ?_, hinf, hinfπ, ?_⟩
    · rcases List.mem_append.1 hfw with hfw | hfw
      · rw [hrep] at hfw
        obtain ⟨fw0, hfw0, rfl⟩ := List.mem_map.1 hfw
        refine checkFibre_rep_of (S := S) C f hf gw hgw B mc hB fw0 (hfins fw0 hfw0) _ (by simp)
          fun i hi => ?_
        simp only [List.getElem_map]
        have hi' : i < fw0.places.length := by simpa using hi
        have hw := (Risch.GC.K.checkFibre_spec (hfins fw0 hfw0)).1 _ (List.getElem_mem hi')
        by_cases hV' : ∃ v ∈ V, PlaceIs C fw0.places[i] v.asIdeal
        · obtain ⟨v, hv, hPl⟩ := hV'
          rw [hg _ _ v hv hw hPl]
          have pc := Risch.GC.K.placeCheck_of hw
          have hm := monic_of_lc pc.πlc
          have hir := S.sound _ _ pc.πIrr
          have hlo := (Risch.GC.K.placeIs_facts hmax hw hPl).2.1
          obtain ⟨h1, h2, -⟩ := hW4 fw0.π v hm hir hlo hv
          refine ⟨h1, fun Q hQ => ?_⟩
          rw [placeIs_eq_of_check_of hB hspan hw hQ hPl]
          exact h2
        · have : g fw0.π fw0.places[i] = fw0.places[i] := by simp only [g, hV', ↓reduceDIte]
          rw [this]
          exact ⟨hw, fun _ h => h⟩
      · obtain ⟨π, hπ, rfl⟩ := List.mem_map.1
          (show fw ∈ NP.toList.map (fun π => (⟨π, (L π).map (Wt π), sepF π⟩ : FibreWK K W)) from hfw)
        exact hsepF π (Finset.mem_toList.1 hπ)
    · have hmapext : ext.map (·.π) = NP.toList := by
        simp only [ext, List.map_map]
        exact List.map_id'' (fun _ => rfl) _
      simp only [Risch.GC.K.extS, List.map_append, Risch.GC.K.repS_map_π, hmapext]
      refine List.Nodup.append hnd (Finset.nodup_toList _) ?_
      intro a ha hb
      exact (Finset.mem_filter.1 (Finset.mem_toList.1 hb)).2 ha
  · -- every `v ∈ V` is listed, passing `inDisc`
    obtain ⟨i, j, -, -, he⟩ := hkey v hv
    obtain ⟨hm, hir, hlo⟩ := hπv v
    obtain ⟨-, h2, -, h4, -⟩ := hW4 (πv v) v hm hir hlo hv
    exact ⟨i, j, he ▸ h2, he ▸ h4⟩
  · -- `A`'s place: a rational witness at `(x_A, y_A)`
    obtain ⟨i, j, hi, hj, he⟩ := hkey v hv
    obtain ⟨hm, hir, hlo⟩ := hπv v
    obtain ⟨-, h2, h3, -, h5⟩ := hW4 (πv v) v hm hir hlo hv
    obtain ⟨h6, h7⟩ := h5 hA'
    exact ⟨i, j, hi, hj, he ▸ h2, he ▸ h6, he ▸ h3, he ▸ h7⟩


end Assembly

end Risch.G5.K
