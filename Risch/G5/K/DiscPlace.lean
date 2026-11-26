import Risch.G5.K.PsiVal
import Risch.G5.K.DivSheet

/-!
# K0-3: ADR 0038 P4, part 11 (step 3) over `K`: a place in `A`'s disc, over `ℚ̄_p`

For a listed place `w` of a checked support passing `inDiscK` (under good reduction at a degree-1
prime `R`, `y_A` a unit), with `σ₀ : K →+* ℚ_p` realizing `R`'s readings (`R.Realizes σ₀`):
`deg μ = deg π` and `π(x_A + s)` (coefficients through `σ₀`) is a disc polynomial over `ℚ̄_p` (all
roots in the open disc), so it lifts to a distinguished polynomial over `ℤ_p`
(`disc_place_facts_ofσ`; from P3c's proof, as in `div_on_sheet0_ofσ`). Class σ (kind 1): `main`'s
text with `algebraMap ℚ ℚ_p` replaced by `σ₀`, the readings the service's, by `R.Realizes σ₀`.
`main`'s `disc_place_facts` (the `checkSupp` form) is not reached by scope (a) and is not ported.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open Risch.GCInt Polynomial IsDedekindDomain CompPoly

theorem disc_place_facts_ofσ (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]}
    (hR : R.Realizes σ₀) (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K) (hp : goodRed5K R C.n f gw = true)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hsupp : Risch.GC.K.SuppFacts S C B mc Bi mci s)
    (v : HeightOneSpectrum (Risch.GC.K.OC C)) (fw : FibreWK K W) (hfw : fw ∈ s.fins) (w : PlaceWK K W)
    (hwf : w ∈ fw.places) (hw : Risch.GC.K.PlaceIs C w v.asIdeal) (xA yA : K)
    (hyA : pUnitK R yA = true) (hdisc : inDiscK R xA yA w = true) :
    w.μ.natDegree = fw.π.natDegree ∧ (CPolynomial.toPoly fw.π).Monic ∧
      G5.DiscPoly (((qpPolyσ σ₀ fw.π).comp (X + Polynomial.C (σ₀ xA))).map
        (algebraMap ℚ_[R.p] (PadicAlgCl R.p))) := by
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
  have hdeq : (CPolynomial.toPoly w.μ).natDegree = (CPolynomial.toPoly fw.π).natDegree :=
    le_antisymm hle (natDegree_pi_leK pc)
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
  refine ⟨by rw [CPolynomial.natDegree_toPoly, CPolynomial.natDegree_toPoly]; exact hdeq, hπm, ?_⟩
  exact hPdisc

end Risch.G5.K
