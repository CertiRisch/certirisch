import Risch.G5.PsiVal

/-!
# ADR 0038 P4, part 11: a place in `A`'s disc, over `ℚ̄_p`

For a listed place `w` of a checked support passing `inDisc` (under good reduction, `y_A` a unit):
`deg μ = deg π` and `π(x_A + s)` is a disc polynomial over `ℚ̄_p` (all roots in the open disc), so it
lifts to a distinguished polynomial over `ℤ_p` (`disc_place_facts`; from P3c's proof).
-/

namespace Risch.G5

open Risch.GC Risch.GCInt Polynomial IsDedekindDomain CompPoly

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

theorem disc_place_facts_of (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ)
    (hf : superF C = some f) (gw : GoodW) (hp : goodRed5 p C.n f gw = true)
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hsupp : SuppFacts C B mc Bi mci s)
    (v : HeightOneSpectrum (OC C)) (fw : FibreW) (hfw : fw ∈ s.fins) (w : PlaceW) (hwf : w ∈ fw.places)
    (hw : PlaceIs C w v.asIdeal) (xA yA : ℚ) (hyA : pUnit p yA = true)
    (hdisc : inDisc p xA yA w = true) :
    w.μ.natDegree = fw.π.natDegree ∧ (CPolynomial.toPoly fw.π).Monic ∧
      DiscPoly (((qpPoly p fw.π).comp (X + Polynomial.C ((xA : ℚ) : ℚ_[p]))).map
        (algebraMap ℚ_[p] 𝕂)) := by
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
  have hle := natDegree_mu_le hε f hf gw hgw hmax pc hys yA hyA hpn hny
  have hdeq : (CPolynomial.toPoly w.μ).natDegree = (CPolynomial.toPoly fw.π).natDegree :=
    le_antisymm hle (natDegree_pi_le pc)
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
  refine ⟨by rw [CPolynomial.natDegree_toPoly, CPolynomial.natDegree_toPoly]; exact hdeq, hπm, ?_⟩
  exact hPdisc

theorem disc_place_facts (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ)
    (hf : superF C = some f) (gw : GoodW) (hp : goodRed5 p C.n f gw = true)
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hsupp : checkSupp C B mc Bi mci s = true)
    (v : HeightOneSpectrum (OC C)) (fw : FibreW) (hfw : fw ∈ s.fins) (w : PlaceW) (hwf : w ∈ fw.places)
    (hw : PlaceIs C w v.asIdeal) (xA yA : ℚ) (hyA : pUnit p yA = true)
    (hdisc : inDisc p xA yA w = true) :
    w.μ.natDegree = fw.π.natDegree ∧ (CPolynomial.toPoly fw.π).Monic ∧
      DiscPoly (((qpPoly p fw.π).comp (X + Polynomial.C ((xA : ℚ) : ℚ_[p]))).map
        (algebraMap ℚ_[p] 𝕂)) := by
  classical
  exact disc_place_facts_of (p := p) (hsupp := checkSupp_facts _ hsupp) (C := C) (f := f) (hf := hf) (gw := gw) (hp := hp) (B := B) (mc := mc) (Bi := Bi) (mci := mci) (s := s) (v := v) (fw := fw) (hfw := hfw) (w := w) (hwf := hwf) (hw := hw) (xA := xA) (yA := yA) (hyA := hyA) (hdisc := hdisc)

end Risch.G5
