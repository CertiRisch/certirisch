import Risch.G5.DiscRoots

/-!
# ADR 0038 P3c, part 5: the fibre polynomial over `ℚ̄_p`

At a witnessed place on one sheet (`alpha_injOn`), `θ ↦ α(θ)` maps the `deg μ` roots of `μ`
injectively into the roots of `π`, so `deg μ ≤ deg π` (`natDegree_mu_le`); when they are equal,
`π = ∏_θ (X − α(θ))` over `ℚ̄_p` (`map_pi_eq_prod`).
-/

namespace Risch.G5

open Risch.GC Polynomial IsDedekindDomain CompPoly

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert} {π : PQ}
  {w : PlaceW} [Fact (Irreducible (CPolynomial.toPoly w.μ))]
  {ε : FF C →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C w (RingEquiv.refl _) ε)

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

omit [Fact (Irreducible C.toPolyK)] in
open Classical in
lemma alpha_mem_roots (pc : PlaceCheck C B π w) {θ : 𝕂} (hθ : θ ∈ rootsμ (p := p) w) :
    aeval θ (CPolynomial.toPoly w.α) ∈
      ((CPolynomial.toPoly π).map (algebraMap ℚ 𝕂)).roots.toFinset := by
  have hπ0 : CPolynomial.toPoly π ≠ 0 := (irreducible_of_checkIrrQZ _ _ _ pc.πIrr).ne_zero
  have hμm : (CPolynomial.toPoly w.μ).Monic := monic_of_checkIrrQZ pc.μIrr
  rw [Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero hπ0), IsRoot, eval_map, ← aeval_def]
  have r := mem_rootsμ hθ
  have h0 := congrArg (sθ θ r) (ev2_pi hμm pc.α_root)
  rwa [lift_ev2, sθ_ev, map_zero] at h0

open Classical in
include hε in
/-- **`deg μ ≤ deg π`** at a witnessed place on one sheet. -/
theorem natDegree_mu_le (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (hmax : checkMaxAt C B mc = true)
    (pc : PlaceCheck C B π w) (hys : 0 < w.ys.length) (yA : ℚ) (hyA : pUnit p yA = true)
    (hpn : ‖((C.n : ℕ) : 𝕂)‖ = 1) (hnil : nilP p w.μ (lget w.ys 0 - pC yA) = true) :
    (CPolynomial.toPoly w.μ).natDegree ≤ (CPolynomial.toPoly π).natDegree := by
  rw [← card_rootsμ (p := p)]
  calc (rootsμ (p := p) w).card
      ≤ ((CPolynomial.toPoly π).map (algebraMap ℚ 𝕂)).roots.toFinset.card :=
        Finset.card_le_card_of_injOn _ (fun θ hθ => alpha_mem_roots pc hθ)
          (alpha_injOn hε f hf gw hgw hmax pc hys yA hyA hpn hnil)
    _ ≤ ((CPolynomial.toPoly π).map (algebraMap ℚ 𝕂)).roots.card := Multiset.toFinset_card_le _
    _ ≤ ((CPolynomial.toPoly π).map (algebraMap ℚ 𝕂)).natDegree := card_roots' _
    _ = (CPolynomial.toPoly π).natDegree := natDegree_map _

open Classical in
include hε in
/-- **The fibre polynomial over `ℚ̄_p`** when `deg μ = deg π`: `π = ∏_θ (X − α(θ))`. -/
theorem map_pi_eq_prod (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (hmax : checkMaxAt C B mc = true)
    (pc : PlaceCheck C B π w) (hys : 0 < w.ys.length) (yA : ℚ) (hyA : pUnit p yA = true)
    (hpn : ‖((C.n : ℕ) : 𝕂)‖ = 1) (hnil : nilP p w.μ (lget w.ys 0 - pC yA) = true)
    (heq : (CPolynomial.toPoly w.μ).natDegree = (CPolynomial.toPoly π).natDegree) :
    (CPolynomial.toPoly π).map (algebraMap ℚ 𝕂) =
      ∏ θ ∈ rootsμ (p := p) w, (X - Polynomial.C (aeval θ (CPolynomial.toPoly w.α))) := by
  have hirr := irreducible_of_checkIrrQZ _ _ _ pc.πIrr
  have hm := monic_of_checkIrrQZ pc.πIrr
  set Pk := (CPolynomial.toPoly π).map (algebraMap ℚ 𝕂)
  have hPm : Pk.Monic := hm.map _
  have hsep : Pk.Separable := hirr.separable.map
  have hcard : Pk.roots.card = Pk.natDegree := ((IsAlgClosed.splits _).natDegree_eq_card_roots).symm
  set F := fun θ : 𝕂 => aeval θ (CPolynomial.toPoly w.α)
  have hinj := alpha_injOn hε f hf gw hgw hmax pc hys yA hyA hpn hnil
  have himg : (rootsμ (p := p) w).image F = Pk.roots.toFinset := by
    refine Finset.eq_of_subset_of_card_le (fun ρ hρ => ?_) ?_
    · obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.1 hρ
      exact alpha_mem_roots pc hθ
    · rw [Finset.card_image_of_injOn hinj, card_rootsμ, heq,
        Multiset.toFinset_card_of_nodup (nodup_roots hsep), hcard, natDegree_map]
  calc Pk = (Pk.roots.map fun a => X - Polynomial.C a).prod :=
        (prod_multiset_X_sub_C_of_monic_of_roots_card_eq hPm hcard).symm
    _ = ∏ ρ ∈ Pk.roots.toFinset, (X - Polynomial.C ρ) := by
        rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, (nodup_roots hsep).dedup]
    _ = ∏ θ ∈ rootsμ (p := p) w, (X - Polynomial.C (F θ)) := by
        rw [← himg, Finset.prod_image hinj]

end Risch.G5
