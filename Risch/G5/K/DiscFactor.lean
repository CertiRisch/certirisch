import Risch.G5.K.DiscRoots
import Risch.G5.Base.RootSep
import Risch.G5.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Risch.G5.HoloCount
import Mathlib.NumberTheory.PrimesCongruentOne
import Risch.GC.Places.Valuation
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.RingTheory.Discriminant
import Risch.GC.Places.Ideal

/-!
# K0-3: ADR 0038 P3c part 5 over `K`: the fibre polynomial over `ℚ̄_p`

At a witnessed place on one sheet (`alpha_injOnσ`), `θ ↦ α(θ)` maps the `deg μ` roots of
`μ.map (embσ σ₀)` injectively into the roots of `π.map (embσ σ₀)`, so `deg μ ≤ deg π`
(`natDegree_mu_leσ`); when they are equal, `π.map (embσ σ₀) = ∏_θ (X − α(θ))` (`map_pi_eq_prodσ`).
`algebraMap ℚ 𝕂` is `embσ σ₀` (class σ (kind 1)); the readings are the service's, with
`R.Realizes σ₀`.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open Polynomial IsDedekindDomain CompPoly

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}
  {π : Poly K} {w : PlaceWK K W} [Fact (Irreducible (CPolynomial.toPoly w.μ))]
  {ε : FF C →+* LaurentSeries (Risch.GC.K.Kμ w.μ)}
  (hε : Risch.GC.K.IsExpansion C w (RingEquiv.refl _) ε)

section Roots

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

omit [Fact (Irreducible C.toPolyK)] in
open Classical in
lemma alpha_mem_rootsσ (σ₀ : K →+* ℚ_[p]) (pc : Risch.GC.K.PlaceCheck (S := S) C B π w) {θ : 𝕂}
    (hθ : θ ∈ rootsμσ σ₀ w) :
    (CPolynomial.toPoly w.α).eval₂ (embσ σ₀) θ ∈
      ((CPolynomial.toPoly π).map (embσ σ₀)).roots.toFinset := by
  have hπ0 : CPolynomial.toPoly π ≠ 0 := (S.sound _ _ pc.πIrr).ne_zero
  have hμm : (CPolynomial.toPoly w.μ).Monic := Risch.GC.K.monic_of_lc pc.μlc
  rw [Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero hπ0), IsRoot, eval_map]
  have r := mem_rootsμσ σ₀ hθ
  have h0 := congrArg (sθσ σ₀ θ r) (Risch.GC.K.ev2_pi hμm pc.α_root)
  rwa [lift_ev2K, sθσ_comp, sθσ_ev, map_zero] at h0

end Roots

open Classical in
include hε in
/-- **`deg μ ≤ deg π`** at a witnessed place on one sheet (`main`'s `natDegree_mu_le`). -/
theorem natDegree_mu_leσ (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]}
    (hR : R.Realizes σ₀) (f : Poly K) (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (hmax : Risch.GC.K.BasisFacts C B mc)
    (pc : Risch.GC.K.PlaceCheck (S := S) C B π w) (hys : 0 < w.ys.length) (yA : K)
    (hyA : pUnitK R yA = true) (hpn : ‖((C.n : ℕ) : PadicAlgCl R.p)‖ = 1)
    (hnil : nilPK R w.μ (lget w.ys 0 - pCK yA) = true) :
    (CPolynomial.toPoly w.μ).natDegree ≤ (CPolynomial.toPoly π).natDegree := by
  rw [← card_rootsμσ σ₀]
  calc (rootsμσ σ₀ w).card
      ≤ ((CPolynomial.toPoly π).map (embσ σ₀)).roots.toFinset.card :=
        Finset.card_le_card_of_injOn _ (fun θ hθ => alpha_mem_rootsσ σ₀ pc hθ)
          (alpha_injOnσ hε R hR f hf gw hgw hmax pc hys yA hyA hpn hnil)
    _ ≤ ((CPolynomial.toPoly π).map (embσ σ₀)).roots.card := Multiset.toFinset_card_le _
    _ ≤ ((CPolynomial.toPoly π).map (embσ σ₀)).natDegree := card_roots' _
    _ = (CPolynomial.toPoly π).natDegree := natDegree_map _

open Classical in
include hε in
/-- **The fibre polynomial over `ℚ̄_p`** when `deg μ = deg π`: `π = ∏_θ (X − α(θ))`
(`main`'s `map_pi_eq_prod`). -/
theorem map_pi_eq_prodσ (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]}
    (hR : R.Realizes σ₀) (f : Poly K) (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (hmax : Risch.GC.K.BasisFacts C B mc)
    (pc : Risch.GC.K.PlaceCheck (S := S) C B π w) (hys : 0 < w.ys.length) (yA : K)
    (hyA : pUnitK R yA = true) (hpn : ‖((C.n : ℕ) : PadicAlgCl R.p)‖ = 1)
    (hnil : nilPK R w.μ (lget w.ys 0 - pCK yA) = true)
    (heq : (CPolynomial.toPoly w.μ).natDegree = (CPolynomial.toPoly π).natDegree) :
    (CPolynomial.toPoly π).map (embσ σ₀) =
      ∏ θ ∈ rootsμσ σ₀ w, (X - Polynomial.C ((CPolynomial.toPoly w.α).eval₂ (embσ σ₀) θ)) := by
  have hirr := S.sound _ _ pc.πIrr
  have hm := Risch.GC.K.monic_of_lc pc.πlc
  set Pk := (CPolynomial.toPoly π).map (embσ σ₀)
  have hPm : Pk.Monic := hm.map _
  have hsep : Pk.Separable := hirr.separable.map
  have hcard : Pk.roots.card = Pk.natDegree := ((IsAlgClosed.splits _).natDegree_eq_card_roots).symm
  set F := fun θ : PadicAlgCl R.p => (CPolynomial.toPoly w.α).eval₂ (embσ σ₀) θ
  have hinj := alpha_injOnσ hε R hR f hf gw hgw hmax pc hys yA hyA hpn hnil
  have himg : (rootsμσ σ₀ w).image F = Pk.roots.toFinset := by
    refine Finset.eq_of_subset_of_card_le (fun ρ hρ => ?_) ?_
    · obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.1 hρ
      exact alpha_mem_rootsσ σ₀ pc hθ
    · rw [Finset.card_image_of_injOn hinj, card_rootsμσ, heq,
        Multiset.toFinset_card_of_nodup (nodup_roots hsep), hcard, natDegree_map]
  calc Pk = (Pk.roots.map fun a => X - Polynomial.C a).prod :=
        (prod_multiset_X_sub_C_of_monic_of_roots_card_eq hPm hcard).symm
    _ = ∏ ρ ∈ Pk.roots.toFinset, (X - Polynomial.C ρ) := by
        rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, (nodup_roots hsep).dedup]
    _ = ∏ θ ∈ rootsμσ σ₀ w, (X - Polynomial.C (F θ)) := by
        rw [← himg, Finset.prod_image hinj]

end Risch.G5.K
