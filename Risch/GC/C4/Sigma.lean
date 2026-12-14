import Risch.GC.C4.Hom
import Risch.GC.C4.Root

/-!
# ADR 0065 C4-S2, the embedding step

At a checked place `w` with expansion `ε` and valuation ideal `P`, let `κ = constantCoeff ∘ σ_ε : O → ℚ(θ)` (the residue
map). For any ring map `φ : O → Ck` with `P ⊆ ker φ`, **some `σ : ℚ(θ) →ₐ[ℚ] Ck` has `σ ∘ κ = φ`**: `σ(θ) = φ(G)` for the
residue generator `G` (`κ(G) = θ`, `resgen_value`), well defined since `μ(G) ∈ ker κ ⊆ P`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C4

open Polynomial CompPoly Risch.GC

local notation "tp" => CPolynomial.toPoly

variable {W : Type} [Inhabited W] {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}

/-- `κ(y) = 0` puts `y` in the valuation ideal. -/
lemma mem_of_kappa {w : Risch.GC.K.PlaceWK ℚ W} [Fact (Irreducible (tp w.μ))]
    {ε : FF C →+* LaurentSeries (Risch.GC.K.Kμ w.μ)} (hε : Risch.GC.K.IsExpansion C w (RingEquiv.refl _) ε)
    {P : Ideal (Risch.GC.K.OC C)} (hPV : Risch.GC.K.IsPlaceValuation C ε P) (y : Risch.GC.K.OC C)
    (hy : PowerSeries.constantCoeff (Risch.GC.K.sigmaW hε y) = 0) : y ∈ P := by
  have h := (hPV y 1).2
  rw [pow_one] at h
  refine h ?_
  rw [← Risch.GC.K.ofPS_sigma (ε := ε) (ρ := Risch.GC.K.rhoW w) (hρ := Risch.GC.K.eps_algebraMap hε)]
  by_cases h0 : Risch.GC.K.sigmaW hε y = 0
  · left; rw [h0, map_zero]
  · right
    rw [Risch.GC.C3.ord_ofPS h0]
    have : 1 ≤ (Risch.GC.K.sigmaW hε y).order.toNat := by
      by_contra hlt
      push_neg at hlt
      have h1 : (Risch.GC.K.sigmaW hε y).order.toNat = 0 := by omega
      apply PowerSeries.coeff_order h0
      rw [h1, PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact hy
    exact_mod_cast this

/-- **The embedding step.** -/
theorem exists_sigma (S : Risch.AlgC.IrrCertSystem ℚ W) (hmax : Risch.GC.K.BasisFacts C B mc) {π : PQ}
    {w : Risch.GC.K.PlaceWK ℚ W} [Fact (Irreducible (tp w.μ))] (hw : Risch.GC.K.checkPlaceK S C B π w = true)
    {ε : FF C →+* LaurentSeries (Risch.GC.K.Kμ w.μ)} (hε : Risch.GC.K.IsExpansion C w (RingEquiv.refl _) ε)
    {P : Ideal (Risch.GC.K.OC C)} (hPV : Risch.GC.K.IsPlaceValuation C ε P) {Ck : Type} [Field Ck] [Algebra ℚ Ck]
    (φ : Risch.GC.K.OC C →+* Ck) (hφ : P ≤ RingHom.ker φ) :
    ∃ σ : Risch.GC.K.Kμ w.μ →ₐ[ℚ] Ck, ∀ y : Risch.GC.K.OC C, σ (PowerSeries.constantCoeff (Risch.GC.K.sigmaW hε y)) = φ y := by
  classical
  have hw' := hw
  simp only [Risch.GC.K.checkPlaceK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hμlc⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hrg⟩ := hw'
  simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, beq_iff_eq] at hrg
  obtain ⟨⟨hr1, -⟩, hr3⟩ := hrg
  have hμm := Risch.GC.K.monic_of_lc hμlc
  set κ : Risch.GC.K.OC C →+* Risch.GC.K.Kμ w.μ := PowerSeries.constantCoeff.comp (Risch.GC.K.sigmaW hε)
  set G := Risch.GC.K.zOC hmax w.resgen
  have hG : κ G = AdjoinRoot.root (tp w.μ) :=
    Risch.GC.K.resgen_value hε hmax hμm (le_max_right _ _ |>.trans' (Nat.le_succ _)) w.resgen hr1 hr3
  -- `φ` is `ℚ`-linear
  have hφQ : φ.comp (algebraMap ℚ (Risch.GC.K.OC C)) = algebraMap ℚ Ck := RingHom.ext_rat _ _
  have hκQ : κ.comp (algebraMap ℚ (Risch.GC.K.OC C)) = algebraMap ℚ (Risch.GC.K.Kμ w.μ) := RingHom.ext_rat _ _
  have hφa : ∀ q : ℚ[X], φ (Polynomial.aeval G q) = Polynomial.aeval (φ G) q := fun q => by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, hφQ]
  have hκa : ∀ q : ℚ[X], κ (Polynomial.aeval G q) = Polynomial.aeval (κ G) q := fun q => by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, hκQ]
  -- `μ(φ G) = 0`
  have hμG : (tp w.μ).eval₂ (Algebra.ofId ℚ Ck) (φ G) = 0 := by
    have h1 : κ (Polynomial.aeval G (tp w.μ)) = 0 := by
      rw [hκa, hG, Polynomial.aeval_def]
      exact AdjoinRoot.eval₂_root (tp w.μ)
    have h2 := hφ (mem_of_kappa hε hPV _ h1)
    rw [RingHom.mem_ker, hφa] at h2
    change Polynomial.eval₂ (algebraMap ℚ Ck) (φ G) (tp w.μ) = 0
    rw [← Polynomial.aeval_def]; exact h2
  refine ⟨AdjoinRoot.liftAlgHom (tp w.μ) (Algebra.ofId ℚ Ck) (φ G) hμG, fun y => ?_⟩
  obtain ⟨q, hq⟩ := AdjoinRoot.mk_surjective (κ y)
  have hdiff : κ (y - Polynomial.aeval G q) = 0 := by
    rw [RingHom.map_sub κ, hκa, hG]
    erw [AdjoinRoot.aeval_eq]
    rw [← hq, sub_self]
  have hmem := hφ (mem_of_kappa hε hPV _ hdiff)
  rw [RingHom.mem_ker, RingHom.map_sub φ, sub_eq_zero, hφa] at hmem
  change AdjoinRoot.liftAlgHom (tp w.μ) (Algebra.ofId ℚ Ck) (φ G) hμG (κ y) = φ y
  rw [← hq, AdjoinRoot.liftAlgHom_mk, hmem, Polynomial.aeval_def]
  rfl

end Risch.GC.C4
