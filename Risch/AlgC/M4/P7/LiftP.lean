import Risch.AlgC.M4.P6.ELink
import Risch.AlgC.M4.P7.EqDAPa

/-!
# ADR 0062 P7 (A2, step 1): orders at `𝕂`-points are valuations (finite places)

`ordAff_val_fin`: at a `𝕂`-point over a finite place `v` of `C` (through `embσ σ`), the order of
`z = Σ bₖ yᵏ` (`b` `σ`-integral) along the point's parametrization is `v`'s valuation of `z`: B1
(`order_parAt_eq_val`, over `ℂ_p`) through `𝕂 → ℂ_p` (`ordAff_mapP`), as P6's `mult_eq_e`.
-/

set_option linter.unusedSectionVars false

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K Risch.AlgC.M4 Risch.AlgC.M4.P6

namespace Risch.AlgC.M4.P7

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p]) (C : Curve K) [Fact (Irreducible C.toPolyK)]

local notation "𝕂" => PadicAlgCl p

theorem ordAff_val_fin (hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1)
    (hsm : SmoothCp (bivσ σ C.toPoly)) (v : HeightOneSpectrum (OC C)) (ξ η : 𝕂)
    (hP : OverPlσP (embσ σ) C (.inl v) (.inl (ξ, η))) (z : FF C) (b : Fin C.n → K[X])
    (hz : InRK C z b) (hb : ∀ k j, ‖σ ((b k).coeff j)‖ ≤ 1) (m : ℕ) :
    ordAff (C.toPoly.map (mapRingHom (embσ σ))) ((bivOfVec b).map (mapRingHom (embσ σ))) ξ η = m ↔
      Place.val C (.inl v) z = WithZero.exp (-(m : ℤ)) := by
  set F := C.toPoly
  set G := F.map (mapRingHom (embC σ)) with hG
  set ι := algebraMap 𝕂 ℂ_[p]
  have hP' := overPlC_of_overPlσP σ C v ξ η hP
  have h0 : evalAt G (ι ξ) (ι η) = 0 := hP'.1
  have hsmP : evalAt (dXL G) (ι ξ) (ι η) ≠ 0 ∨ evalAt (derivative G) (ι ξ) (ι η) ≠ 0 := by
    have h := hsm (ι ξ) (ι η) (by rw [evalPt_eq_evalAt, bivσ_map σ F hint]; exact h0)
    rw [evalPt_eq_evalAt, evalPt_eq_evalAt, derivX_bivσ_map σ F hint, derivative_bivσ_map σ F hint] at h
    rw [hG, dXL_mapP, derivative_mapP]; exact h
  set Xs := (parP G (ι ξ) (ι η)).1
  set Ys := (parP G (ι ξ) (ι η)).2
  have hpar : ParAt (bivσ σ F) (ι ξ) (ι η) Xs Ys := by
    refine ⟨cc_parP_fst G _ _ h0 hsmP, cc_parP_snd G _ _ h0, ?_, coeff_one_parP G _ _⟩
    rw [evalSer_eq_evalSerL, bivσ_map σ F hint]; exact evalSerL_parP_self G _ _ h0 hsmP
  have hB := order_parAt_eq_val σ C hint hsm v _ _ hP' Xs Ys hpar z b hz hb m
  have hint2 : ∀ i j, ‖σ (((bivOfVec b).coeff i).coeff j)‖ ≤ 1 := fun i j => by
    by_cases hi : i < C.n
    · rw [show i = ((⟨i, hi⟩ : Fin C.n) : ℕ) from rfl, coeff_bivOfVec]; exact hb _ j
    · rw [coeff_bivOfVec_ge b i (by omega)]; simp
  rw [evalSer_eq_evalSerL, bivσ_map σ _ hint2] at hB
  -- `𝕂 → ℂ_p`
  have hmapF : (F.map (mapRingHom (embσ σ))).map (mapRingHom ι) = G := by
    rw [hG, Polynomial.map_map, embC_eq, ← mapRingHom_comp]
  have hmapB : ((bivOfVec b).map (mapRingHom (embσ σ))).map (mapRingHom ι) =
      (bivOfVec b).map (mapRingHom (embC σ)) := by
    rw [Polynomial.map_map, embC_eq, ← mapRingHom_comp]
  have h0K : evalAt (F.map (mapRingHom (embσ σ))) ξ η = 0 := hP.1
  have hsmK : evalAt (dXL (F.map (mapRingHom (embσ σ)))) ξ η ≠ 0 ∨
      evalAt (derivative (F.map (mapRingHom (embσ σ)))) ξ η ≠ 0 := by
    rcases hsmP with h | h
    · left; intro h'; apply h
      rw [← hmapF, dXL_mapP, evalAt_mapP, h', map_zero]
    · right; intro h'; apply h
      rw [← hmapF, derivative_mapP, evalAt_mapP, h', map_zero]
  rw [← ordAff_mapP ι _ _ ξ η h0K hsmK, hmapF, hmapB, ordAff]
  exact hB

end Risch.AlgC.M4.P7
