import Risch.AlgC.M4.L6Defs
import Risch.AlgC.M4.FactorLift
import Mathlib.RingTheory.AdicCompletion.Completeness

/-!
# ADR 0062: Lemma 5 (Hensel factorization over `ℤ_p⟦t⟧`)

Two lifts with `FactorLift.liftMany`: from `𝔽_p` to `ℤ_p` (complete for its maximal ideal) for `P mod t`, then from
`ℤ_p` to `ℤ_p⟦t⟧` (complete for `(t)`). The `ℤ_p`-factors stay pairwise coprime: their resultants reduce to the
`𝔽_p`-resultants, which are units.
-/

open Polynomial

namespace Risch.AlgC.M4

variable {p : ℕ} [Fact p.Prime]

theorem ker_constantCoeff_PS {A : Type*} [CommRing A] :
    RingHom.ker (PowerSeries.constantCoeff : PowerSeries A →+* A) = Ideal.span {PowerSeries.X} := by
  ext f; rw [RingHom.mem_ker, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]

/-- Monic factors over `ℤ_p` with coprime reductions are coprime. -/
theorem isCoprime_of_toZMod (G H : ℤ_[p][X]) (hG : G.Monic) (hH : H.Monic)
    (hc : IsCoprime (G.map PadicInt.toZMod) (H.map PadicInt.toZMod)) : IsCoprime G H := by
  rw [← isUnit_resultant_iff_isCoprime hG]
  have hdG : G.natDegree = (G.map PadicInt.toZMod).natDegree := (hG.natDegree_map _).symm
  have hdH : H.natDegree = (H.map PadicInt.toZMod).natDegree := (hH.natDegree_map _).symm
  have key : PadicInt.toZMod (G.resultant H) = (G.map PadicInt.toZMod).resultant (H.map PadicInt.toZMod) := by
    rw [← resultant_map_map, hdG, hdH]
  have hu : IsUnit (PadicInt.toZMod (G.resultant H)) := by
    rw [key]; exact (isUnit_resultant_iff_isCoprime (hG.map _)).2 hc
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker]
  exact hu.ne_zero

/-- **M4-I5 (Lemma 5).** -/
theorem hensel_zpt (P : (PowerSeries ℤ_[p])[X]) (hP : P.Monic)
    {ι : Type} [Fintype ι] (g : ι → (ZMod p)[X]) (hg : ∀ i, (g i).Monic)
    (hcop : Pairwise fun i j => IsCoprime (g i) (g j)) (hprod : redPT P = ∏ i, g i) :
    ∃ Rf : ι → (PowerSeries ℤ_[p])[X], (∀ i, (Rf i).Monic) ∧ (∀ i, redPT (Rf i) = g i) ∧ P = ∏ i, Rf i := by
  classical
  -- stage 1: `𝔽_p → ℤ_p`, for `P mod t`
  have hP0 : (P.map PowerSeries.constantCoeff).Monic := hP.map _
  have hmap0 : (P.map PowerSeries.constantCoeff).map PadicInt.toZMod = ∏ i ∈ Finset.univ, g i := by
    rw [Polynomial.map_map, ← hprod]; rfl
  obtain ⟨G, hG, hG0⟩ := FactorLift.liftMany (IsLocalRing.maximalIdeal ℤ_[p]) PadicInt.toZMod PadicInt.ker_toZMod
    (ZMod.ringHom_surjective _) g hg Finset.univ (fun i _ j _ hij => hcop hij) _ hP0 hmap0
  have hGc : ∀ i ∈ (Finset.univ : Finset ι), ∀ j ∈ (Finset.univ : Finset ι), i ≠ j → IsCoprime (G i) (G j) := by
    intro i _ j _ hij
    refine isCoprime_of_toZMod _ _ (hG i (Finset.mem_univ _)).1 (hG j (Finset.mem_univ _)).1 ?_
    rw [(hG i (Finset.mem_univ _)).2, (hG j (Finset.mem_univ _)).2]; exact hcop hij
  -- stage 2: `ℤ_p → ℤ_p⟦t⟧`
  obtain ⟨Rf, hRf, hRf0⟩ := FactorLift.liftMany (Ideal.span {PowerSeries.X} : Ideal (PowerSeries ℤ_[p]))
    PowerSeries.constantCoeff ker_constantCoeff_PS (fun a => ⟨PowerSeries.C a, by simp⟩) G
    (fun i => (hG i (Finset.mem_univ _)).1) Finset.univ hGc P hP hG0
  refine ⟨Rf, fun i => (hRf i (Finset.mem_univ _)).1, fun i => ?_, hRf0⟩
  rw [redPT, ← Polynomial.map_map, (hRf i (Finset.mem_univ _)).2, (hG i (Finset.mem_univ _)).2]

end Risch.AlgC.M4
