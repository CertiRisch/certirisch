import Risch.GC.C5c.RedL4C
import Risch.GC.C6.C5c.SDVR
import Risch.GC.C6.C5c.RedTors
import Risch.GC.C6.C5b.Defs
import Risch.GC.C5c.RedL4f

/-!
# ADR 0065 C5c-4, L4-C (part 1): `leftInvPK` gives a trivial kernel over `K̄`

Class P's `ker_red_of_leftInvPσ` with the readings `ζ ∘ R.res` (`ζ : 𝔽_p → K̄`): on `ℤ_(p)`, `R.res` is the ring map
`σq` (`res_eq_σq hR`), so `Σ_j L̄_{aj}·M̄_{jb} = δ_{ab}` and `M̄·v = 0` forces `v = 0`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c.OverK

open Risch.GC.C6 Risch.GC.C5b.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open CompPoly Risch Risch.GC Risch.GC.K Polynomial

variable {R : DegOnePrime K} [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]}

lemma res_mul_of (hR : R.Realizes σ) {x y : K} (hx : pIntK R x = true) (hy : pIntK R y = true) :
    R.res (x * y) = R.res x * R.res y := by
  have hx' := (isInt_iff_Zq hR x).1 hx
  have hy' := (isInt_iff_Zq hR y).1 hy
  rw [res_eq_σq hR ((ZS hR).mul_mem hx' hy'), res_eq_σq hR hx', res_eq_σq hR hy', ← map_mul]; rfl

lemma res_sum_of (hR : R.Realizes σ) {ι : Type*} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, pIntK R (f i) = true) :
    R.res (∑ i ∈ s, f i) = ∑ i ∈ s, R.res (f i) := by
  have hZ : ∀ i ∈ s, f i ∈ ZS hR := fun i hi => (isInt_iff_Zq hR _).1 (hf i hi)
  rw [res_eq_σq hR (Subring.sum_mem _ hZ)]
  have : (⟨∑ i ∈ s, f i, Subring.sum_mem _ hZ⟩ : ZS hR) = ∑ i ∈ s.attach, (⟨f i, hZ i i.2⟩ : ZS hR) := by
    apply Subtype.ext; simp only [AddSubmonoidClass.coe_finset_sum]; exact (Finset.sum_attach s f).symm
  rw [this, map_sum, ← Finset.sum_attach s (fun i => R.res (f i))]
  exact Finset.sum_congr rfl fun i _ => (res_eq_σq hR (hZ i i.2)).symm

/-- **`leftInvPK` gives a trivial kernel over `K̄`.** -/
theorem ker_of_leftInvPK_Kbar (hR : R.Realizes σ) (L M : List (List K)) (d : ℕ) (h : leftInvPK R L M d = true)
    (v : Fin d → Kbar R.p)
    (hv : ∀ j : Fin M.length, ∑ k : Fin d, algebraMap (ZMod R.p) (Kbar R.p) (R.res (sgetK M[j] k)) * v k = 0) :
    v = 0 := by
  classical
  simp only [leftInvPK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hLlen, hL⟩, hM⟩, hLM⟩ := h
  have h0int : pIntK R 0 = true := (isInt_iff_Zq hR 0).2 (ZS hR).zero_mem
  have hMint : ∀ (j : Fin M.length) (k : ℕ), pIntK R (sgetK M[j] k) = true := by
    intro j k
    unfold sgetK
    by_cases hk : k < M[j].length
    · rw [List.getD_eq_getElem _ _ hk]
      exact hM _ (List.getElem_mem _) _ (List.getElem_mem _)
    · rw [List.getD_eq_default _ _ (by omega)]; exact h0int
  funext a
  have hLa : (L.getD a []).length = M.length ∧ ∀ hR ∈ L.getD a [], pIntK R hR = true := by
    have hal : (a : ℕ) < L.length := by rw [hLlen]; exact a.2
    rw [List.getD_eq_getElem _ _ hal]
    exact hL _ (List.getElem_mem _)
  set La := L.getD a [] with hLadef
  have hLaint : ∀ j : Fin M.length, pIntK R (sgetK La j) = true := by
    intro j
    unfold sgetK
    rw [List.getD_eq_getElem _ _ (by rw [hLa.1]; exact j.2)]
    exact hLa.2 _ (List.getElem_mem _)
  set S : ℕ → K := fun b => ((La.zip M).map fun lr => lr.1 * sgetK lr.2 b).sum with hSdef
  have hzip : ∀ b : ℕ, S b = ∑ j : Fin M.length, sgetK La j * sgetK M[j] b := by
    intro b
    show ((La.zip M).map fun lr => lr.1 * sgetK lr.2 b).sum = _
    rw [← List.sum_ofFn]
    congr 1
    apply List.ext_getElem
    · simp [hLa.1]
    · intro i h1 h2
      simp only [List.length_map, List.length_zip] at h1
      simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn]
      congr 1
      unfold sgetK
      rw [List.getD_eq_getElem _ _ (by omega)]
  set ζ := algebraMap (ZMod R.p) (Kbar R.p)
  have hS : ∀ b : Fin d, ∑ j : Fin M.length, ζ (R.res (sgetK La j)) * ζ (R.res (sgetK M[j] b)) =
      if (a : ℕ) = b then 1 else 0 := by
    intro b
    have hz := hLM a (List.mem_range.2 a.2) b (List.mem_range.2 b.2)
    simp only [pZeroK, Bool.and_eq_true, beq_iff_eq] at hz
    have hint : ∀ j : Fin M.length, pIntK R (sgetK La j * sgetK M[j] b) = true := fun j =>
      (isInt_iff_Zq hR _).2 ((ZS hR).mul_mem ((isInt_iff_Zq hR _).1 (hLaint j)) ((isInt_iff_Zq hR _).1 (hMint j b)))
    have hSint : pIntK R (S b) = true := by
      rw [hzip]; exact (isInt_iff_Zq hR _).2 (Subring.sum_mem _ fun j _ => (isInt_iff_Zq hR _).1 (hint j))
    have hδ : pIntK R (if (a : ℕ) = b then 1 else 0) = true := by
      split_ifs
      · exact (isInt_iff_Zq hR 1).2 (ZS hR).one_mem
      · exact h0int
    have hsub : R.res (S b - if (a : ℕ) = b then 1 else 0) = R.res (S b) - R.res (if (a : ℕ) = b then 1 else 0) := by
      rw [res_eq_σq hR ((ZS hR).sub_mem ((isInt_iff_Zq hR _).1 hSint) ((isInt_iff_Zq hR _).1 hδ)),
        res_eq_σq hR ((isInt_iff_Zq hR _).1 hSint), res_eq_σq hR ((isInt_iff_Zq hR _).1 hδ), ← map_sub]; rfl
    have h0 := hz.2
    rw [hsub, sub_eq_zero, hzip, res_sum_of hR _ _ fun j _ => hint j] at h0
    simp only [fun j : Fin M.length => res_mul_of hR (hLaint j) (hMint j b)] at h0
    have h1 := congrArg ζ h0
    rw [map_sum] at h1
    simp only [map_mul] at h1
    rw [h1]
    split_ifs
    · have : R.res 1 = 1 := by rw [res_eq_σq hR (ZS hR).one_mem]; exact map_one (σS hR)
      rw [this, map_one]
    · have : R.res 0 = 0 := by rw [res_eq_σq hR (ZS hR).zero_mem]; exact map_zero (σS hR)
      rw [this, map_zero]
  have : v a = ∑ j : Fin M.length, ζ (R.res (sgetK La j)) *
      ∑ k : Fin d, ζ (R.res (sgetK M[j] k)) * v k := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← Finset.sum_mul, hS, ite_mul, one_mul, zero_mul, Fin.val_inj]
    rw [Finset.sum_ite_eq]; simp
  rw [this]
  exact Finset.sum_eq_zero fun j _ => by rw [hv j, mul_zero]

end Risch.GC.C5c.OverK
