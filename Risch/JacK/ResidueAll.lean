import Risch.JacK.WDiscRes

/-!
# ADR 0027 K2/K3: the residue theorem over all discs (partial fractions)

`residue_sum_abstract`: discs `i ∈ s` with pairwise coprime monic `G_i` (the `j`-th powers of the
discs' `x`-line pole factors). If each disc's local residue `ρ_i` is `resP(G_i, rr_i)` for **every**
`rr_i` with `G_i ∣ N − rr_i·∏_{k≠i} G_k` (the local identity: `wdisc_local_res` at Weierstrass discs,
the trace identity at pair discs), and the disc at `∞` contributes `ρ_∞ = −resP(∏ G, N)`
(`infdisc_res`), then `Σ ρ_i + ρ_∞ = 0`: Mathlib's partial fractions give `rr_i` with
`N = q·∏G + Σ rr_i ∏_{k≠i} G_k`, so `Σ resP(G_i, rr_i) = resP(∏ G, N)`.
-/

open Polynomial

namespace Risch.JacK

open Risch.Jac.Padic

variable {R : Type*} [CommRing R] [IsDomain R]

/-- **The residue theorem, abstractly.** -/
theorem residue_sum_abstract {ι : Type*} [DecidableEq ι] (s : Finset ι) (G : ι → R[X])
    (hGm : ∀ i ∈ s, (G i).Monic) (hGc : (s : Set ι).Pairwise fun i k => IsCoprime (G i) (G k))
    (N : R[X]) {K : Type*} [AddCommGroup K] (φ : R →+ K) (ρ : ι → K) (ρinf : K)
    (hloc : ∀ i ∈ s, ∀ rr : R[X], G i ∣ N - rr * ∏ k ∈ s.erase i, G k → ρ i = φ (resP (G i) rr))
    (hinf : ρinf = -φ (resP (∏ k ∈ s, G k) N)) :
    ∑ i ∈ s, ρ i + ρinf = 0 := by
  classical
  obtain ⟨q, r, hr, hN⟩ := eq_quo_mul_prod_pow_add_sum_rem_mul_prod_pow N hGm hGc (fun _ => 1)
  simp only [pow_one, Fin.sum_univ_one, Fin.val_zero, pow_zero, mul_one] at hN
  set rr : ι → R[X] := fun i => r i 0
  have hdivN : ∀ i ∈ s, G i ∣ N - rr i * ∏ k ∈ s.erase i, G k := by
    intro i hi
    rw [hN, ← Finset.add_sum_erase s _ hi]
    have h1 : G i ∣ q * ∏ k ∈ s, G k := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hi) _
    have h2 : G i ∣ ∑ k ∈ s.erase i, rr k * ∏ l ∈ s.erase k, G l := by
      refine Finset.dvd_sum (fun k hk => dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ ?_) _)
      rw [Finset.mem_erase] at hk ⊢; exact ⟨fun h => hk.1 h.symm, hi⟩
    have he : q * ∏ k ∈ s, G k + (rr i * ∏ k ∈ s.erase i, G k +
        ∑ k ∈ s.erase i, rr k * ∏ l ∈ s.erase k, G l) - rr i * ∏ k ∈ s.erase i, G k =
        q * ∏ k ∈ s, G k + ∑ k ∈ s.erase i, rr k * ∏ l ∈ s.erase k, G l := by ring
    simpa only [rr, he] using dvd_add h1 h2
  have hprod : (∏ k ∈ s, G k).Monic := monic_prod_of_monic _ _ hGm
  have hsum : ∑ i ∈ s, resP (G i) (rr i) = resP (∏ k ∈ s, G k) N := by
    rw [hN, resP_add, resP_mul_self hprod, zero_add, resP_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [← Finset.mul_prod_erase s G hi, resP_mul_mul (hGm i hi) (monic_prod_of_monic _ _
      (fun k hk => hGm k (Finset.mem_of_mem_erase hk)))]
  rw [Finset.sum_congr rfl (fun i hi => hloc i hi (rr i) (hdivN i hi)), ← map_sum, hsum, hinf,
    add_neg_cancel]

end Risch.JacK
