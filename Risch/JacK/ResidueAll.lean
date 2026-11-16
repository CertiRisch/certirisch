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

namespace Risch.JacK

open Polynomial Risch.Jac.Padic

variable {p : ℕ} [hp : Fact p.Prime]

/-- **The local residue at a pair disc** (the library's `residue_multi`, one disc, standalone; the
other branch regular: `a − bY = D·v`). -/
theorem pair_local_res {f a b H D Wo rr S : ℤ_[p][X]} {x : ℤ_[p]} (hD : Dist D)
    {Y Yinv Woinv v : PowerSeries ℤ_[p]}
    (hY : Y ^ 2 = ((f.comp (X + C x) : ℤ_[p][X]) : PowerSeries ℤ_[p])) (hYi : Y * Yinv = 1)
    (hWo : ((Wo.comp (X + C x) : ℤ_[p][X]) : PowerSeries ℤ_[p]) * Woinv = 1)
    (hι : ((a.comp (X + C x) : ℤ_[p][X]) : PowerSeries ℤ_[p]) -
      ((b.comp (X + C x) : ℤ_[p][X]) : PowerSeries ℤ_[p]) * Y = (D : PowerSeries ℤ_[p]) * v)
    (j : ℕ) (hS : C 2 * H * (tr a b f j).2 - rr * Wo ^ j = Dx x D ^ j * S) :
    res (D ^ j) (toQ (((H.comp (X + C x) : ℤ_[p][X]) : PowerSeries ℤ_[p]) * Yinv) *
      toQ ((((a.comp (X + C x) : ℤ_[p][X]) : PowerSeries ℤ_[p]) +
        ((b.comp (X + C x) : ℤ_[p][X]) : PowerSeries ℤ_[p]) * Y) * Woinv) ^ j) =
      ((resP (Dx x D ^ j) rr : ℤ_[p]) : ℚ_[p]) := by
  set sh := X + C x
  have hDj := hD.pow j
  have hp := pow_branch (a.comp sh) (b.comp sh) (f.comp sh) hY 1 (by ring) j
  have hm := pow_branch (a.comp sh) (b.comp sh) (f.comp sh) hY (-1) (by ring) j
  simp only [one_mul, neg_mul, ← sub_eq_add_neg, tr_comp] at hp hm
  rw [hι] at hm
  have hGi : (Dx x D ^ j).comp sh = D ^ j := by simp only [pow_comp, Dx_comp, sh]
  have hNs : (C 2 * H * (tr a b f j).2).comp sh = rr.comp sh * (Wo.comp sh) ^ j +
      D ^ j * S.comp sh := by
    have := congrArg (fun P => P.comp sh) hS
    simp only [sub_comp, mul_comp, pow_comp, C_comp] at this
    rw [show (Dx x D).comp sh = D from Dx_comp x D] at this
    simp only [mul_comp, C_comp]
    linear_combination this
  have hNs' : (C 2 * H * (tr a b f j).2).comp sh = C 2 * H.comp sh * (tr a b f j).2.comp sh := by
    simp only [mul_comp, C_comp]
  have key : ((H.comp sh : ℤ_[p][X]) : PowerSeries ℤ_[p]) * Yinv *
      ((((a.comp sh : ℤ_[p][X]) : PowerSeries ℤ_[p]) +
        ((b.comp sh : ℤ_[p][X]) : PowerSeries ℤ_[p]) * Y) * Woinv) ^ j =
      ((rr.comp sh : PowerSeries ℤ_[p])) +
        ((D ^ j : ℤ_[p][X]) : PowerSeries ℤ_[p]) *
          ((((H.comp sh : ℤ_[p][X]) : PowerSeries ℤ_[p]) * Yinv * v ^ j +
            (S.comp sh : PowerSeries ℤ_[p])) * Woinv ^ j) := by
    have hNc := congrArg (fun P : ℤ_[p][X] => (P : PowerSeries ℤ_[p])) (hNs.symm.trans hNs')
    simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C]
      at hNc ⊢
    rw [show (PowerSeries.C (2 : ℤ_[p])) = 2 from map_ofNat _ 2] at hNc
    rw [mul_pow, hp]
    have hm' : ((D : PowerSeries ℤ_[p]) * v) ^ j =
        ((tr a b f j).1.comp sh : PowerSeries ℤ_[p]) -
          ((tr a b f j).2.comp sh : PowerSeries ℤ_[p]) * Y := hm
    have hWj : (((Wo.comp sh : ℤ_[p][X]) : PowerSeries ℤ_[p])) ^ j * Woinv ^ j = 1 := by
      rw [← mul_pow, hWo, one_pow]
    linear_combination (-(((H.comp sh : ℤ_[p][X]) : PowerSeries ℤ_[p])) * Yinv * Woinv ^ j) * hm' +
      (2 * ((H.comp sh : ℤ_[p][X]) : PowerSeries ℤ_[p]) * ((tr a b f j).2.comp sh : PowerSeries ℤ_[p]) *
        Woinv ^ j) * hYi +
      - (Woinv ^ j) * hNc + ((rr.comp sh : ℤ_[p][X]) : PowerSeries ℤ_[p]) * hWj
  rw [← map_pow, ← map_mul, key, map_add, map_mul, toQ_coe, toQ_coe,
    res_add hDj (integral_ps _).growth ((integral_ps _).growth.mul_integral (integral_toQ _)),
    mul_comm (ps (D ^ j)), res_mul_self hDj (integral_toQ _).growth, add_zero, res_ps hDj]
  congr 1
  rw [← hGi]
  exact resP_comp_X_add_C ((Dx_monic hD.1).pow j) _ _

end Risch.JacK
