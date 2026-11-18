import Risch.G5.LemmaS5
import Risch.JacK.LocalT6
import Risch.JacK.LamPow

/-!
# ADR 0038 P6/P7 core: the single-disc kernel

`disc_kernel5`: one residue disc (ADR 0023's `Disc`, over `ℚ_p`) per differential `ω_j`
(`j < g`), all with zeros `W^N` and poles `t^{Nd}` (`W` distinguished of degree `d`). If every
`ω_j`'s residue hypotheses hold (tiny Abel's `hres`) and the `g × d` Taylor matrix
`(coeff_k ω_j)_{k < d}` has full rank mod `p`, then `W = t^d`.

Proof: tiny Abel gives `λ_j = 0`; ADR 0027's `lam_pow` writes `λ_j = N·Σ cω_j(n)·ℓ(n)` with
`ℓ = ell W t^d` (power sums); `kernel_core` (one disc, `κ = 1`, `Δ = W* − 1`, columns `1..d`,
the congruence by `ell_congr`) gives `Δ = 0`, so `W = t^d` (`eq_of_revPS_eq`).
-/

namespace Risch.G5

open Polynomial Risch.JacK
open Risch.Jac.Padic (Disc Dist Integral integ)

variable {p : ℕ} [hp : Fact p.Prime]

lemma dist_X_pow (d : ℕ) : Dist (X ^ d : ℤ_[p][X]) := by
  refine ⟨monic_X_pow d, ?_⟩
  rw [natDegree_X_pow, sub_self]; exact zero_mem _

/-- **The single-disc kernel.** -/
theorem disc_kernel5 (hp2 : p ≠ 2) {g : ℕ} (δ : Fin g → Disc p) (hδ : ∀ j, (δ j).Hyp)
    (hF : ∀ j, (δ j).F = integ (δ j).ω)
    {W : ℤ_[p][X]} (hW : Dist W) {d N : ℕ} (hWd : W.natDegree = d) (hN : 1 ≤ N)
    (hZ : ∀ j, (δ j).Z = W ^ N) (hD : ∀ j, (δ j).D = (X ^ d) ^ N)
    (hres : ∀ j k, 1 ≤ k → Risch.Jac.Padic.res ((δ j).D ^ k) ((δ j).ω * (δ j).B ^ k) = 0)
    (hrank : ∀ x : Fin d → ℚ_[p], (∀ k, ‖x k‖ ≤ 1) → (∃ k, ‖x k‖ = 1) →
      ∃ j, ‖∑ k : Fin d, PowerSeries.coeff (k : ℕ) (δ j).ω * x k‖ = 1) :
    W = X ^ d := by
  classical
  have hXd : Dist (X ^ d : ℤ_[p][X]) := dist_X_pow d
  -- every `Λ_j` vanishes
  have hΛ : ∀ j, ∑' n, cω (δ j).ω n * PowerSeries.coeff n (ell W (X ^ d)) = 0 := by
    intro j
    have h0 := Risch.Jac.Padic.tiny_abel_one (δ j) (hδ j) (hres j)
    obtain ⟨-, hl⟩ := lam_pow (hδ j) hW hXd (hZ j) (hD j)
    rw [hl, hF j] at h0
    simp only [integ_mul_eq] at h0
    have hN0 : (N : ℚ_[p]) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    exact (mul_eq_zero.1 h0).resolve_left hN0
  set cols : Unit → Finset ℕ := fun _ => (Finset.range d).image (· + 1) with hcols
  have hk := kernel_core (ι := Unit) (g := g) (fun _ => (1 : ℚ_[p])) (fun _ => by simp)
    (fun _ j n => cω (δ j).ω n) (fun _ j n => norm_cω_le (hδ j).ω_int n)
    (fun _ => ell W (X ^ d)) (fun _ => revPS W - revPS (X ^ d)) cols
    (fun _ n hn => hsupp_pair hW.1 (monic_X_pow d) hWd (natDegree_X_pow d) hn)
    (fun _ => bdd_rev_sub hW hXd)
    (fun μ hμ hall _ => ell_congr (p := p) (by exact hp2) hμ hW hXd (hall ()))
    (fun _ j => summable_c_ell (hδ j).ω_int hW hXd)
    (fun j => by simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]; exact hΛ j)
    ?_ ()
  · have hrev : revPS W = revPS (X ^ d : ℤ_[p][X]) := sub_eq_zero.1 hk
    exact eq_of_revPS_eq (by rw [hWd, natDegree_X_pow]) hrev
  -- the rank, through the columns `k + 1`
  intro x hx1 hxu
  have hmem : ∀ k : Fin d, (k : ℕ) + 1 ∈ cols () := fun k =>
    Finset.mem_image.2 ⟨k, Finset.mem_range.2 k.2, rfl⟩
  have hinv : ∀ col : (Σ i : Unit, cols i), ∃ k : Fin d, (k : ℕ) + 1 = col.2.1 := by
    rintro ⟨_, n, hn⟩
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hn
    exact ⟨⟨k, Finset.mem_range.1 hk⟩, rfl⟩
  let e : Fin d ≃ (Σ i : Unit, cols i) :=
    { toFun := fun k => ⟨(), ⟨(k : ℕ) + 1, hmem k⟩⟩
      invFun := fun col => ⟨col.2.1 - 1, by
        obtain ⟨k, hk⟩ := hinv col; rw [← hk]; simp⟩
      left_inv := fun k => by ext; simp
      right_inv := fun col => by
        obtain ⟨k, hk⟩ := hinv col
        rcases col with ⟨⟨⟩, n, hn⟩
        simp only at hk ⊢
        subst hk
        simp }
  obtain ⟨j, hj⟩ := hrank (fun k => x (e k)) (fun k => hx1 _) (by
    obtain ⟨col, hcol⟩ := hxu
    exact ⟨e.symm col, by simp [hcol]⟩)
  refine ⟨j, ?_⟩
  rw [← e.sum_comp]
  convert hj using 2
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [e, Equiv.coe_fn_mk, one_mul, cω]
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]

end Risch.G5
