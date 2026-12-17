import Risch.GC.C6.C5b.InfBoundK

/-!
# ADR 0065 C5b-1: Lemma C2's converse (§10.3; §18.1)

C4b's `bound_of_val` is Lemma C2's direction "no pole of order `> M` at infinity ⇒ `deg bᵢ + δᵢ ≤ M`". This is the
other direction: if `deg bᵢ + δᵢ ≤ M` for every `i`, then `v_P(Σ bᵢwᵢ) ≤ v_P(x^M)` at every place `P` over `∞`.
Through `φ`, `t^M·φ(Σ bᵢwᵢ) = Σ (t^{M−δᵢ}σ(bᵢ))·w̃ᵢ` (C1's relation `φ(wᵢ) = t^{−δᵢ}w̃ᵢ`), and each
`t^{M−δᵢ}σ(bᵢ)` is a polynomial in `t` (`sigG_rev`), each `w̃ᵢ` integral (C1's basis at infinity).
Step 6 (C5b-3) uses it for `cdeg(Ψ_k) ≤ kNd`.
-/

open Polynomial Risch.GC IsDedekindDomain

namespace Risch.GC.C5b.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] [Fact (Irreducible C.atInf.toPolyK)]

/-- **Lemma C2, the converse.** -/
theorem val_le_of_bound {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (a : Fin C.n → Polynomial K) (M : ℕ)
    (hb : ∀ j : Fin C.n, a j ≠ 0 → ((a j).natDegree : ℤ) + δ.getD j 0 ≤ M) (p : Risch.GC.K.InfPlace C) :
    Risch.GC.K.Place.val C (.inr p) (∑ j : Fin C.n, a j • B.elemR C j) ≤
      Risch.GC.K.Place.val C (.inr p) (xF C ^ M) := by
  classical
  obtain ⟨-, -, hφB, hBint⟩ := Risch.GC.C4b.OverK.accept_facts hA
  set w := ∑ j : Fin C.n, a j • B.elemR C j
  set tI := algebraMap (RatFunc K) (FF C.atInf) (RatFunc.X : RatFunc K)
  have htI : tI ≠ 0 := (_root_.map_ne_zero _).2 RatFunc.X_ne_zero
  -- `t^M·φ(w)` is integral over `K[t]`
  have hint : IsIntegral (Polynomial K) (tI ^ M * Risch.GC.AC.phiInf C w) := by
    simp only [w, map_sum, Finset.mul_sum]
    refine IsIntegral.sum _ fun j _ => ?_
    by_cases hj : a j = 0
    · rw [hj, zero_smul, map_zero, mul_zero]; exact isIntegral_zero
    have hle := hb j hj
    set m := (M - δ.getD j 0).toNat
    have hm : ((m : ℕ) : ℤ) = M - δ.getD j 0 := Int.toNat_of_nonneg (by have := (a j).natDegree.cast_nonneg (α := ℤ); omega)
    have hdeg : (a j).natDegree ≤ m := by omega
    have hrev := Risch.GC.K.sigG_rev (a j) m hdeg
    rw [Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF C),
      Risch.GC.AC.phiInf_of, hφB j]
    have heq : tI ^ M * (algebraMap (RatFunc K) (FF C.atInf)
          (Risch.GC.K.sigK (algebraMap (Polynomial K) (RatFunc K) (a j))) *
        (algebraMap (RatFunc K) (FF C.atInf) ((RatFunc.X : RatFunc K) ^ (-(δ.getD j 0))) * Bi.elemR C.atInf j)) =
        algebraMap (Polynomial K) (FF C.atInf)
          (∑ i ∈ Finset.range (m + 1), Polynomial.C ((a j).coeff (m - i)) * X ^ i) * Bi.elemR C.atInf j := by
      rw [IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF C.atInf), hrev]
      simp only [tI, ← map_pow, ← mul_assoc, ← map_mul]
      congr 2
      rw [mul_comm ((RatFunc.X : RatFunc K) ^ M), mul_assoc, ← zpow_natCast, ← zpow_add₀ RatFunc.X_ne_zero,
        ← zpow_natCast, hm, mul_comm, sub_eq_add_neg]
    rw [heq]
    exact (isIntegral_algebraMap).mul (hBint j)
  -- read the valuation at `p`
  have h1 : p.1.valuation (FF C.atInf) (tI ^ M * Risch.GC.AC.phiInf C w) ≤ 1 :=
    HeightOneSpectrum.valuation_le_one (K := FF C.atInf) p.1 (⟨_, hint⟩ : Risch.GC.K.OC C.atInf)
  have hQt : p.1.valuation (FF C.atInf) tI ≠ 0 := (Valuation.ne_zero_iff _).2 htI
  simp only [Risch.GC.K.Place.val, map_pow, Risch.GC.K.phiInf_xF]
  have hxt : xF C.atInf = tI := rfl
  rw [hxt, map_inv₀, inv_pow]
  rw [map_mul, map_pow, Risch.GC.C4b.OverK.phiInf_eq] at h1
  have hM : p.1.valuation (FF C.atInf) tI ^ M ≠ 0 := pow_ne_zero _ hQt
  calc p.1.valuation (FF C.atInf) (Risch.GC.K.phiInf C w)
      = (p.1.valuation (FF C.atInf) tI ^ M)⁻¹ *
          (p.1.valuation (FF C.atInf) tI ^ M * p.1.valuation (FF C.atInf) (Risch.GC.K.phiInf C w)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hM, one_mul]
    _ ≤ (p.1.valuation (FF C.atInf) tI ^ M)⁻¹ * 1 := by gcongr; simpa using h1
    _ = _ := mul_one _

end Risch.GC.C5b.OverK
