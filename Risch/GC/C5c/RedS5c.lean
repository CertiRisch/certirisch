import Risch.GC.C5c.RedS5

/-!
# ADR 0065 C5c-3, S5 part (c): reductions of `L(m·x_∞ − P)` lie in `L_{C̄}(m·x̄_∞ − redPlace P)`

For `f = LamF (uOf e) ∈ L(m·x_∞ − P)` with `e` `p`-integral:
* at a finite place `w̄`: `f` vanishes at `P`, so (after an integer scale prime to `p`) `f̄ ∈ redIdeal P`;
* at a place `w̄` at infinity: `t^m·φ(f)` lies in the lattice at infinity (`tpow_phi_sum`) and vanishes at `P` when `P`
  is in that chart, so its reduction `t̄^m·φ̄(f̄)` lies in `redIdealInf P`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch Risch.GC Risch.GC.C5 Risch.GC.K Polynomial IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

variable (q : ℕ) [Fact q.Prime] {C : Curve ℚ} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis ℚ}
  {mc mci : MaxCert ℚ} {δ : List ℤ}
  [Fact (Irreducible (redCurve q C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar q)) (FF (redCurve q C))]

local notation "Cb" => redCurve q C

lemma delta_nonneg {F : Type} [Field F] [DecidableEq F] {D : Curve F} {B Bi : OrderBasis F} {mc mci : MaxCert F}
    (hA : AC.checkAccept D B mc Bi mci δ = true) (j : Fin D.n) : 0 ≤ δ.getD j 0 := by
  have h := hA
  unfold AC.checkAccept at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq] at h
  have hlen : δ.length = D.n := h.1.1.1.1.1.2
  have h0 : δ.getD 0 1 = 0 := h.1.1.1.1.2
  rcases h.1.1.1.2 j j.2 with hj | hj
  · rw [hj]
    rcases δ with _ | ⟨a, L⟩
    · simp at h0
    · simp only [List.getD_cons_zero] at h0 ⊢; omega
  · omega

lemma natDegree_uOf_le (m : ℕ) (e : (Σ j : Fin C.n, Fin (lenN C δ m j)) → ℚ) (j : Fin C.n) :
    ((uOf C δ m e j).natDegree : ℤ) + δ.getD j 0 ≤ m ∨ uOf C δ m e j = 0 := by
  by_cases h : lenN C δ m j = 0
  · right; simp only [uOf]; rw [Finset.sum_eq_zero]; intro a _; exact absurd a.2 (by omega)
  · left
    have hle : (uOf C δ m e j).natDegree ≤ lenN C δ m j - 1 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a _ => ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    have hpos : 0 < (m : ℤ) - δ.getD j 0 + 1 := by
      by_contra hc; push Not at hc; exact h (by simp only [lenN]; exact Int.toNat_eq_zero.2 hc)
    have hl : (lenN C δ m j : ℤ) = m - δ.getD j 0 + 1 := by simp only [lenN]; exact Int.toNat_of_nonneg hpos.le
    omega

/-- `t^m·φ(f) = LamF_∞(reflect)` for `f = LamF (uOf e)`. -/
lemma tpow_phi_uOf (hA : AC.checkAccept C B mc Bi mci δ = true) (m : ℕ) (hm : ∀ j : Fin C.n, δ.getD j 0 ≤ m)
    (e : (Σ j : Fin C.n, Fin (lenN C δ m j)) → ℚ) :
    xF C.atInf ^ m * K.phiInf C (LamF C B (uOf C δ m e)) =
      LamF C.atInf Bi (fun j => reflect (m - δ.getD j 0).toNat (uOf C δ m e j)) := by
  rw [LamF, tpow_phi_sum hA m _ (fun j => ?_) (delta_nonneg hA)]
  · rfl
  · rcases natDegree_uOf_le m e j with h | h
    · exact h
    · rw [h, Polynomial.natDegree_zero, Nat.cast_zero, zero_add]; exact hm j

/-- The same on `C̄`, for the reductions. -/
lemma tpow_phi_uOf_red (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedC q C B mc Bi mci δ = true)
    (m : ℕ) (hm : ∀ j : Fin C.n, δ.getD j 0 ≤ m) (e : (Σ j : Fin C.n, Fin (lenN C δ m j)) → ℚ) :
    xF (Cb).atInf ^ m * K.phiInf Cb (LamK C Cb (redBasis q B) (uOf C δ m e)) =
      LamK C.atInf (Cb).atInf (redBasis q Bi) (fun j => reflect (m - δ.getD j 0).toNat (uOf C δ m e j)) := by
  obtain ⟨mc', mci', hA', -⟩ := red_cert_inf q hg
  have hn := redCurve_n q C hg
  have hnI : (Cb).atInf.n = C.atInf.n := by rw [atInf_n, atInf_n, hn]
  set e' : Fin C.n ≃ Fin (Cb).n := finCongr hn.symm
  set u' : Fin (Cb).n → (Kbar q)[X] := fun j' => redK q (uOf C δ m e (e'.symm j'))
  have hδ' : ∀ j' : Fin (Cb).n, δ.getD j' 0 = δ.getD (e'.symm j') 0 := fun j' => rfl
  have hdeg : ∀ j' : Fin (Cb).n, ((u' j').natDegree : ℤ) + δ.getD j' 0 ≤ m := fun j' => by
    rw [hδ']
    rcases natDegree_uOf_le m e (e'.symm j') with h | h
    · have := natDegree_redK_le (q := q) (uOf C δ m e (e'.symm j')); simp only [u']; omega
    · simp only [u', h, redK_zero, Polynomial.natDegree_zero, Nat.cast_zero, zero_add]; exact hm _
  have h1 := tpow_phi_sum hA' m u' hdeg (delta_nonneg hA')
  rw [LamK_eq hn, LamK_eq hnI]
  have hre : (∑ i : Fin C.n, algebraMap (Kbar q)[X] (FF Cb) (redK q (uOf C δ m e i)) *
      (redBasis q B).elemR Cb (finCongr hn.symm i)) =
      ∑ j', algebraMap (Kbar q)[X] (FF Cb) (u' j') * (redBasis q B).elemR Cb j' := by
    rw [← e'.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [u', Equiv.symm_apply_apply]
    rfl
  rw [hre, h1, ← e'.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [u', Equiv.symm_apply_apply, redK_reflect]
  rfl

end Risch.GC.C5c
