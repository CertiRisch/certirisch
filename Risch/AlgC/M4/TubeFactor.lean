import Risch.AlgC.M4.LocalFactor

/-!
# ADR 0062: Lemma 6′'s local factors in a tube (stage E, for S3 and S4)

At a root `η` of `R_j(t₀, ·)`, with a parametrization `(X, Y)` of the curve at `P = (x_A + t₀, η)` and its normalized
data `B` (`LocalFactor.lean`): the branches `y_k` are roots of the re-centred `R_j` (the other tube factors are units
there), so `B.S ∣ R_j(t₀ + u, ·)`; the multiplicity of `η` is `e` (S4); and the norm of `a` on `B.S` has `u`-order
`ord_v a(X, Y)`.
-/

open Polynomial

namespace Risch.AlgC.M4

variable {p : ℕ} [Fact p.Prime]

local notation "PS" => PowerSeries ℂ_[p]

theorem shiftT_recentre (t₀ : ℂ_[p]) (ht : ‖t₀‖ < 1) (xA : ℤ_[p]) (a : Biv p) :
    (shiftT xA a).map (recentreHom t₀ ht) = shiftC (jz xA + t₀) a := by
  ext1 i
  simp only [coeff_map, shiftT, shiftC, RingHom.coe_comp, Function.comp_apply, coeToPowerSeries.ringHom_apply,
    coe_mapRingHom, coe_compRingHom]
  show recentre t₀ _ = _
  rw [recentre_coe]
  congr 1
  rw [Polynomial.map_comp, comp_assoc]
  congr 1
  simp only [Polynomial.map_add, map_X, map_C, add_comp, X_comp, C_comp, C_add]
  show X + C t₀ + C (jz xA) = X + (C (jz xA) + C t₀)
  ring

theorem evalP_eq_map (t₀ : ℂ_[p]) (R : (PowerSeries ℤ_[p])[X]) :
    evalP t₀ R = (recentreP t₀ R).map PowerSeries.constantCoeff := by
  simp only [evalP, recentreP, Polynomial.map_sum, map_monomial]

theorem shiftC_map_cc (x₁ : ℂ_[p]) (a : Biv p) : (shiftC x₁ a).map PowerSeries.constantCoeff = fib a x₁ := by
  rw [shiftC, fib, Polynomial.map_map]
  congr 1
  refine Polynomial.ringHom_ext (fun r => ?_) ?_ <;> simp

theorem shiftC_psi_eval (x₁ : ℂ_[p]) (a : Biv p) (e : ℕ) (he : e ≠ 0) (Y : PS) :
    ((shiftC x₁ a).map (psi e he)).eval Y = evalSer a (PowerSeries.C x₁ + PowerSeries.X ^ e) Y := by
  rw [shiftC, Polynomial.map_map, evalSer]
  congr 2
  refine Polynomial.ringHom_ext (fun r => ?_) ?_
  · simp [psi_apply, PowerSeries.subst_C]; rfl
  · simp only [RingHom.coe_comp, Function.comp_apply, coe_mapRingHom, map_X, coe_compRingHom, X_comp,
      coeToPowerSeries.ringHom_apply, coe_eval₂RingHom, eval₂_X, psi_apply]
    rw [Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C,
      PowerSeries.subst_add (PowerSeries.HasSubst.X_pow he), PowerSeries.subst_X (PowerSeries.HasSubst.X_pow he),
      PowerSeries.subst_C]
    rw [add_comm]; rfl

theorem cc_eval (q : PS[X]) (Y : PS) :
    PowerSeries.constantCoeff (q.eval Y) = (q.map PowerSeries.constantCoeff).eval (PowerSeries.constantCoeff Y) := by
  rw [eval_map]
  show PowerSeries.constantCoeff (q.eval₂ (RingHom.id PS) Y) = _
  rw [Polynomial.hom_eval₂, RingHom.comp_id]

theorem cc_comp_psi (e : ℕ) (he : e ≠ 0) :
    (PowerSeries.constantCoeff : PS →+* ℂ_[p]).comp (psi e he) = PowerSeries.constantCoeff :=
  RingHom.ext fun f => constantCoeff_psi e he f

theorem ENat.mul_left_cancel' {e : ℕ} (he : e ≠ 0) {a b : ℕ∞} (h : (e : ℕ∞) * a = e * b) : a = b := by
  have he' : (e : ℕ∞) ≠ 0 := by exact_mod_cast he
  induction a using ENat.recTopCoe <;> induction b using ENat.recTopCoe
  · rfl
  · rw [ENat.mul_top he', ← Nat.cast_mul] at h; exact absurd h (ENat.top_ne_natCast _)
  · rw [ENat.mul_top he', ← Nat.cast_mul] at h; exact absurd h (ENat.natCast_ne_top _)
  · norm_cast at h ⊢; exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero he) h

/-- **The local factor at a point of tube `j` over `t₀`.** -/
theorem tube_local (F : Biv p) (hFm : F.Monic) (hF : SmoothCp F) (xA : ℤ_[p])
    {ι : Type} [Fintype ι] (R : ι → (PowerSeries ℤ_[p])[X]) (hmon : ∀ i, (R i).Monic)
    (hprod : shiftT xA F = ∏ i, R i) (hcop : Pairwise fun i j => IsCoprime (redPT (R i)) (redPT (R j)))
    (t₀ : ℂ_[p]) (ht : ‖t₀‖ < 1) (j : ι) (η : ℂ_[p]) (hη : η ∈ (evalP t₀ (R j)).roots)
    (Xs Ys : PS) (hpar : ParAt F (jz xA + t₀) η Xs Ys) (B : Branch (jz xA + t₀) η Xs Ys) (a : Biv p) :
    B.S ∣ recentreP t₀ (R j) ∧ (evalP t₀ (R j)).rootMultiplicity η = B.e ∧
      (resultant B.S (shiftC (jz xA + t₀) a)).order = (evalSer a Xs Ys).order := by
  classical
  have hPm : ∀ i, (recentreP t₀ (R i)).Monic := fun i => by
    rw [recentreP_eq_map t₀ ht]; exact (hmon i).map _
  have hshift : shiftC (jz xA + t₀) F = ∏ i, recentreP t₀ (R i) := by
    rw [← shiftT_recentre t₀ ht xA F, hprod, Polynomial.map_prod]
    simp only [recentreP_eq_map t₀ ht]
  have hPbar : evalP t₀ (R j) = (recentreP t₀ (R j)).map PowerSeries.constantCoeff := evalP_eq_map t₀ (R j)
  have hPbar0 : evalP t₀ (R j) ≠ 0 := by rw [hPbar]; exact ((hPm j).map _).ne_zero
  have hηroot : (evalP t₀ (R j)).IsRoot η := (mem_roots hPbar0).1 hη
  -- (1) every `y_k` is a root of `R_j(t₀ + sᵉ, ·)`
  have hroot : ∀ k, ((recentreP t₀ (R j)).map (psi (p := p) B.e B.he.ne')).eval (B.y k) = 0 := by
    intro k
    have hF0 : ((shiftC (jz xA + t₀) F).map (psi (p := p) B.e B.he.ne')).eval (B.y k) = 0 := by
      rw [shiftC_psi_eval, ← B.X_subst k, Branch.y, ← subst_evalSer _ _ _ _ (B.σ0 k), hpar.2.2.1]
      rw [← PowerSeries.coe_substAlgHom (B.hasSubst k), map_zero]
    rw [hshift, Polynomial.map_prod, eval_prod, Finset.prod_eq_zero_iff] at hF0
    obtain ⟨i, -, hi⟩ := hF0
    by_cases hij : i = j
    · rw [← hij]; exact hi
    exfalso
    have hcc := congrArg PowerSeries.constantCoeff hi
    rw [cc_eval, Polynomial.map_map, cc_comp_psi, B.y0 hpar.2.1, map_zero] at hcc
    have hcopij : IsCoprime (recentreP t₀ (R i)) (recentreP t₀ (R j)) := by
      rw [recentreP_eq_map t₀ ht, recentreP_eq_map t₀ ht]
      exact (isCoprime_of_redPT (hmon i) (hmon j) (hcop hij)).map (mapRingHom (recentreHom t₀ ht))
    obtain ⟨u, v, huv⟩ := hcopij.map (mapRingHom (PowerSeries.constantCoeff : PS →+* ℂ_[p]))
    have := congrArg (eval η) huv
    simp only [coe_mapRingHom, eval_add, eval_mul, eval_one] at this
    rw [hcc, ← hPbar, hηroot.eq_zero, mul_zero, mul_zero, zero_add] at this
    exact zero_ne_one this
  -- (2) `Q ∣ R_j(t₀ + sᵉ, ·)`
  have hPs0 : (recentreP t₀ (R j)).map (psi (p := p) B.e B.he.ne') ≠ 0 := ((hPm j).map _).ne_zero
  have hQdvd : B.Q ∣ (recentreP t₀ (R j)).map (psi (p := p) B.e B.he.ne') := by
    set s : Multiset PS := (Finset.range B.e).val.map B.y
    have hnd : s.Nodup := by
      refine Multiset.Nodup.map_on (fun k hk l hl h => ?_) (Finset.range B.e).nodup
      exact B.y_injective hpar.2.1 hpar.1 hpar.2.2.2 (Finset.mem_range.1 hk) (Finset.mem_range.1 hl) h
    have hle : s ≤ ((recentreP t₀ (R j)).map (psi (p := p) B.e B.he.ne')).roots :=
      (Multiset.le_iff_subset hnd).2 fun y hy => by
        obtain ⟨k, -, rfl⟩ := Multiset.mem_map.1 hy
        exact (mem_roots hPs0).2 (hroot k)
    have hQ : B.Q = (s.map fun a => X - C a).prod := by
      rw [Branch.Q, Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
    rw [hQ]
    exact (Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hle)).trans (prod_multiset_X_sub_C_dvd _)
  -- (3) `S ∣ R_j(t₀ + u, ·)`
  have hSdvd : B.S ∣ recentreP t₀ (R j) := by
    rw [← modByMonic_eq_zero_iff_dvd B.S_monic]
    apply Polynomial.map_injective (psi (p := p) B.e B.he.ne') (psi_injective B.e B.he.ne')
    rw [map_modByMonic (psi (p := p) B.e B.he.ne') B.S_monic, B.S_map, Polynomial.map_zero, (modByMonic_eq_zero_iff_dvd B.Q_monic).2 hQdvd]
  refine ⟨hSdvd, ?_, ?_⟩
  -- (4) S4: `m = e`
  · apply le_antisymm
    · have hfib : fib F (jz xA + t₀) = ∏ i, (recentreP t₀ (R i)).map PowerSeries.constantCoeff := by
        rw [← shiftC_map_cc, hshift, Polynomial.map_prod]
      have hfne : fib F (jz xA + t₀) ≠ 0 := (hFm.map _).ne_zero
      have h1 : (evalP t₀ (R j)).rootMultiplicity η ≤ (fib F (jz xA + t₀)).rootMultiplicity η := by
        refine rootMultiplicity_le_rootMultiplicity_of_dvd hfne ?_ η
        rw [hfib, hPbar]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      have h2 := (local_mult_le F hFm hF (jz xA + t₀) η Xs Ys hpar).2
      rw [B.hord] at h2
      exact h1.trans (by exact_mod_cast h2)
    · rw [le_rootMultiplicity_iff hPbar0, ← B.S_reduce hpar.2.1, hPbar]
      exact Polynomial.map_dvd _ hSdvd
  -- (5) the norm clause
  · set A := shiftC (jz xA + t₀) a
    have hAdeg : (A.map (psi (p := p) B.e B.he.ne')).natDegree = A.natDegree :=
      natDegree_map_eq_of_injective (psi_injective B.e B.he.ne') A
    have hres : (psi (p := p) B.e B.he.ne') (resultant B.S A) = ∏ k ∈ Finset.range B.e, (evalSer a Xs Ys).subst (B.σ k) := by
      rw [← resultant_map_map, B.S_map, B.S_natDegree]
      rw [show B.Q.resultant (A.map (psi (p := p) B.e B.he.ne')) B.e A.natDegree =
          B.Q.resultant (A.map (psi (p := p) B.e B.he.ne')) B.Q.natDegree A.natDegree by rw [B.Q_natDegree]]
      unfold Branch.Q
      rw [resultant_prod_left _ _ _ _ (by
          rw [Finset.prod_eq_one fun k _ => (monic_X_sub_C _).leadingCoeff]; exact one_ne_zero) hAdeg.le]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ hAdeg.le, shiftC_psi_eval, ← B.X_subst k, Branch.y,
        subst_evalSer _ _ _ _ (B.σ0 k)]
    have hord := congrArg PowerSeries.order hres
    rw [psi_apply, order_subst_X_pow B.e B.he.ne', order_finset_prod] at hord
    simp only [fun k => order_subst_eq (evalSer a Xs Ys) (B.σ k) (B.σ0 k) (B.σ1 k), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul] at hord
    exact ENat.mul_left_cancel' B.he.ne' hord

/-- Monic polynomials over `ℂ_p⟦u⟧` whose reductions mod `u` are coprime are coprime. -/
theorem isCoprime_of_cc {f g : PS[X]} (hf : f.Monic) (hg : g.Monic)
    (h : IsCoprime (f.map PowerSeries.constantCoeff) (g.map PowerSeries.constantCoeff)) : IsCoprime f g := by
  rw [← isUnit_resultant_iff_isCoprime hf]
  rw [← isUnit_resultant_iff_isCoprime (hf.map _), hf.natDegree_map, hg.natDegree_map, resultant_map_map] at h
  rw [PowerSeries.isUnit_iff_constantCoeff]
  exact h

open Classical in
theorem sum_rootMultiplicity (P : ℂ_[p][X]) :
    ∑ η ∈ P.roots.toFinset, P.rootMultiplicity η = P.natDegree := by
  rw [← IsAlgClosed.card_roots_eq_natDegree, ← Multiset.toFinset_sum_count_eq]
  exact Finset.sum_congr rfl fun η _ => (count_roots P).symm

end Risch.AlgC.M4
